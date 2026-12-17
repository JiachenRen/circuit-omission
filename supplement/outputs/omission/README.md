# Omitting a word from a two-valued circuit

Jiachen Ren · 17 December 2026 · Preprint and proof guide

The decision and witness theorems below assume legal replies on the specified padded census circuits. They do not assume access to a correct count, hidden vector, predictor or list containing a witness. The finite proofs do not assert that computing the constructed answer is efficient. The proof of the polynomial running time in the manuscript remains essential.

## Reproduce the checks

Use Python 3.9 or later, Lean 4.12.0 and a built Mathlib v4.12.0 with its Lake dependencies, including `Mathlib.Computability.Primrec`. The supplement contains 108 omission modules in `formal/` and `analysis/`, the seven other local Lean modules they import, the replay driver, the check script, the recorded output and the article source. In the arXiv source the same source tree is in `anc/`, with the article at the archive root. In the research checkout run the command from `outputs/omission/`. In either archive, change to the directory containing `verify.py` before running it. Keep the relative paths of shared modules. Use absolute paths for the two dependencies.

~~~text
python -B -X utf8 verify.py --lean /absolute/path/to/lean --mathlib /absolute/path/to/mathlib4
~~~

The driver sets a fresh Lean search path, builds all local modules from source in an empty directory, checks for new assumptions, prints the principal definitions and inspects the types and axiom dependencies of 592 named omission theorems and lemmas. It then invokes `Replay.lean` with only external imports in the starting environment. Use `--jobs 1` for a serial build. The default is two parallel workers. The option `--build EMPTY_DIRECTORY` keeps the local objects after verification. The development-only option `--dev` skips the audit and replay.

The [recorded run](verification.txt) passes kernel replay for **1,932 theorem declarations across 115 modules**, including compiler-generated lemmas. These counts are not a percentage of paper coverage. The transitive axiom set is `propext`, `Classical.choice` and `Quot.sound`. The compiler reports 249 unsafe implementation placeholders outside the proofs. None is an axiom dependency of a theorem. The trusted base includes the Lean kernel and imported Mathlib environment. No solver or external SAT oracle is run by the checker.

In the directory containing `omission.tex`, use three passes of `pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode omission.tex`. The references are included in the source. For the local reproducibility check the environment had `SOURCE_DATE_EPOCH=1797465600` and `FORCE_SOURCE_DATE=1`. Font, format and tool versions can affect the PDF bytes.

## Reading the finite statements

Start with `OmEight.lean`, `OmBuilt.lean` and `OmSeparation.lean` in `formal/`. The declarations are in namespace `Om` unless otherwise indicated.

* `history_decides` takes an integer ℓ ≥ 512, a Boolean verifier on 2^ℓ bits and a reply function of the literal history, census, block of field elements and matrix. It requires `Legal` for each `query` when the history satisfies `Fits` and the block has the prescribed size. Legality is vacuous on an image with more than two values. The result is an equivalence between `fromHistory` returning true and existence of an accepting input. `legal_word` and `legal_replies` check existence of legal words and a family for the survivor-set formulation.
* `witness_iff` handles every length a ≤ 2^ℓ including zero. It constructs an assignment with a prefix scan using the padded history decision. It checks the returned word against the original verifier. The premise asks for legal answers on the actual padded test for every prefix and bounded history. Two different histories need not induce identical replies.
* `reliable_search` bounds error on a single common tape for that finite search. The description map must represent the specified padded queries, the family has at most 2^(V+1) members and the per-description error is at most 2^−(V+t+4). The conclusion bounds the disagreement probability by 2^−(t+3). `eight_levels` separately handles prefixes of independent tapes, with a possible different description bound and error set after each prefix.

* `nested_witness` uses the seven short-test levels of `program`. An existential block takes a word of length `guess l`. The smaller procedure uses a padded verifier at the new scale and evaluates its own innermost tests on the actual guess length. For small scales the program tries all witnesses. `plug_exact` assumes legal replies on the smaller verifiers. Its answers are uniquely determined even though the replies need not be.
* `random_scan_error` uses one initial tape and seven further tapes. The earlier coins can change the description set and the error sets for the next level. The hypothesis `covered` means every illegal reply on a relevant query is charged to an error set of a bounded description. The stronger circuit formulation below constructs the descriptions and counts the exceptional tapes directly.
* `diagonal` accepts any sequence of eventually polynomially bounded query families. A member of `ClockQ` specifies a finite-dimensional complex state, bit-query permutations and norm- and distance-preserving intervening maps at each length. The conclusion is one common base oracle with at most one positive word per length, a legal table indexed by base nets, and a violating length for every family. It is an existence result even for noncomputable lists. The executable construction below fixes one particular enumeration.

## From a circuit to the error bound

`net_scan_error` in `OmBuilt.lean` takes a one-output circuit C, a padded size 2^ℓ at least its input width and ℓ ≥ 2^512. The small-scale branch is handled separately by `nested_witness`. On eight independent uniform draws from a common nonempty finite tape alphabet, the number of tapes where the returned word fails even though a satisfying input exists, times 2^t, is at most the total number of tapes. The output is evaluated by C itself. The result has three implementation premises.

1. `Layer.ok` implements each earlier bit call through the required width at the stated cost. `Layer.amp` bounds the error on each expanded base circuit of length at most V by 2^−(V+t+4). Earlier draws may determine the next layer. No union bound over adaptive histories is a premise.
2. `capacity` supplies numeric room for the prefix verifier, group checks and hash. `instanceNet` constructs these circuits. `blockBits` selects additive symbol coordinates on binary fields. `packed` concatenates them in site order. `binary_fit` and `patch_fits` exclude the fallback for all blocks actually needed. The proof uses injectivity for list recovery and additivity for the parity circuit.
3. `reaches` requires correct smaller verifier circuits of bounded cost for the actual question nodes visited in the exact evaluation on each tape and attempted prefix. This avoids requiring polynomial circuits for every Boolean predicate. The supplied circuits can depend on the earlier coins. The development does not yet compile all the short-test continuations to produce them.

The encoder in `OmWire.lean` includes both arities, every routing index and the tree of compositions. A NAND has implicit arities. For a net of cost C, the length L satisfies C ≤ 2L and L ≤ C²+8C. `decode_ok` recovers each net. The parser checks exact re-encoding and rejects malformed descriptions. `poly_raw` and `expanded_poly` prove polynomial closure of the lengths under the specified bounds. These are size bounds, separate from a time bound on writing the bits.

## What the clock proof measures

`schedule_bound` analyzes the syntax of `program` without any correctness assumption on replies. A sequence pays for both parts along its actual continuation. A tabulation pays for all its entries. The retained-index predicate in the greedy loop gains one support check per selected cell. `group_visits` charges each reuse, even when later counts run the entire predicate again.

`all_sizes` gives one polynomial bound in the original witness length for this repetition count. In `bill` a return and the control of a sequence cost one each. The innermost procedure enumerates every word separately. At an outer question `nestedFee` multiplies the worst body charge by one plus the bill for the complete smaller invocation, allowing for repeated use and a pass over the body. `prefixBill` handles the actual successive prefix trials. Below the fixed cutoff the bound charges all padded words at every trial. The estimate counts operations in the syntax. For example, a root-list computation within a return still needs its own bit-cost bound.

`engine_exact` compiles a clocked register program, with simultaneous reads, NAND, conditional selection and variable-length calls. A bus uses the longest enabled prefix or returns false if none is enabled. `engine_cost` and `poly_clock` bound circuit size given register count and ticks. `clocked_search` connects the resulting padded predicates to the same eight-tape conclusion. Its `scheduled` hypothesis requires correct bounded programs for the reached short tests. The construction below supplies a fixed verifier and makes the remaining assumptions on the interfaces explicit.

## From a short question to the circuit that asks it

Read the statements in the `Om` namespace. The modules in `analysis/` are included in the same kernel replay as their dependencies.

* `OmTickets` fixes seven kinds of questions. A question records its explicit parameters and the literal search history. Its depth determines which earlier computations it may read. The two operations are a parallel row of reads followed by a deterministic reduction of that row. Invalid input ranks reject before any negation. `marshal_ok` and `recover_patch` check recovery from the shared record layout.
* For `digitBook`, `weight_input` and `index_input` identify the hash input with the low rank wires on valid inputs. They also cover unused codes. The injection is `label_injective`. `tile_digit` recovers one field symbol coordinate from the concatenated block. `first_value` resolves repeated points and `rootKey_injective`, `rootList_mem`, `rootList_length` and `rootList_unique` verify the ordering of the actual finite root list. Distinct valid ranks can yield the same decoded vector.
* `emitted_test` parses the writer's output, bounds the resulting circuit cost and proves its value on every padded guess under the recursively defined earlier interface. This equality requires no promise on table answers. It uses `generate_exact`, `uniform_dimensions` and `raw_substitution`. The packed parameter word is supplied. `generation_clock` bounds twice the script length for polynomially bounded padded width and original arity. This is the writer's execution budget. The interface has two virtual ticks even when the represented local computation is substantial.
* `uniform_witness` starts from an actual net with n inputs, n ≤ 2^ℓ and ℓ ≥ 2^512. `legalStack` requires one outer and seven inner tables legal on all nets of the specified widths at their respective interfaces. `table_causal` and `legal_extension` show that earlier levels suffice and every legal outer table admits a completion. `uniform_prefix` proves the exact prefix question. The returned assignment passes the original net exactly when some assignment does. The raw tables interpret the ports of this fixed instance. In the paper their computations are expanded before using ordinary tables shared across instances.
* `generated_search` requires the top capacity and a `Shelf` of seven levels. `installSeven` constructs it from seven successive `Next` inputs. At every earlier tape prefix these include bounded implementations of the two local operations, on arbitrary data and arbitrary reply rows, together with the earlier service and size hypotheses in `Om.Inputs` in `OmLinker.lean`. This gives a charged scan and a failure fraction at most 2^−t. `one_clock` assumes a fixed exponent, a polynomial charge for local work, polynomial witness width and the stated realization. These are assumptions on costs and implementation.

## Independent finite checks

With assertions enabled, run `python -B -X utf8 check_roots.py` from the directory containing this guide. The two paths compare recursive enumeration with direct substitution on all 8,190 nonzero polynomials in the specified rectangles. These finite results complement the general proof.

~~~text
F 2 degree limits 2 3 coefficients 4 assignments per polynomial 16 {'stripped': 255, 'multiple': 2272, 'drop': 1104, 'cases': 4095, 'roots': 1176, 'none': 3057}
F 4 degree limits 1 2 coefficients 3 assignments per polynomial 64 {'stripped': 63, 'multiple': 900, 'drop': 576, 'cases': 4095, 'roots': 1200, 'none': 3129}
~~~

The replay driver also checks 8,192 cases of small read and reduction tables, 3,969 width cases and two printed descriptions. The tests use small layouts to exercise the operations outside the large asymptotic regime.

## The fixed pair of oracles

`fixed_separation` takes no arguments. `fixedTape` and `fixedMenu` use one enumeration of primitive recursive generators of finite circuit tables. A generator must eventually respect n^(b+1) steps and address sizes for some b. Its expanded tables may be much larger. `program_codes` covers Mathlib's `Nat.Primrec` and `circuit_back` gives the circuit round trip. The generator, clock and starting length occur together in the enumeration. Every qualifying family fails at arbitrarily large lengths. `unambiguous` checks the positive witness condition and uniqueness.

A step is a controlled bit query followed by a permutation or a paired Hadamard up to global phase. A query with identity permutation implements a dummy step. `meter_bound` proves that integer simulation gives 96 times acceptance to within one unit. `stage_failure` gives baseline acceptance ≥13/24 or a positive alternative below 5/8. The search accepts scores ≥50 on empty lengths and ≤62 on positive lengths. `find_spec` proves the finite search succeeds, including preservation of the frozen answers. `bitA` and `bitB` are executable wrappers on lists of bits. The search has enormous finite costs. The checker replays the proof without executing the complete diagonal. Universality and the translation from standard machines are mathematical inputs to the written interpretation.

## Correspondence with the paper

| Paper | Lean evidence | Boundary |
| --- | --- | --- |
| Theorem 1, converse and amplification | `converse`, `canonical_error`, `majority_error`, `twelve_runs`, `heavy_gap`, `pair_error`, `multi_error` | Two noisy image tests with error at most 1/12 each. For a canonical list of size at most a, the separate integer-weight proof uses D = 2a(a+2) and D(D+1)(t+1) samples. Plurality scans observed words and one default. |
| Theorem 1, circuit substitution and random search | `eliminates`, `inlining`, `preserves_promise`, `inline_cost`, `route_exact`, `route_cost`, `unroll_exact`, `unroll_cost`, `ledger_poly`, `extend_legal`, `eight_levels`, `simultaneous_eight`, `net_scan_error`, `poly_raw`, `engine_exact`, `clocked_search` | The smaller verifier programs, earlier bit implementations and per-description reliability are explicit premises. |
| Theorem 2, decision and search | `history_decides`, `history_criterion`, `scan_exact`, `trial_exact`, `nested_exact`, `nested_witness`, `uniform_prefix`, `uniform_witness`, `emitted_test` | Quantifies over arbitrary Boolean verifiers and legal responses at both scales. |
| Theorem 2, nesting | `width_eq`, `length_caps`, `short_guesses`, `numeric_budget`, `program_eq`, `shrink_twice`, `bottom_count`, `plug_exact`, `group_visits`, `all_sizes` | Includes tabulation, predicate reuse and exhaustive loops. Local operations need bit costs. |
| Lemma 3 | `packing`, `census_unique`, `census_exists`, `census_exclusion`, `batch_exact`, `check_eq`, `hash_exact`, `submit_exact`, `submit_description` | Includes the one-hot counter, zero padding, a possibly zero hash and description size. |
| Lemma 4 | `linear_collision`, `HashExclusion.card_le_sq`, `excluded_card`, `permit_iff` | Full binary matrices. |
| Lemma 5 | `affine_pair`, `missed_fraction`, `test_sound`, `test_complete`, `estimate_le`, `estimate_ge`, `block_iff`, `countBlock_eq` | Three nested tests. The score is an integer numerator divided by two. |
| Lemma 6 | `mass_bound`, `top_dominates`, `WeightedPredictor.miss_small`, `predictor`, `score_eq` | Selection permits ties. The same finite scoring rule is used for a whole block. |
| Lemma 7 | `held_out`, `pred_agree`, `kernel_ok`, `interpolation`, `child_width`, `rr_exact`, `path_box`, `interpolation_charge`, `short_index`, `decode_eq` | Constructed elimination and root enumeration, including the multiplicity bound and coefficient degrees. Symbol-test count excludes the individual field and polynomial operations. |
| Lemma 8 and group search | `SatGrid.polynomial_no_miss`, `counts_approx`, `greedyA_hits`, `groupPlan_eq`, `grid_eq`, `search_iff` | Reuses levels across stages. Counts indices even when distinct indices decode to identical supports. |
| Corollary 9 | `nested_witness`, `translated_iff`, `skolem_circuit` | Includes the repetition count and the construction of one shared Boolean circuit given prefix-query circuits. Proving availability and uniform encoding of the circuits from class hypotheses remains open. |
| Theorem 10 | `trace_bound`, `trace_same`, `world_choice`, `hybrid_measurement`, `stage_size`, `defeat`, `extend_stage`, `diagonal`, `effective_diagonal`, `circuit_diagonal`, `fixed_separation` | Includes the 16 m T² squared hybrid bound and the explicit oracle pair. Standard gate and machine correspondence remains written. |
| Query-length qualification | `blackbox_error`, `cached_error` | Caches repeated descriptions and charges a variable error cost on each fresh query, over a common finite alphabet. The asymptotic threshold and padding analysis are written. |

## Where the written proof is used

The paper supplies effective orders and field coordinates. Lean permits abstract finite choices and does not assert literal agreement of all those choices with one machine. The remaining written work includes constructing the script and its serialized input, expanding virtual operations, implementing field arithmetic, elimination, sorting and list traversal in bit time, and translating between net and gate-list encodings. The schedule and writer bounds are separate from these costs. Theorem 1 and Corollary 9 use standard uniform simulation, closure and advice arguments. Theorem 10 uses a written translation of ordinary uniform quantum circuits. The paper gives equivalences and a relativized separation. It does not decide P versus NP.

## Acknowledgment

The author supplied the main mathematical ideas. AI assisted with proofs, literature review, writing and computational checks.
