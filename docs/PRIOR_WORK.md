# JSP-000550 prior-work and submission audit

Audit date: 2026-10-23 (Asia/Shanghai). This is a source and scope audit, not a new execution of any third-party Lean project.

## Applicable awards revision and rules

The main branch of TheJustinSunPrize/awards was directly resolved through the GitHub commits API to **5b7126acf3d3d31c71e5964525807d1532cba892**, committed 2026-10-22T08:15:22Z. All rules below were read at that revision:
- [CONTRIBUTING.md](https://github.com/TheJustinSunPrize/awards/blob/5b7126acf3d3d31c71e5964525807d1532cba892/CONTRIBUTING.md)
- [PR template](https://github.com/TheJustinSunPrize/awards/blob/5b7126acf3d3d31c71e5964525807d1532cba892/.github/PULL_REQUEST_TEMPLATE.md)
- [Award process](https://github.com/TheJustinSunPrize/awards/blob/5b7126acf3d3d31c71e5964525807d1532cba892/docs/award-process.md)
- [Claim form](https://github.com/TheJustinSunPrize/awards/blob/5b7126acf3d3d31c71e5964525807d1532cba892/.github/ISSUE_TEMPLATE/claim-award.yml)
- [MathDB pilot register](https://github.com/TheJustinSunPrize/awards/blob/5b7126acf3d3d31c71e5964525807d1532cba892/problems/mathdb-pilot.md)
- [Verification guide](https://github.com/TheJustinSunPrize/awards/blob/5b7126acf3d3d31c71e5964525807d1532cba892/docs/verification.md)
- [Attribution rules](https://github.com/TheJustinSunPrize/awards/blob/5b7126acf3d3d31c71e5964525807d1532cba892/docs/attribution.md)

The [catalog entry](https://github.com/TheJustinSunPrize/awards/blob/5b7126acf3d3d31c71e5964525807d1532cba892/problems/catalog-0501-0600.md#JSP-000550) describes disjoint equal-length consecutive positive-integer intervals, with Current status Open, Lean proof No and Eligible to claim No. JSP-000550 is absent from the 50-problem MathDB pilot register, so the legacy process applies at this revision.

Only complete solutions of the original problem qualify for mathematical or Lean submission. Fixed-length results, intermediate lemmas, weaker results and conditional arguments with additional unproved assumptions do not qualify. A valid Lean submission must also identify a complete mathematical solution with supporting evidence. A proof build cannot replace that mathematical review.

For an eligible full solution, the contribution PR changes only the relevant catalog references/text: no Lean source, archives, vendored dependencies or binaries belong in awards. The original public proof repository must be owned by the submitting account or an organization with independently checkable contribution attribution. Supply branch, full 40-character selected SHA, theorem locations, precise original-statement correspondence, dependencies, build commands and actual axiom results. The optional lean-verify workflow is recommended but not mandatory.

Legacy claims require a merged contribution PR, except the narrow recorded-mathematical-solver exception. Lean claims always need a merged contribution PR.

Each role's 14-day review starts only with candidate registration and public notice. A PR, merge, successful build or claim issue does not by itself start that clock or establish an award. Review relevant competing submissions again before an initial submission and before any claim.

## All-state search method and limits

GitHub connector searches were supplemented by direct read-only GitHub REST search and pull-request endpoints. Queries did not restrict open/closed state, so merged and unmerged closed records were included. Search result payloads reported incomplete_results=false for the recorded API queries. Search coverage is evidence of the queries executed, not a guarantee that no work exists under an undiscovered name.

The exact JSP-000550 search in awards returned three PRs and no claim/issue records:
- #4288, open, not merged.
- #4846, open, not merged.
- #3543, closed, not merged.

Other searches combined Erdos677, Erdős 677, erdosproblems.com/677, equal-length intervals, LCM collision, Prime-Power Transport, qrdlgit, erdos677-curve-visualisation, Danesh and Bianchetti. Numeric searches were manually filtered because unrelated PR #677 and JSP-000677 records are not Erdős Problem 677. Awards searches for the paper authors, paper phrase and the two direct proof-repository names returned no matching submission. No award eligibility or global priority conclusion is inferred from search absence.

## The three specified awards PRs

### #4846: two closed arithmetic examples, not a quantified theorem

[PR #4846](https://github.com/TheJustinSunPrize/awards/pull/4846) currently selects qzxuwenlong/jsp-lean-solutions at **c67915b1e14145c696c647a40af4b2fb8faa878a**, file [jsp550.lean](https://github.com/qzxuwenlong/jsp-lean-solutions/blob/c67915b1e14145c696c647a40af4b2fb8faa878a/jsp550.lean#L23). Its theorem jsp550 is one closed conjunction, ending in True, proved by decide. It checks:
- lcm(1,2,3)=6 and lcm(4,5,6)=60, including elementary endpoint inequalities.
- lcm(2,3,4,5)=60 and lcm(6,7,8,9)=504, again with endpoint inequalities.

There are no universally quantified n, m or k in that theorem. It neither proves k=6 nor settles any arbitrary fixed-length case. The selected file imports no custom dependency. No build was rerun for this audit because the theorem type already determines its limited scope.

The PR body's older introduction also names branch jsp-550b and SHA 76abeae68b61b724d94fe3caec938ba0c1e17a49. The actual current catalog diff and structured submission select the later c67915... version above. Those versions must not be conflated.

A [maintainer comment dated 2026-10-22](https://github.com/TheJustinSunPrize/awards/pull/4846#issuecomment-6332538906) rejects partial results and says the PR is being closed. Both connector metadata and direct GitHub search currently still report state=open, merged_at=null. Record the textual rejection and actual API state separately; do not report that closure has happened.

### #4288: wrong Erdős problem

[PR #4288](https://github.com/TheJustinSunPrize/awards/pull/4288) identifies JSP-000550 as Erdős #550 and cites plby/lean-proofs at **8822f7ddef30fadbd92e1c6ab4ed897af356af5e**. The actual [entry file](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos550.lean) imports ErdosProblems.Erdos550.Proof, which in turn imports its Main module. The actual [endpoint](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos550/Main.lean#L80), Erdos550.erdos_550, concerns large trees and multipartite Ramsey numbers. It has parameters k>=2, a monotone sequence of positive part sizes, an eventual n threshold, and a tree T, concluding a Ramsey bound. It has no interval-LCM assertion.

This is a decisive statement mismatch, irrespective of whether the Ramsey proof builds. No audit of the entire Ramsey dependency graph is claimed or necessary to establish that mismatch.

Current PR head: **3ea4d41bf3fb45fb9e522542a09c6ae042c3aebb** in dcdreamy-code/awards, branch plby-jsp-000550. Its actual diff adds nine comment-only Lean pointer files and does not match the body's claim that only catalog fields changed. The [maintainer's 2026-09-23 comment](https://github.com/TheJustinSunPrize/awards/pull/4288#issuecomment-5797719891) requested an external-source replacement submission. State remains open/unmerged. This PR does not establish a solution of JSP-000550.

### #3543: unrelated elementary facts

[PR #3543](https://github.com/TheJustinSunPrize/awards/pull/3543) is closed/unmerged, head **444cb93213541f2864b8581ece5b17efbd9def49**. Its diff's Erdos550.lean proves only primality of 2,3,5,7,11, the sum 2+3+5+7=17, the product 2*3*5*7=210 and 550%3=1. It defines no interval LCM and proves no LCM distinctness theorem. Its catalog pointer used **cb90d20aa346a1a736349163ce5e2fe6ed277a03** in dcdreamy-code/awards. No review comments were returned.

## Number-mismatched awards records

- [#3298](https://github.com/TheJustinSunPrize/awards/pull/3298), closed/unmerged, head **d24d1c427f30a16472a08d545f7cc2f1af07ea17**, labels JSP-000677 as Erdős677 in its body. It cites plby/lean-proofs@8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos677.lean, but that precise path returned 404. Its actual diff again has only elementary primality/sum/product facts and 677%3=2, while editing the totient-preimage catalog entry. It is not a proof of the interval problem.
- [#2412](https://github.com/TheJustinSunPrize/awards/pull/2412), closed/unmerged, head **33400fa5259bf45ebf5e7079a6b7689589bdc3cc**, contains four declarations of True proved by trivial. It supplies no mathematical LCM lemma.
- [#2582](https://github.com/TheJustinSunPrize/awards/pull/2582), closed/unmerged, concerns explicit totient-preimage counts and a different catalog problem. It is not evidence about the LCM conjecture.
- [#3559](https://github.com/TheJustinSunPrize/awards/pull/3559) concerns a separate ratio-of-products problem, JSP-000558. An equal-length keyword match alone is not problem identity.

## Other public Lean and computational work

### rjwalters/lean-genius

The inspected complete file is [Erdos677Problem.lean](https://github.com/rjwalters/lean-genius/blob/470a7df849a5b2c21a8ee06db711561372bc639f/proofs/Proofs/Erdos677Problem.lean) at **470a7df849a5b2c21a8ee06db711561372bc639f**. It defines the correct LCM and full proposition, but does not prove that proposition. Actual implemented scopes include:
- k=1 and k=2 for all starts (lines 221 and 227).
- k=3 for n=0,1,2,3, using native_decide for finite arithmetic.
- A general elementary bound excluding m+k greater than the product of the first interval.
- Basic divisibility, positivity and prime-factorization lemmas.

Line 73 declares the unproved custom axiom thue_siegel_finiteness. The file also uses native_decide. Its metadata acknowledges both that axiom and Lean.ofReduceBool. The k=1,2 and large-m proof terms do not call the custom finiteness axiom in the inspected source; no fresh kernel or transitive-axiom execution is claimed.

Relevant merged PRs include [#15090](https://github.com/rjwalters/lean-genius/pull/15090) (k=1,2), [#18782](https://github.com/rjwalters/lean-genius/pull/18782) (small k=3 starts), and [#25984](https://github.com/rjwalters/lean-genius/pull/25984) (native_decide disclosure). No k=6 theorem occurs in the inspected file.

### qrdlgit/erdos677

[Repository](https://github.com/qrdlgit/erdos677/tree/d64211ecdc02693a11a7bf0468be10f06b6ec48d), sole inspected commit **d64211ecdc02693a11a7bf0468be10f06b6ec48d**, dated 2026-03-31. All seven Lean source files were fetched. The package provides windowLcm, a no-prime-in-second-window lemma, prime-power support and difference divisibility, smoothing of product valuations for p>k, a large/small prime decomposition, and fixed-gap finiteness.

The actual [SylvesterSchur.lean](https://github.com/qrdlgit/erdos677/blob/d64211ecdc02693a11a7bf0468be10f06b6ec48d/RequestProject/SylvesterSchur.lean) leaves general sylvester_schur as sorry; windowLcm_has_large_prime depends on it. The other six files import only Mathlib and Defs, not SylvesterSchur. They are potentially useful prior formalization, subject to a separate exact-version build/axiom review if reused. The package contains no proof of k=6 or of the entire question. The recorded build claims have not been independently replayed in this audit.

### google-deepmind/formal-conjectures

[PR #2946](https://github.com/google-deepmind/formal-conjectures/pull/2946), closed/unmerged, head **952293d9bba216fd45d5376381527906e7ae3a75**, has a title/body suggesting a formally solved known-result variant. The actual diff adds only a statement for m,n<100, with proof literally by sorry; the main statement also remains sorry. This is neither a checked finite certificate nor a proof of the original problem. [Issue #872](https://github.com/google-deepmind/formal-conjectures/issues/872) was a statement-formalization claim; [PR #1235](https://github.com/google-deepmind/formal-conjectures/pull/1235) added the problem statement.

### Other computational or expository records

- [the-omega-institute/trureturing #8768](https://github.com/the-omega-institute/trureturing/pull/8768), merged 2026-09-19, head **ce3b039619e3c378ae9b2720da004ebd9225ad10**, reports a finite scan to N=40000 and k<=24 with zero valid collisions. The unequal-length known examples are explicitly distinguished. This is no universal proof.
- [grandchallenge/MATH-PROGRAMME #1948](https://github.com/grandchallenge/MATH-PROGRAMME/issues/1948#issuecomment-6157157903) records source triage, k=1,2 arguments and a small finite scan, explicitly with no general result.
- [KDDavis91/erdos677-curve-visualisation](https://github.com/KDDavis91/erdos677-curve-visualisation/blob/117a1039ab675ab8c3b8c9bda025080a860b3af1/README.md), commit **117a1039ab675ab8c3b8c9bda025080a860b3af1**, is a k=5, product-ratio 4/3 genus-two visualisation. Its README expressly says supplied rational points are not certified exhaustive and the whole question remains unresolved in that work. Its example at starts 15 and 16 overlaps in four integers. It is not a disjoint-interval counterexample or k=6 solution.

## Audit conclusion and next qualification gate

The inspected records provide no qualifying complete k=6 proof, no valid disjoint equal-length counterexample, and no complete proof of all k. This is a scoped audit conclusion, not an assertion of exhaustive worldwide absence.

A reliable new k=6 theorem would be a fixed-length subresult. It may be published accurately in the author's research repository, but under the inspected awards rules it cannot support an original-problem solution PR or award claim. A genuine k=6 collision satisfying all original constraints would refute the full conjecture and could be prepared for full-solution review.

This audit does not submit an awards PR or claim. The research repository now publishes the partial formalization and a scoped analytic/computational length-six result; its all-length and Lean-completeness boundaries are stated in the current research status. No source scanning, metadata flag, CI claim or unchecked axiom was treated as a full proof.

## Publication recheck, 2026-10-24

GitHub search was repeated across all PR states for JSP-000550, Erdos677, equal-length intervals, and the Formal Conjectures 677 path. The relevant results remained partial or wrong-problem submissions. API checks still show #4846 and #4288 open and unmerged. An additional hit, [awards #2582](https://github.com/TheJustinSunPrize/awards/pull/2582), is closed/unmerged and actually changes the totient-preimage catalog entry; its pinned Erdos677.lean URL currently returns 404, so its Lean theorem type was not independently verified. Its actual catalog diff is unrelated to the LCM problem.

## 2026-10-25 publication refresh

The current all-state source checks found no new qualifying competing proof
or review. The author's [new fixed-length theorem](K6_THEOREM.md) now has
independent rank and saturation certificates; its complete Lean endpoint is
still missing. The all-length requirement, lack of MathDB migration for this
problem, and ineligibility for a whole-problem award submission remain
unchanged. No awards solution PR or award claim has been created.

## 2026-10-25 evening rules and additional prior work

The latest [awards revision](https://github.com/TheJustinSunPrize/awards/tree/c06d67a66a8ba426c68e475eff22ee98a86f4e75)
updates MathDB and renumbers later entries. JSP-000550 and its original-problem
requirements are unchanged. It remains outside the pilot. No whole-problem
solution PR or award claim is justified by this repository's k=6 result.

[HuanHuanHuanFFF/lean-math-lab PR 1](https://github.com/HuanHuanHuanFFF/lean-math-lab/pull/1)
is older work, merged in September 2026 and newly included in this audit.
At full SHA `37e42aca251c33c62cbc2c40f286daa0526d79ee`, the inspected
[RegionConsumer.lean](https://github.com/HuanHuanHuanFFF/lean-math-lab/blob/37e42aca251c33c62cbc2c40f286daa0526d79ee/research/tasks/B677-Lcm/runs/20260908-formalization-92c221/lean/analytic/RegionConsumer.lean)
has the actual theorem `B677Analytic.adopted_regions_noncollision_of_dusart`.
Besides k>0 and n+k<=m, it explicitly assumes `DusartPrimeInterval` and
`m-n<=8*k OR n<=369*k`. The Dusart statement is a hypothesis, not a theorem
proved in that endpoint's source. Its reported finite m<89693 certificate
was not rerun in this audit. The written argument cites an unconditional
prime-interval result, but its frontier still leaves the unbounded region
`n>369*k AND m-n>8*k`. Consequently neither the inspected formal endpoint nor
the written region argument settles all k=6 starts or the full question.
The new [ownership two-factor condition](UNIFORM_STRUCTURE.md) does not reuse
that Lean code or assume its conditional theorem.

Live checks of all states, the three specifically watched awards PRs, the
original discussion and proof-claim pages found no new complete competing
proof or review action. This source inspection does not assert worldwide
absence or mathematical priority.

## Live refresh, 2026-10-26

The awards head remains `c06d67a66a8ba426c68e475eff22ee98a86f4e75`;
the contribution/claim templates, JSP-000550 catalog and MathDB applicability
are unchanged. Formal Conjectures advanced to
`039378b7951df701428aa5c6732a94a149a077e1` for an unrelated problem;
its 677 source remains blob `303699d56147eb8edd96b0c493dd2b1e53af23e3`.
The original site still has eight discussion comments and zero proof claims
or expositions. All-state searches and the watched PR/source checks found
no new relevant complete proof or external review. The fixed-length result
still does not meet the whole-problem award requirements.

## Mathlib formalization provenance, 2026-10-26 evening

The pinned dependency lacks the actual map compatibility and approximate
parallelogram theorems, but current Mathlib main contains Michael Stoll's
earlier general results. Compatibility is present at main commit
`69fe4f49ffbc9580a2c3ae6d29591ef6d1d4131e` (5 September 2026, PR43292),
and the general approximate law at
`751af11de0208780dda5326b40c54b3859607d03` (7 September 2026, PR43463).
They are credited with fixed primary links in [LEAN_PAIRING.md](LEAN_PAIRING.md).
The new project modules are specialized fixed-version integration and
canonical-height applications; no first formalization claim is made for
those earlier theorems. No duplicate Mathlib PR is being submitted.

The current monitoring found no new external research review or complete
Erdős677 proof, and no awards/MathDB eligibility change. Formal Conjectures
advanced for unrelated CI work; its 677 source blob remains
`303699d56147eb8edd96b0c493dd2b1e53af23e3`.

### 27 October numerical-height checkpoint

The latest source/competition check found no actionable new proof, review or
eligibility change. Awards remains at `c06d67a66a8ba426c68e475eff22ee98a86f4e75`;
JSP-000550 remains outside the MathDB pilot and requires the original all-length
problem. The Formal Conjectures 677 file remains blob
`303699d56147eb8edd96b0c493dd2b1e53af23e3`. Stoll's previously cited general
Mathlib compatibility/parallelogram results retain their attribution.

The new contribution here is the actual finite-orbit, real-logarithm, interval
and matrix connection to the existing subgroup height lower bounds, including
integer independence in Lean. It is not new canonical-height theory or a
claim to first formalization. The original all-length problem remains
unresolved, so no awards solution PR or whole-problem claim is submitted.


## 27 October 2026 evening recheck

At awards commit `c06d67a66a8ba426c68e475eff22ee98a86f4e75`, the applicable
rules and catalog blobs remain unchanged. JSP-000550 is still Erdős #677,
outside the MathDB pilot, with the original full-quantifier requirement.
The Erdős page still has eight discussion comments and no proof claim.
The relevant Formal Conjectures and Mathlib source blobs are unchanged.
The current original research repository has no external review or PR.

[PR #4288 was closed, unmerged, on 27 October at 09:10:49 UTC](https://github.com/TheJustinSunPrize/awards/pull/4288#issuecomment-6437945721).
Its head remains `3ea4d41bf3fb45fb9e522542a09c6ae042c3aebb`. The maintainer
explicitly described administrative cleanup after more than 30 days without
a response to the external-source hosting requirement. This was not a
mathematical correctness, attribution or award decision and did not reset
priority. The earlier wrong-problem source audit is unaffected.

The all-state search covered six full-date query groups and seventeen updated
query groups. No independently verified new solution or qualifying whole-
problem contribution was found by those queries. This is search evidence,
not a worldwide priority assertion. Exact checked versions are recorded in
`verification/local-monitor.json`.

## 30 December 2026 recheck

Thomas Julsgaard's [preprint, Theorem 1.1](https://aixiv.online/pdf/2612.03214v1)
reports the cases k=5 and k=6. Its [historical discussion on page 2](https://aixiv.online/pdf/2612.03214v1#page=2)
and reference [24] identify this repository's [October length-six proof](https://github.com/MaxwellLaw/erdos-677-research/commit/4c848899628476f8de7fcc9129780de1c0633f58).
The author explicitly says the earlier proof was not independently checked
there. This records a citation and the author's account of public timing.
It supplies no referee verdict or worldwide priority determination.

Both projects use four elliptic curves and effective logarithm bounds. The
last search in the preprint ranges over the earlier start, whereas our
certificate enumerates bounded coefficient vectors. The inspected
[Lean reduction](https://github.com/T-Julsgaard/Erdos677/blob/a81ae3e2cba9c05200dad6be2e576f235a57fd03/src/lean/length-six/Erdos677.erdos_677.R2.H2.R1.H2.R2.lean#L143)
retains hypotheses on the length-six cubic and the cases k≥7.

A separate [six-term classification](https://github.com/tharunekam/math-work/blob/dc080f8a8ce6916fd473d8c0d04c9170819e2889/research/math-fleet/workers/w12/jsp-000550/six-term/README.md)
reports the same three overlapping pairs. Its Lean reduction leaves the
global point exclusion to a separate argument. Sarvesh Kapre's
[separation preprint](https://hexagonmath.org/pdf/2612.05245v1) gives
necessary conditions for a hypothetical collision. No third-party full
computation was repeated in this source review.

The [Erdős discussion](https://www.erdosproblems.com/forum/discuss/677)
and [claim page](https://www.erdosproblems.com/forum/thread/677/proof-claims)
were marked archived. They showed eight comments and no claim. The
[Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1/FormalConjectures/ErdosProblems/677.lean)
still has an open endpoint. The [three public reduction paths](https://lefttosolve.com/p/Erdos677.erdos_677)
also had unresolved premises. These checks did not establish an all-length
solution or counterexample.

At [awards revision f6ef7124](https://github.com/TheJustinSunPrize/awards/tree/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e),
JSP-000550 remained outside the MathDB pilot and required a full solution.
[PR #4846](https://github.com/TheJustinSunPrize/awards/pull/4846) closed
without merge on 30 November. All three exact-ID PRs from the October review
are now closed and unmerged. The revised award process distinguishes
candidate notice from a confirmed award. This project remains ineligible
for a whole-problem claim. The checked sources and exact revisions appear in
[the literature record](../verification/dec30-677.json) and
[the awards record](../verification/dec30-awards.json).

### Stronger results on the ownership graph

Thomas Julsgaard's [version 3 archive](https://doi.org/10.6084/m9.figshare.35163202.v3)
and its [section on prime-power links](https://github.com/T-Julsgaard/Erdos677/blob/a81ae3e2cba9c05200dad6be2e576f235a57fd03/src/research/RESEARCH.md#L1300-L1360)
give a stronger eventual necessity than the degree-three result in our
October note. For each fixed k ≥ 5 and fixed cutoff C ≥ k−1, every pair
of positions must have a link beyond a computable threshold. Taking C = k
gives our cutoff. The stated bounds for fixed positive ε have exponents
1/k − ε and 1/k + ε. The omitted-root series construction already occurs
there. We make no new claim for this method or for eventual full support.

The December manuscript [*Equal LCMs of disjoint blocks*, Theorem F](https://github.com/Ethan-prog-netizen/erdos-677-partial-results-2026-12/blob/d99f88b116363d7368f333fd7855248c8886ad88/ep677/Erdos_677_Partial_Results.tex#L1260-L1296)
also describes quantitative full-grid estimates. Its quantity
u = g / gcd(g, lcm(1,…,k)), with g = gcd(n+i,m+j), divides our packet
H at that pair. Indeed, any prime whose exponent in g exceeds its
exponent in lcm(1,…,k) has a common power above k. Each interval has a
unique multiple of this power, so the maximal power in the common LCM
must belong to the same pair. Conversely H divides g. These are written
results from external sources. This review checked the correspondence
of the definitions without rerunning their full arguments or code.
The possibility of an actual collision with all links present remains.
