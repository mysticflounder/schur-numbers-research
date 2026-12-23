import ClassicalSchur.DomainCertificate

namespace ClassicalSchur.DomainCertificate

private def testBase (x : ℕ) : Fin 3 := if x = 1 then 0 else if x = 2 then 1 else 2
private def testDomains (x : ℕ) : Finset (Fin 3) :=
  if x = 6 then {0, 1, 2} else if x = 7 then {0} else if x = 8 then {1}
  else if x = 9 then {2} else ∅

/-- A three-colour fork, encoded by two exhaustive binary splits. -/
private def testFork : Trace 3 :=
  .split 6 0
    (.delete 7 6 0 (.empty 6))
    (.split 6 1 (.delete 8 6 1 (.empty 6)) (.delete 9 6 2 (.empty 6)))

example : testFork.check testBase 5 9 testDomains = true := by decide
example : (Trace.delete 7 6 1 (.empty 6)).check testBase 5 9 testDomains = false := by decide

/-- Backward propagation from site 7 to site 6. -/
private def testBackwardDomains (x : ℕ) : Finset (Fin 3) :=
  if x = 6 ∨ x = 7 then {0} else ∅

example : (Trace.delete 7 6 0 (.empty 6)).check testBase 5 7 testBackwardDomains = true := by decide

#print axioms Trace.check_sound
#print axioms Trace.no_extension
#print axioms refutation_sound

end ClassicalSchur.DomainCertificate

namespace ClassicalSchur.DomainCertificate

/-- Backward-chain witness at index 527 in `coloring-model/sequence-witnesses.jsonl`.
The five deletions below are selected from its recorded rounds, rather than
a replay of every recorded deletion. -/
private def witnessBase (x : ℕ) : Fin 6 :=
  Fin.ofNat 6 ((#[0, 1, 2, 3, 3, 3, 1, 2, 4, 0, 1, 1, 2, 3, 3, 3, 1, 2, 4, 4, 0, 4, 2, 2, 3, 4, 3, 0, 2, 4, 1, 1, 5, 2, 2, 1, 1, 3, 0, 2, 1, 5, 0, 5, 2, 1, 3, 0, 3, 2, 1, 0, 5, 0, 2, 2, 0, 3, 0, 3, 2, 4, 0, 5, 1, 2, 4, 0, 3, 1, 2, 2, 4, 4, 1, 2, 2, 4, 0, 1, 5, 2, 2, 1, 1, 3, 2, 2, 1, 1, 5, 5, 2, 1, 3, 5, 3, 2, 1, 5, 5, 5, 2, 2, 5, 3, 5, 3, 1, 4, 5, 5, 1, 2, 3, 4, 3, 1, 2, 4, 4, 5, 1, 2, 2, 4, 4, 1, 0, 2, 4, 1, 1, 3, 2, 2, 1, 1, 5, 0, 2, 1, 3, 0, 2, 2, 1, 5, 0, 5, 2, 1, 0, 3, 0, 2, 1, 4, 5, 0, 5, 2, 5, 0, 3, 1, 2, 4, 4, 5, 0, 2, 4, 4, 4, 3, 2, 3, 4, 5, 4, 2, 2, 2, 3]).getD (x-1) 0)
private def witnessDomains (x : ℕ) : Finset (Fin 6) :=
  if x = 186 then {1, 4} else
  if x = 187 then {1, 3} else
  if x = 188 then {2, 3} else
  if x = 189 then {0, 2, 5} else
  if x = 190 then {0, 1} else
  if x = 191 then {0, 1} else
  if x = 192 then {1} else
  if x = 193 then {0, 2} else
  if x = 194 then {2} else
  if x = 195 then {0, 1, 3, 5} else
  if x = 196 then {1, 3} else
  if x = 197 then {3} else
  if x = 198 then {2, 3} else
  if x = 199 then {2} else
  if x = 200 then {0, 1} else
  if x = 201 then {1} else
  if x = 202 then {0, 3, 4} else
  if x = 203 then {2} else
  if x = 204 then {0, 1, 2, 3} else
  if x = 205 then {1} else
  if x = 206 then {1, 3, 4} else
  if x = 207 then {3} else
  if x = 208 then {3, 4} else
  if x = 209 then {1, 2, 3} else
  if x = 210 then {1, 2, 4} else
  if x = 211 then {0, 1, 3} else
  ∅

private def witnessTrace : Trace 6 :=
  .delete 197 211 3 (
  .delete 192 190 1 (
  .delete 190 200 0 (
  .delete 190 211 0 (
  .delete 200 211 1 (
  .empty 211)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
example : witnessTrace.check witnessBase 185 211 witnessDomains = true := by decide

end ClassicalSchur.DomainCertificate

namespace ClassicalSchur.DomainCertificate

/-- Three-colour split in row 31 of `coloring-model/fork-witnesses.jsonl`.
The saved four base deletions and all three saved arms are replayed. -/
private def forkBase (x : ℕ) : Fin 6 :=
  Fin.ofNat 6 ((#[0, 1, 2, 3, 3, 3, 1, 2, 4, 0, 1, 1, 2, 3, 3, 3, 1, 2, 4, 4, 0, 4, 2, 2, 3, 4, 3, 0, 2, 4, 1, 1, 5, 2, 2, 1, 1, 3, 0, 2, 1, 5, 0, 5, 2, 1, 3, 0, 3, 2, 1, 0, 5, 0, 2, 2, 0, 3, 0, 3, 2, 4, 0, 5, 1, 2, 4, 0, 3, 1, 2, 2, 4, 4, 1, 2, 2, 4, 0, 1, 5, 2, 2, 1, 1, 3, 2, 2, 1, 1, 5, 5, 2, 1, 3, 5, 3, 2, 5, 5, 5, 5, 2, 2, 5, 3, 5, 3, 2, 4, 5, 5, 1, 2, 4, 5, 3, 1, 3, 4, 5, 5, 1, 2, 2, 5, 5, 1, 0, 2, 5, 1, 1, 2, 2, 3]).getD (x-1) 0)
private def forkDomains (x : ℕ) : Finset (Fin 6) :=
  if x = 137 then {0, 1, 3, 5} else
  if x = 138 then {1, 4} else
  if x = 139 then {3, 5} else
  if x = 140 then {0, 2} else
  if x = 141 then {0, 2} else
  if x = 142 then {1} else
  if x = 143 then {0, 3, 4} else
  if x = 144 then {0, 4} else
  if x = 145 then {0, 2, 3} else
  if x = 146 then {0, 1, 2} else
  if x = 147 then {1, 3} else
  if x = 148 then {0, 1, 3, 5} else
  if x = 149 then {0, 3, 4} else
  if x = 150 then {2, 5} else
  if x = 151 then {0, 1, 2} else
  if x = 152 then {0, 1} else
  if x = 153 then {0, 1, 4} else
  if x = 154 then {0, 3, 4} else
  if x = 155 then {0, 4} else
  if x = 156 then {0, 1, 2, 3} else
  if x = 157 then {1, 4, 5} else
  if x = 158 then {1, 3, 4} else
  if x = 159 then {0, 3, 4} else
  if x = 160 then {0, 3, 4} else
  if x = 161 then {0, 1, 2, 4, 5} else
  if x = 162 then {0, 1, 2, 3, 4} else
  if x = 163 then {0, 4} else
  if x = 164 then {0, 4} else
  if x = 165 then {0, 3, 4} else
  if x = 166 then {0, 1, 4} else
  if x = 167 then {0, 1, 2, 3, 4, 5} else
  if x = 168 then {4} else
  ∅

private def recordedFork : Trace 6 :=
  .delete 168 159 4 (.delete 168 149 4 (.delete 168 138 4 (.delete 142 153 1 (.split 143 0 (.delete 143 144 0 (.delete 143 153 0 (.delete 143 164 0 (.delete 164 155 4 (.delete 164 144 4 (.empty 144)))))) (.split 143 3 (.delete 143 139 3 (.delete 143 147 3 (.delete 143 148 3 (.delete 143 137 3 (.delete 143 149 3 (.delete 143 158 3 (.delete 143 159 3 (.delete 159 160 0 (.delete 159 149 0 (.empty 149)))))))))) (.delete 143 162 4 (.delete 143 163 4 (.delete 143 165 4 (.delete 163 162 0 (.delete 163 164 0 (.delete 163 153 0 (.delete 153 144 4 (.delete 144 145 0 (.delete 144 154 0 (.delete 144 165 0 (.delete 165 160 3 (.delete 165 159 3 (.delete 165 149 3 (.delete 149 148 0 (.delete 149 159 0 (.empty 159)))))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
example : recordedFork.check forkBase 136 168 forkDomains = true := by decide

end ClassicalSchur.DomainCertificate

namespace ClassicalSchur.DomainCertificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
example : initialDomain forkBase 136 143 = forkDomains 143 := by decide

end ClassicalSchur.DomainCertificate

namespace ClassicalSchur.DomainCertificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
example : recordedFork.check forkBase 136 168 (initialDomain forkBase 136) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
example : witnessTrace.check witnessBase 185 211 (initialDomain witnessBase 185) = true := by decide

end ClassicalSchur.DomainCertificate

namespace ClassicalSchur.DomainCertificate

/-- Binary split in row 1 of `coloring-model/fork-witnesses.jsonl`.
The saved three base deletions and both saved arms are replayed. -/
private def binaryBase (x : ℕ) : Fin 6 :=
  Fin.ofNat 6 ((#[0, 1, 1, 2, 3, 0, 1, 1, 4, 2, 4, 1, 1, 4, 3, 0, 1, 1, 5, 0, 3, 1, 1, 4, 0, 5, 1, 5, 4, 0, 5, 1, 1, 4, 5, 5, 1, 1, 3, 3, 3, 4, 0, 2, 2, 5, 4, 0, 3, 2, 5, 4, 1, 4, 4, 0, 4, 2, 3, 4, 0, 4, 1, 2, 2, 0, 3, 1, 3, 4, 0, 2, 2, 0, 4, 5, 3, 2, 0, 2, 2, 1, 1, 0, 4, 2, 3, 1, 0, 4, 3, 2, 1, 3, 4, 5, 0, 1, 2, 5, 2, 0, 4, 2, 5, 2, 0, 1, 5, 0, 3, 2, 1]).getD (x-1) 0)
private def recordedBinary : Trace 6 :=
  .delete 145 124 3 (.delete 115 121 0 (.delete 115 131 0 (.split 122 1 (.delete 122 124 1 (.delete 122 129 1 (.delete 122 134 1 (.delete 122 139 1 (.delete 122 144 1 (.delete 144 143 0 (.delete 144 138 0 (.delete 144 128 0 (.delete 144 124 0 (.empty 124)))))))))) (.delete 122 137 3 (.delete 137 139 1 (.delete 137 134 1 (.delete 137 144 1 (.delete 137 129 1 (.delete 137 124 1 (.delete 124 125 0 (.delete 124 144 0 (.empty 144))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
example : recordedBinary.check binaryBase 113 145 (initialDomain binaryBase 113) = true := by decide

end ClassicalSchur.DomainCertificate
