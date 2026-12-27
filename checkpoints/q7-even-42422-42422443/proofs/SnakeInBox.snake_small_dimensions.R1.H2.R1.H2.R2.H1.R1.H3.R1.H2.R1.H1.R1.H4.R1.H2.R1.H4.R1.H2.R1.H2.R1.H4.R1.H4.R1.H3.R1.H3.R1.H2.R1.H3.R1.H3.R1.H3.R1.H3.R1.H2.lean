import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit112466
namespace Cert112466
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert112466
namespace Q7.Orbit112466
open Cert112466
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s24365 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035951066443415559) (lf 90117) (lf 90117)) (node (lf 105015105872015) (lf 1080983764853276756) (lf 105015105872015) (lf 105015105872015)) (node (lf 9224371956382669815962) (lf 7010483400919983849484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304359002337) (lf 8560262132181328658494) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 5033271307) (lf 94566053691436) (lf 5033271307) (lf 5033271307)) (node (lf 1126002723126591642) (lf 9371981942711529554020) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598678076773038304280612) (lf 8560226076996030562318) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424565)) (node (node (lf 10256777027746147745798) (lf 8412697177994545545262) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 7047028805) (lf 1044959918052671508) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 999920073622388758) (lf 7584194661) (lf 7584194661)) (lf 3457383)) (node (node (lf 94569074278532) (lf 138550947987514) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839151171) (lf 1022438072832983078) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 8560145024297365651492) (lf 2007219) (lf 2007219)) (lf 125353251864628))) (node (node (node (lf 1204359) (lf 138553767010404) (lf 1204359) (lf 1204359)) (node (lf 11216124826914660876304) (lf 126451891093588) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 140202833862871) (lf 5903624714399380570126) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178761) (lf 1044957172629045318) (lf 3178761) (lf 3178761))) (node (node (lf 1417357) (lf 1135026964408254508) (lf 1417357) (lf 1417357)) (node (lf 17114325179) (lf 139654889193592) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 855765297222090772) (lf 128108608413863) (lf 128108608413863)) (lf 3227973)) (node (node (lf 14698111115) (lf 138550143025198) (lf 14698111115) (lf 14698111115)) (node (lf 6107553867) (lf 140752723296278) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 8560145018799807512602) (lf 7584211023) (lf 7584211023)) (lf 3539315)) (node (node (lf 3288670247) (lf 8412724206189379584058) (lf 3288670247) (lf 3288670247)) (node (lf 12618104419557713788950) (lf 104460248924220) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852433461) (lf 999913477626265638) (lf 7852433461) (lf 7852433461)) (lf 138550947823621))) (node (node (node (lf 1351813) (lf 138554572333168) (lf 1351813) (lf 1351813)) (node (lf 1532083) (lf 1144052858179534934) (lf 1532083) (lf 1532083)) (node (lf 1585320401054597152) (lf 999883789201260558) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277077)) (node (node (lf 5435957261) (lf 1135039059036340268) (lf 5435957261) (lf 5435957261)) (node (lf 14161584323) (lf 1044959917515800588) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738601) (lf 999883789738131478) (lf 66527500738601) (lf 66527500738601)) (lf 3375445)) (node (node (lf 120956615032972) (lf 131948912214068) (lf 120956615032972) (lf 120956615032972)) (node (lf 15906513037) (lf 1022413883174158368) (lf 15906513037) (lf 15906513037)) (node (lf 62129722695761) (lf 140748226265120) (lf 62129722695761) (lf 62129722695761)) (lf 3506559)) (node (node (lf 12550758563) (lf 1135039059975864378) (lf 12550758563) (lf 12550758563)) (node (lf 1777753) (lf 1022425980218163268) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 999917876343930928) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 117656804573268))) (node (node (node (lf 335889) (lf 9371729710346070769708) (lf 335889) (lf 335889)) (node (lf 2023615) (lf 138553095815258) (lf 2023615) (lf 2023615)) (node (lf 141302345375905) (lf 1044913185855340558) (lf 141302345375905) (lf 141302345375905)) (lf 3162407)) (node (node (lf 1543675923) (lf 837765196256067630) (lf 1543675923) (lf 1543675923)) (node (lf 98531217821732469624815622) (lf 124809469083662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 140747555176470) (lf 614443) (lf 614443)) (lf 3195229)) (node (node (lf 1318945) (lf 1080989262411497524) (lf 1318945) (lf 1318945)) (node (lf 53331750412361) (lf 1022421580024102948) (lf 53331750412361) (lf 53331750412361)) (node (lf 9445818464107209818288) (lf 1153040262600785952) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 95666437521454)) (node (node (lf 1062946280693907596) (lf 123153356161102) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123159866687688) (lf 140752723771472) (lf 123159866687688) (lf 123159866687688)) (node (lf 1139548161054703836) (lf 140751984590908) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1080981567373705302)))) (node (node (node (node (lf 548871) (lf 123154228772960) (lf 548871) (lf 548871)) (node (lf 8781442908838841073806) (lf 1026943867054456916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101305051) (lf 1153011673955860492) (lf 15101305051) (lf 15101305051)) (node (lf 17249050865) (lf 140752388079678) (lf 17249050865) (lf 17249050865))) (node (node (lf 10403045515) (lf 981879282807242796) (lf 10403045515) (lf 10403045515)) (node (lf 173726931255340) (lf 138553766903908) (lf 173726931255340) (lf 173726931255340)) (node (lf 128108474179749) (lf 999920073085517838) (lf 128108474179749) (lf 128108474179749)) (lf 3391803)) (node (node (lf 2214797335) (lf 9371927869829187059758) (lf 2214797335) (lf 2214797335)) (node (lf 13490512069) (lf 1022407285433204758) (lf 13490512069) (lf 13490512069)) (node (lf 16980517101) (lf 1153049058022850582) (lf 16980517101) (lf 16980517101)) (lf 3457387)) (node (node (lf 125355869642884) (lf 1026922976333430842) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698569923) (lf 124806381404208) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 999917875538624548) (lf 2056419) (lf 2056419)) (lf 16911859717))) (node (node (node (lf 1335435) (lf 1080990363332509798) (lf 1335435) (lf 1335435)) (node (lf 16174686383) (lf 1144046255204073556) (lf 16174686383) (lf 16174686383)) (node (lf 1144037465621479638) (lf 5682272792713718054926) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293449) (lf 1153040265822011472) (lf 3293449) (lf 3293449))) (node (node (lf 81605370723237347941498886) (lf 1008900882584829996) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 2105535) (lf 1022401787203895308) (lf 2105535) (lf 2105535)) (node (lf 8781695141208057757862) (lf 1153029266679037972) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211591)) (node (node (lf 10805797005) (lf 1026922976333217844) (lf 10805797005) (lf 10805797005)) (node (lf 1663171) (lf 1022413882771505178) (lf 1663171) (lf 1663171)) (node (lf 7449927727) (lf 1153040262198132762) (lf 7449927727) (lf 7449927727)) (lf 3424633)) (node (node (lf 7046832169) (lf 1135030263882711098) (lf 7046832169) (lf 7046832169)) (node (lf 135804653084887) (lf 124809065988156) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523817079) (lf 1153040263003439142) (lf 8523817079) (lf 8523817079)) (lf 1144016568860000314))) (node (node (node (lf 188423) (lf 16912539768) (lf 188423) (lf 188423)) (node (lf 12550824083) (lf 1135030266030194778) (lf 12550824083) (lf 12550824083)) (node (lf 141302345490649) (lf 7674566188674247294990) (lf 141302345490649) (lf 141302345490649)) (lf 3211543)) (node (node (lf 9731956877) (lf 1144052855360962604) (lf 9731956877) (lf 9731956877)) (node (lf 1613893) (lf 1022401787338113038) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 7674566193072293806102) (lf 132506789388489) (lf 132506789388489)) (lf 3473751)) (node (node (lf 4228128795) (lf 138552827101236) (lf 4228128795) (lf 4228128795)) (node (lf 1062970472298791108) (lf 1022424878290599968) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13577312605488510992432) (lf 8117423164328507850784) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 837764097616855084)) (node (node (lf 33538393350181) (lf 1144052856300486714) (lf 33538393350181) (lf 33538393350181)) (node (lf 66526963769429) (lf 1044959921273897028) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988130267224) (lf 1153049059767681072) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 123154362794068))) (node (node (node (lf 598057) (lf 138550008250412) (lf 598057) (lf 598057)) (node (lf 1531963) (lf 8855464099248444571744) (lf 1531963) (lf 1531963)) (node (lf 9445746396616225063072) (lf 7969849201842958352398) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3440941)) (node (node (lf 10403111059) (lf 1080959575597367342) (lf 10403111059) (lf 10403111059)) (node (lf 963880284776317062) (lf 1022401787740766228) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056429) (lf 999903580947726358) (lf 2056429) (lf 2056429)) (lf 3440993)) (node (node (lf 1843361) (lf 126451891093556) (lf 1843361) (lf 1843361)) (node (lf 12396644407632502259728) (lf 1022435873675477028) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958563) (lf 140752387833888) (lf 958563) (lf 958563)) (lf 1035923580867362862)) (node (node (lf 34637904994343) (lf 138553766740046) (lf 34637904994343) (lf 34637904994343)) (node (lf 12765696388745191374874) (lf 140751984681048) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1720444884832141374) (lf 140753058463804) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 138552827502678)))) (node (node (node (node (lf 286739) (lf 138553498271751) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 138553498271828) (lf 1450033) (lf 1450033)) (node (lf 1810651) (lf 140746884087820) (lf 1810651) (lf 1810651)) (node (lf 3162371) (lf 1153040265016705092) (lf 3162371) (lf 3162371))) (node (node (lf 13624369291) (lf 94566053740588) (lf 13624369291) (lf 13624369291)) (node (lf 8523341883) (lf 1135039062928654438) (lf 8523341883) (lf 8523341883)) (node (lf 8707908163813707907236) (lf 7674521155976508391444) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522875)) (node (node (lf 5972959257) (lf 1135030263077404718) (lf 5972959257) (lf 5972959257)) (node (lf 14027399365) (lf 1022424877619511318) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 999887088541499418) (lf 1941733) (lf 1941733)) (lf 3408241)) (node (node (lf 10847144904496058220550) (lf 138550948036666) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51133264076869) (lf 1022431476434206768) (lf 51133264076869) (lf 51133264076869)) (node (lf 1728691) (lf 999895885439959078) (lf 1728691) (lf 1728691)) (lf 102263641718842))) (node (node (node (lf 1597603) (lf 138553901228134) (lf 1597603) (lf 1597603)) (node (lf 16174686353) (lf 8855419057754612645974) (lf 16174686353) (lf 16174686353)) (node (lf 1843297) (lf 7674521152677973508110) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 1153049061915164752) (lf 3244301) (lf 3244301))) (node (node (lf 95667109314694) (lf 8855464070661142249516) (lf 95667109314694) (lf 95667109314694)) (node (lf 1450145) (lf 1022413881831981068) (lf 1450145) (lf 1450145)) (node (lf 62129454243941) (lf 1153040261795479572) (lf 62129454243941) (lf 62129454243941)) (lf 3408207)) (node (node (lf 14832328845) (lf 1144016568389681204) (lf 14832328845) (lf 14832328845)) (node (lf 14698504331) (lf 1022425977399590938) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 999889287967440928) (lf 16175194343) (lf 16175194343)) (lf 3187075)) (node (node (lf 3959808043) (lf 1026922977675739194) (lf 3959808043) (lf 3959808043)) (node (lf 122609976533143) (lf 127558583386172) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 140749300006960) (lf 8523800663) (lf 8523800663)) (lf 125353386082382))) (node (node (node (lf 1237127) (lf 139647037456504) (lf 1237127) (lf 1237127)) (node (lf 33538661720085) (lf 1135032465053483098) (lf 33538661720085) (lf 33538661720085)) (node (lf 141302345474265) (lf 1153009475066789902) (lf 141302345474265) (lf 141302345474265)) (lf 3522847)) (node (node (lf 10805715085) (lf 138550142468142) (lf 10805715085) (lf 10805715085)) (node (lf 97926681115941660810297348) (lf 1022413881966198798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957033582792) (lf 1153009475603660822) (lf 131957033582792) (lf 131957033582792)) (lf 3227993)) (node (node (lf 1812127759) (lf 138553095569460) (lf 1812127759) (lf 1812127759)) (node (lf 1062970471896088716) (lf 1022435873407041568) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 141303419347153) (lf 999906880153747488) (lf 141303419347153) (lf 141303419347153)) (lf 1026915282100977708)) (node (node (lf 33538124849165) (lf 16912121934) (lf 33538124849165) (lf 33538124849165)) (node (lf 103971162662587912732344344) (lf 1022438074980466758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 122058541875260) (lf 2072827) (lf 2072827)) (lf 9060679764))) (node (node (node (lf 1187973) (lf 8412553061706957799468) (lf 1187973) (lf 1187973)) (node (lf 94905178124558541550665770) (lf 1135033564967780448) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811043) (lf 7674728318260832927758) (lf 811043) (lf 811043)) (lf 3440943)) (node (node (lf 14161240211) (lf 981880382318870574) (lf 14161240211) (lf 14161240211)) (node (lf 1035945575395639430) (lf 1022413882368851988) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056431) (lf 8117459187627968741398) (lf 2056431) (lf 2056431)) (lf 3375461)) (node (node (lf 11476967587) (lf 1144046255204073524) (lf 11476967587) (lf 11476967587)) (node (lf 16174948553) (lf 140752723410980) (lf 16174948553) (lf 16174948553)) (node (lf 974899) (lf 1153018272636338212) (lf 974899) (lf 974899)) (lf 95666572296238)) (node (node (lf 91277957943850287122169894) (lf 138554572144718) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610379350227) (lf 140752723869788) (lf 122610379350227) (lf 122610379350227)) (node (lf 141304358887647) (lf 1153030369009254462) (lf 141304358887647) (lf 141304358887647)) (lf 1080983766262743130)))) (node (node (node (node (lf 1204357) (lf 1035953267681312868) (lf 1204357) (lf 1204357)) (node (lf 62125695672361) (lf 125352379449428) (lf 62125695672361) (lf 62125695672361)) (node (lf 16980386013) (lf 1153035863212032012) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 999917877820325958) (lf 3416479) (lf 3416479))) (node (node (lf 1206988890464952324) (lf 1135024765384966188) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 17114325179) (lf 1144052859253276774) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 738671706776043540) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 6107389979) (lf 1035923579860729902) (lf 6107389979) (lf 6107389979)) (node (lf 15638077641) (lf 1022438071759241238) (lf 15638077641) (lf 15638077641)) (node (lf 1941677) (lf 855768595756974106) (lf 1941677) (lf 1941677)) (lf 3359091)) (node (node (lf 15503515811) (lf 8855419042361449857082) (lf 15503515811) (lf 15503515811)) (node (lf 102762974726248130400632900) (lf 140749300326448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131093) (lf 999903582021468198) (lf 8121131093) (lf 8121131093)) (lf 1080966174076698682))) (node (node (node (lf 303109) (lf 131950456012912) (lf 303109) (lf 303109)) (node (lf 3557187619) (lf 1135033564296691798) (lf 3557187619) (lf 3557187619)) (node (lf 53332287299617) (lf 1153003977508569102) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 1044957174105440348) (lf 3162383) (lf 3162383))) (node (node (lf 3288473615) (lf 8855473077860397006892) (lf 3288473615) (lf 3288473615)) (node (lf 140750240481440) (lf 1022425976460066828) (lf 140750240481440) (lf 140750240481440)) (node (lf 66527500754985) (lf 5903651740395191353366) (lf 66527500754985) (lf 66527500754985)) (lf 3211601)) (node (node (lf 14832279693) (lf 139646433083444) (lf 14832279693) (lf 14832279693)) (node (lf 15906513093) (lf 1044959918455324698) (lf 15906513093) (lf 15906513093)) (node (lf 16040911023) (lf 1153018272367902752) (lf 16040911023) (lf 16040911023)) (lf 3383707)) (node (node (lf 11611234443) (lf 1035930176930496570) (lf 11611234443) (lf 11611234443)) (node (lf 9076798002144061571222) (lf 1022431477373730878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089207) (lf 1153025970023153712) (lf 2089207) (lf 2089207)) (lf 16912523342))) (node (node (node (lf 139271) (lf 139654889267326) (lf 139271) (lf 139271)) (node (lf 1466535) (lf 1135033564565127258) (lf 1466535) (lf 1466535)) (node (lf 141302345474209) (lf 999895883829346318) (lf 141302345474209) (lf 141302345474209)) (lf 3195173)) (node (node (lf 14027071633) (lf 8043618181331607306286) (lf 14027071633) (lf 14027071633)) (node (lf 1630279) (lf 1022425976594284558) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 1153018271696814102) (lf 909387) (lf 909387)) (lf 3440987)) (node (node (lf 1288063580436119574) (lf 123153356161076) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 12322920481182758551566) (lf 140752723378208) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419117745) (lf 8117504229121800667168) (lf 141303419117745) (lf 141303419117745)) (lf 94566926450732)) (node (node (lf 97318390243469) (lf 138553095569486) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709622509769) (lf 1022435876628267088) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445872513900345131228) (lf 140750776483900) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 139647037456468))) (node (node (node (lf 1138699) (lf 9371783753541599313964) (lf 1138699) (lf 1138699)) (node (lf 94905178124557991190806554) (lf 138553498468448) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 999907978457432078) (lf 1859747) (lf 1859747)) (lf 3244337)) (node (node (lf 10182836929063844724740) (lf 95665565368366) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 5973286983) (lf 1022425976996937748) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 999913476552523798) (lf 1859755) (lf 1859755)) (lf 3539301)) (node (node (lf 55528357437477) (lf 1026922976333381690) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728595) (lf 1022424878693253158) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 990882084149493796) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144009971924451374)) (node (node (lf 97318524477583) (lf 1026938369496236116) (lf 97318524477583) (lf 97318524477583)) (node (lf 9224371956933029675210) (lf 1152999579327774732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099734106302) (lf 8560226103384309628990) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1026943867054456837))))) (node (node (node (node (node (lf 90119) (lf 1035951068658057312) (lf 90119) (lf 90119)) (node (lf 131403384938639) (lf 119854821228628) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810525) (lf 999887087601975308) (lf 1810525) (lf 1810525)) (node (lf 17249067261) (lf 1153040264614051902) (lf 17249067261) (lf 17249067261))) (node (node (lf 1812062219) (lf 138550008463404) (lf 1812062219) (lf 1812062219)) (node (lf 33539064504365) (lf 1080989262948466788) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076771388835266596) (lf 1153035863346249742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473717)) (node (node (lf 14429642899) (lf 8855419035764380090414) (lf 14429642899) (lf 14429642899)) (node (lf 5973352521) (lf 140752723279892) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 1153042460952985622) (lf 7584194605) (lf 7584194605)) (lf 3506535)) (node (node (lf 1026915284114751620) (lf 1144016568389845050) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698602707) (lf 1044959919260631078) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 1153025969217847332) (lf 2023651) (lf 2023651)) (lf 131950321729588))) (node (node (node (lf 1335431) (lf 138553767026788) (lf 1335431) (lf 1335431)) (node (lf 11879702701) (lf 138553900974164) (lf 11879702701) (lf 11879702701)) (node (lf 140202699612375) (lf 7674512145478718750734) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 140752388145222) (lf 3211529) (lf 3211529))) (node (node (lf 1171471) (lf 9371927868729675431980) (lf 1171471) (lf 1171471)) (node (lf 17114325167) (lf 1022395190134030348) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 140747420958740) (lf 131407143297191) (lf 131407143297191)) (lf 3260741)) (node (node (lf 14698373275) (lf 1144009971320422446) (lf 14698373275) (lf 14698373275)) (node (lf 5302214667) (lf 1022405086678351898) (lf 5302214667) (lf 5302214667)) (node (lf 7584210991) (lf 1153025968546758682) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 7046766631) (lf 8486511182484352008250) (lf 7046766631) (lf 7046766631)) (node (lf 12618104419007622332438) (lf 124807723647036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 8560226090190170095654) (lf 16980549861) (lf 16980549861)) (lf 138550948438074))) (node (node (node (lf 1613957) (lf 1144046255673950320) (lf 1613957) (lf 1613957)) (node (lf 1466531) (lf 8412724223781565628506) (lf 1466531) (lf 1466531)) (node (lf 123710025212121) (lf 1153006176531857422) (lf 123710025212121) (lf 123710025212121)) (lf 3293461)) (node (node (lf 3288604689) (lf 9372026947921477763116) (lf 3288604689) (lf 3288604689)) (node (lf 13624729795) (lf 140752723214348) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 1153006177068728342) (lf 66528037642313) (lf 66528037642313)) (lf 3424597)) (node (node (lf 120957017686156) (lf 8053751860) (lf 120957017686156) (lf 120957017686156)) (node (lf 15906611397) (lf 124805307662368) (lf 15906611397) (lf 15906611397)) (node (lf 62129722499121) (lf 7305766425083811184672) (lf 62129722499121) (lf 62129722499121)) (lf 3539327)) (node (node (lf 12550758539) (lf 9372026955618059157562) (lf 12550758539) (lf 12550758539)) (node (lf 53332287348821) (lf 1022431477776384068) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264583272) (lf 1153040263674527792) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 119852807913479))) (node (node (node (lf 598033) (lf 94563637559340) (lf 598033) (lf 598033)) (node (lf 1368215) (lf 1144034160576233562) (lf 1368215) (lf 1368215)) (node (lf 8302034753247350751392) (lf 140747018305550) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211559)) (node (node (lf 1812111379) (lf 1135009372356165678) (lf 1812111379) (lf 1812111379)) (node (lf 118210990497987) (lf 1044959917650018318) (lf 118210990497987) (lf 118210990497987)) (node (lf 109412288176133264657432618) (lf 7674701301061115166742) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3318163)) (node (node (lf 6509830169) (lf 125352379449396) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192783) (lf 1022424878559035428) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464106941382832) (lf 999920074293477408) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 95666571952174)) (node (node (lf 1062944631225090188) (lf 138553498271822) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15034163400) (lf 1022438076188426328) (lf 15034163400) (lf 15034163400)) (node (lf 2089087) (lf 122060555386940) (lf 2089087) (lf 2089087)) (lf 117656670634070)))) (node (node (node (node (lf 155659) (lf 123154362990688) (lf 155659) (lf 155659)) (node (lf 8781505959783715651726) (lf 1035951066443415636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 139103322218715) (lf 999890386136907788) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050849) (lf 1153049060707205182) (lf 17249050849) (lf 17249050849))) (node (node (lf 11476787339) (lf 1008900880974118956) (lf 11476787339) (lf 11476787339)) (node (lf 1564735) (lf 1144039658134372452) (lf 1564735) (lf 1564735)) (node (lf 134705543946405) (lf 1153042460416114702) (lf 134705543946405) (lf 134705543946405)) (lf 3440955)) (node (node (lf 5972893719) (lf 8412724199592309817390) (lf 5972893719) (lf 5972893719)) (node (lf 14027399367) (lf 1022408384944848918) (lf 14027399367) (lf 14027399367)) (node (lf 1974509) (lf 720660606801412122) (lf 1974509) (lf 1974509)) (lf 3539307)) (node (node (lf 1368103) (lf 1035930175722389562) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 855780692867924016) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 1153040262869221412) (lf 2056371) (lf 2056371)) (lf 16912523316))) (node (node (node (lf 1597579) (lf 1080990363466727526) (lf 1597579) (lf 1597579)) (node (lf 11879686289) (lf 16912416852) (lf 11879686289) (lf 11879686289)) (node (lf 139653010940122) (lf 5903633721598635327502) (lf 139653010940122) (lf 139653010940122)) (node (lf 3326217) (lf 999920077514702928) (lf 3326217) (lf 3326217))) (node (node (lf 783705509597364358) (lf 1135030262943186988) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819243169) (lf 1022405085738827788) (lf 12819243169) (lf 12819243169)) (node (lf 9076843046387410583718) (lf 1153035863748902932) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293511)) (node (node (lf 14832378011) (lf 1080966172666970164) (lf 14832378011) (lf 14832378011)) (node (lf 1794251) (lf 124804905009178) (lf 1794251) (lf 1794251)) (node (lf 8523735119) (lf 999920073890824218) (lf 8523735119) (lf 8523735119)) (lf 3449251)) (node (node (lf 1400875) (lf 9371954898024021098554) (lf 1400875) (lf 1400875)) (node (lf 122610110881943) (lf 124809334456380) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 1153049059096592422) (lf 8121147495) (lf 8121147495)) (lf 9060384846))) (node (node (node (lf 319495) (lf 139646433427461) (lf 319495) (lf 319495)) (node (lf 33538661834789) (lf 9371954915616207143002) (lf 33538661834789) (lf 33538661834789)) (node (lf 123710025179297) (lf 7969714093854136991758) (lf 123710025179297) (lf 123710025179297)) (lf 3326231)) (node (node (lf 10805715087) (lf 95663149187118) (lf 10805715087) (lf 10805715087)) (node (lf 55531042054213) (lf 1022405085873045518) (lf 55531042054213) (lf 55531042054213)) (node (lf 131957033582820) (lf 7969714098252183502870) (lf 131957033582820) (lf 131957033582820)) (lf 3490135)) (node (node (lf 2214780943) (lf 1008926169741606964) (lf 2214780943) (lf 2214780943)) (node (lf 990906280788394124) (lf 1022425977802244128) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13577312605488510795824) (lf 999903581618815008) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 94566926155820)) (node (node (lf 26941055082509) (lf 117653516222542) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287332377) (lf 140752723673156) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040507) (lf 882809985133166652) (lf 1040507) (lf 1040507)) (lf 125353251864660))) (node (node (node (lf 79791760605869320014184452) (lf 1144008871808237612) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34638710399003) (lf 1026943868396666976) (lf 34638710399003) (lf 34638710399003)) (node (lf 827491) (lf 8117423154432903200782) (lf 827491) (lf 827491)) (lf 3457325)) (node (node (lf 12013723795) (lf 95665565319214) (lf 12013723795) (lf 12013723795)) (node (lf 1035937878814244998) (lf 1022405086275698708) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941707) (lf 1153025968278323222) (lf 1941707) (lf 1941707)) (lf 3473761)) (node (node (lf 15100813457) (lf 138553900974132) (lf 15100813457) (lf 15100813457)) (node (lf 12396716465226540187664) (lf 1022438072698765348) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958515) (lf 1153049058693939232) (lf 958515) (lf 958515)) (lf 1080959577006932014)) (node (node (lf 26941189316623) (lf 1144039658134208590) (lf 26941189316623) (lf 26941189316623)) (node (lf 12765696388745191309338) (lf 140752723837016) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1720444884832075838) (lf 999906882167013438) (lf 1720444884832075838) (lf 1720444884832075838)) (lf 1144031962157006934)))) (node (node (node (node (lf 548883) (lf 138553498591328) (lf 548883) (lf 548883)) (node (lf 26941189365777) (lf 1144037459110920276) (lf 26941189365777) (lf 26941189365777)) (node (lf 16980353243) (lf 7969849200743446724620) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 999920076709396548) (lf 3195139) (lf 3195139))) (node (node (lf 1155085) (lf 138550008512556) (lf 1155085) (lf 1155085)) (node (lf 8523341871) (lf 9372026979807314968678) (lf 8523341871) (lf 8523341871)) (node (lf 9003056068993060733092) (lf 7305631310497920057364) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178813)) (node (node (lf 1269787) (lf 9371954891426951331886) (lf 1269787) (lf 1269787)) (node (lf 14564270277) (lf 1022425977131155478) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 1153009475872096282) (lf 15906676909) (lf 15906676909)) (lf 3441009)) (node (node (lf 10847144907794660253702) (lf 1144016568389894202) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51133264076821) (lf 1022435874480783408) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056518695862450) (lf 1153018272770555942) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102263507550266))) (node (node (node (lf 7158066364012550996100) (lf 138553901244518) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1080961229026328720) (lf 1135026967226826838) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332555800657) (lf 7969669057857863204878) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260685) (lf 999920078051573848) (lf 3260685) (lf 3260685))) (node (node (lf 1187857) (lf 1026915281094344748) (lf 1187857) (lf 1187857)) (node (lf 2105521) (lf 124803965485068) (lf 2105521) (lf 2105521)) (node (lf 66527500755045) (lf 999920073488171028) (lf 66527500755045) (lf 66527500755045)) (lf 3440975)) (node (node (lf 10805747853) (lf 125351037091892) (lf 10805747853) (lf 10805747853)) (node (lf 14027415693) (lf 1022431474957811738) (lf 14027415693) (lf 14027415693)) (node (lf 17114734831) (lf 999890387479085088) (lf 17114734831) (lf 17114734831)) (lf 3219847)) (node (node (lf 11745468587) (lf 1135032462905999418) (lf 11745468587) (lf 11745468587)) (node (lf 135804653068439) (lf 17181728828) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 7674701315354766327856) (lf 7986798679) (lf 7986798679)) (lf 126452897726542))) (node (node (node (lf 1368199) (lf 139654889193477) (lf 1368199) (lf 1368199)) (node (lf 11363716799950764785700) (lf 9371972930014716657754) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 123709890961569) (lf 8560027918612425900046) (lf 123709890961569) (lf 123709890961569)) (lf 3211553)) (node (node (lf 11879456909) (lf 1144009971319865390) (lf 11879456909) (lf 11879456909)) (node (lf 15369543875) (lf 124804099702798) (lf 15369543875) (lf 15369543875)) (node (lf 131957033566408) (lf 999889287296352278) (lf 131957033566408) (lf 131957033566408)) (lf 3277145)) (node (node (lf 4228079639) (lf 1144034160575987764) (lf 4228079639) (lf 4228079639)) (node (lf 1062970472298741900) (lf 1022438072430329888) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 141303419314385) (lf 8117459193125526880288) (lf 141303419314385) (lf 141303419314385)) (lf 1035922481355735084)) (node (node (lf 90673421238059478307651620) (lf 117655797940302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103972048106303450790821912) (lf 124809469542470) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089211) (lf 1044939574134423612) (lf 2089211) (lf 2089211)) (lf 16912523348))) (node (node (node (lf 1646725) (lf 8855274919476792344620) (lf 1646725) (lf 1646725)) (node (lf 94905178124558541550665754) (lf 9371981940512506298464) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876195) (lf 1153029266276384782) (lf 1876195) (lf 1876195)) (lf 3457327)) (node (node (lf 7748434236364146507923) (lf 1008901980485746734) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646665) (lf 124804502355988) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 999907978994302998) (lf 1958091) (lf 1958091)) (lf 3391845)) (node (node (lf 12013838499) (lf 16912416820) (lf 12013838499) (lf 12013838499)) (node (lf 16175079633) (lf 1022413883576811558) (lf 16175079633) (lf 16175079633)) (node (lf 811091) (lf 855774093315112996) (lf 811091) (lf 811091)) (lf 138550143131694)) (node (node (lf 91277957943850287122169870) (lf 16912416846) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610379350171) (lf 127558584352872) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304358756543) (lf 7969930293024530235454) (lf 141304358756543) (lf 141304358756543)) (lf 138553095921754)))) (node (node (node (node (lf 1335429) (lf 1080989263820882020) (lf 1335429) (lf 1335429)) (node (lf 62125695672337) (lf 138553766740052) (lf 62125695672337) (lf 62125695672337)) (node (lf 2072797) (lf 999917873928011788) (lf 2072797) (lf 2072797)) (node (lf 3514795) (lf 1153040265150922822) (lf 3514795) (lf 3514795))) (node (node (lf 11610988683) (lf 8412697176895033917484) (lf 11610988683) (lf 11610988683)) (node (lf 1564847) (lf 138554572210288) (lf 1564847) (lf 1564847)) (node (lf 108203214782563847118798918) (lf 7010501419716539875348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567)) (node (node (lf 12550627475) (lf 1080959576134516782) (lf 12550627475) (lf 12550627475)) (node (lf 15638143177) (lf 124809469149206) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 140747823611930) (lf 1957999) (lf 1957999)) (lf 3391859)) (node (node (lf 15503581351) (lf 981886981401952314) (lf 15503581351) (lf 15503581351)) (node (lf 1761367) (lf 140752723509296) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 1153025969352065062) (lf 8121131061) (lf 8121131061)) (lf 1080966174210916410))) (node (node (node (lf 565253) (lf 138554572144645) (lf 565253) (lf 565253)) (node (lf 3557187603) (lf 1080981566367072342) (lf 3557187603) (lf 3557187603)) (node (lf 1585320401323098192) (lf 5903651735997144842254) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178773) (lf 140752388325468) (lf 3178773) (lf 3178773))) (node (node (lf 5435957263) (lf 1035922480349102124) (lf 5435957263) (lf 5435957263)) (node (lf 4765294659) (lf 1022431474018287628) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 693636810013884438) (lf 66528037642341) (lf 66528037642341)) (lf 3244369)) (node (node (lf 87971266199692) (lf 119852807913524) (lf 87971266199692) (lf 87971266199692)) (node (lf 14027366541) (lf 140752723329050) (lf 14027366541) (lf 14027366541)) (node (lf 17114718383) (lf 855771894291857440) (lf 17114718383) (lf 17114718383)) (lf 3408255)) (node (node (lf 11745452195) (lf 1135033562417643578) (lf 11745452195) (lf 11745452195)) (node (lf 9076770979996205891734) (lf 972881979761164350) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 1153029268558086192) (lf 16577781975) (lf 16577781975)) (lf 16912539726))) (node (node (node (lf 204807) (lf 8412499018511429255212) (lf 204807) (lf 204807)) (node (lf 1466519) (lf 1080983765390327898) (lf 1466519) (lf 1466519)) (node (lf 141302345441489) (lf 1153018271159943182) (lf 141302345441489) (lf 141302345441489)) (lf 3227941)) (node (node (lf 14027202705) (lf 8264979110216524578862) (lf 14027202705) (lf 14027202705)) (node (lf 56630687899719) (lf 1022431474152505358) (lf 56630687899719) (lf 56630687899719)) (node (lf 909355) (lf 855766396733718550) (lf 909355) (lf 909355)) (lf 3473755)) (node (node (lf 1288063580436119566) (lf 138553498271796) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 12322920481182758518798) (lf 1022408385884373028) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9445818464107210014928) (lf 999913477223612448) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 138550008913964)) (node (node (lf 792728653582860428) (lf 1026943867054456910) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123159866687688) (lf 1022438075651555408) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153060609606975724) (lf 140751447654460) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 1008923973335646294))) (node (node (node (lf 1006739467) (lf 94563637772332) (lf 1006739467) (lf 1006739467)) (node (lf 1126004372998078634) (lf 1144037459111116896) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 1153030365788028942) (lf 1876069) (lf 1876069)) (lf 3260721)) (node (node (lf 10182981044251920580612) (lf 138550142730286) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7047028807) (lf 1022431474555158548) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 1153035863883120662) (lf 2056395) (lf 2056395)) (lf 3359079)) (node (node (lf 55528894308389) (lf 1035930175722340410) (lf 55528894308389) (lf 55528894308389)) (node (lf 5839167571) (lf 1022425978204897318) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 140748494700580) (lf 2023669) (lf 2023669)) (lf 102263507337268)) (node (node (lf 105015240155279) (lf 138552827101268) (lf 105015240155279) (lf 105015240155279)) (node (lf 9224371956933029675162) (lf 6493920523659648335884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099733975230) (lf 1153035866567475262) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1026943869269082208))))) (node (node (node (node (node (lf 155655) (lf 1080987063388209157) (lf 155655) (lf 155655)) (node (lf 7010555477762724118670) (lf 138553095569492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332555817045) (lf 7010501415318493364236) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249067249) (lf 999920076306743358) (lf 17249067249) (lf 17249067249))) (node (node (lf 9597722763) (lf 1144008871808450604) (lf 9597722763) (lf 9597722763)) (node (lf 1423171021246464044) (lf 1135039062794436708) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 134705812644037) (lf 999917874062229518) (lf 134705812644037) (lf 134705812644037)) (lf 3522869)) (node (node (lf 117657878806662) (lf 981880384332185646) (lf 117657878806662) (lf 117657878806662)) (node (lf 7047094345) (lf 1022401787874983958) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 1044957169407819798) (lf 7315693613) (lf 7315693613)) (lf 3359083)) (node (node (lf 125355399856260) (lf 981886979388637242) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430134467) (lf 140752723427366) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 7969930278730879074340) (lf 2023635) (lf 2023635)) (lf 8926462004))) (node (node (node (lf 1597575) (lf 1144039658604183652) (lf 1597575) (lf 1597575)) (node (lf 132503030849709) (lf 131949449314388) (lf 132503030849709) (lf 132503030849709)) (node (lf 1144037465621479638) (lf 8559955861018387841038) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227913) (lf 1153049061244076102) (lf 3227913) (lf 3227913))) (node (node (lf 3154255887) (lf 8412724198492798189612) (lf 3154255887) (lf 3154255887)) (node (lf 1564849) (lf 1022398488668962828) (lf 1564849) (lf 1564849)) (node (lf 9076870068535266394310) (lf 999903580813508628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342661)) (node (node (lf 981886983751221386) (lf 1144052855495180334) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 6107521091) (lf 1022407285701640218) (lf 6107521091) (lf 6107521091)) (node (lf 8523735143) (lf 999917874867535898) (lf 8523735143) (lf 8523735143)) (lf 3375481)) (node (node (lf 3288670245) (lf 8855446063959214129210) (lf 3288670245) (lf 3288670245)) (node (lf 119311441748119) (lf 124807857881148) (lf 119311441748119) (lf 119311441748119)) (node (lf 16913440996) (lf 1153035864956862502) (lf 16913440996) (lf 16913440996)) (lf 138550947823623))) (node (node (node (lf 1105927) (lf 1144046255808168048) (lf 1105927) (lf 1105927)) (node (lf 1466515) (lf 8855446081551400173658) (lf 1466515) (lf 1466515)) (node (lf 141302345490653) (lf 720654009731645454) (lf 141302345490653) (lf 141302345490653)) (lf 3326229)) (node (node (lf 5436088337) (lf 138550008807468) (lf 5436088337) (lf 5436088337)) (node (lf 14161600707) (lf 1022398488803180558) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642281) (lf 720658407778156566) (lf 66528037642281) (lf 66528037642281)) (lf 3408215)) (node (node (lf 2214813719) (lf 16912121908) (lf 2214813719) (lf 2214813719)) (node (lf 14832672909) (lf 855771896774901792) (lf 14832672909) (lf 14832672909)) (node (lf 62129454063665) (lf 7674701306558673305632) (lf 62129454063665) (lf 62129454063665)) (lf 783720902088310828)) (node (node (lf 6862972516324592599178) (lf 138550948331578) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526426882133) (lf 1022435875822960708) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583256) (lf 1153042462697816112) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 123154228576340))) (node (node (node (lf 335897) (lf 1026915279751774252) (lf 335897) (lf 335897)) (node (lf 2023575) (lf 1144052858447970394) (lf 2023575) (lf 2023575)) (node (lf 9445746397716005191840) (lf 7305766415188206534670) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309863)) (node (node (lf 10134659219) (lf 9371783754641110941742) (lf 10134659219) (lf 10134659219)) (node (lf 127008023060679) (lf 140752723230734) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 7969849206241004863510) (lf 1958125) (lf 1958125)) (lf 3375457)) (node (node (lf 1297089471455625232) (lf 138553766740020) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 62128917192777) (lf 1022425978070679588) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818463007429755056) (lf 1153042461624074272) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 1008901983103090734)) (node (node (lf 1062946280693858444) (lf 1144037459110920270) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794139) (lf 124809469689944) (lf 1794139) (lf 1794139)) (node (lf 1720444884832141422) (lf 140752253059132) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 117656804851798)))) (node (node (node (node (lf 286731) (lf 138553498271749) (lf 286731) (lf 286731)) (node (lf 8781505959783715618958) (lf 1080987063388209236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101305051) (lf 1153018271025725452) (lf 15101305051) (lf 15101305051)) (node (lf 17248952545) (lf 999917877686108228) (lf 17248952545) (lf 17248952545))) (node (node (lf 13624270987) (lf 1026915279752036396) (lf 13624270987) (lf 13624270987)) (node (lf 4228341807) (lf 1144052859119059044) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229124) (lf 140752387686414) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473723)) (node (node (lf 2214797333) (lf 8855446057362144362542) (lf 2214797333) (lf 2214797333)) (node (lf 14564270279) (lf 1022413882503069718) (lf 14564270279) (lf 14564270279)) (node (lf 16175177901) (lf 7010483408616565243930) (lf 16175177901) (lf 16175177901)) (lf 3285391)) (node (node (lf 56628003266595) (lf 1080966172667183162) (lf 56628003266595) (lf 56628003266595)) (node (lf 48933972369477) (lf 1022424879364341808) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 999920074561912868) (lf 1859795) (lf 1859795)) (lf 16912539700))) (node (node (node (lf 1335443) (lf 126452763656294) (lf 1335443) (lf 1335443)) (node (lf 16174686381) (lf 139646433427540) (lf 16174686381) (lf 16174686381)) (node (lf 139653010940118) (lf 675618013457858574) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178765) (lf 1153042464845299792) (lf 3178765) (lf 3178765))) (node (node (lf 79174434898054) (lf 9371954890327439704108) (lf 79174434898054) (lf 79174434898054)) (node (lf 17248542897) (lf 1022407284762116108) (lf 17248542897) (lf 17248542897)) (node (lf 9076870067985174806694) (lf 999917874464882708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342663)) (node (node (lf 10403094669) (lf 102262634922036) (lf 10403094669) (lf 10403094669)) (node (lf 1663115) (lf 1130507970409906202) (lf 1663115) (lf 1663115)) (node (lf 8523735087) (lf 140752387784730) (lf 8523735087) (lf 8523735087)) (lf 3473785)) (node (node (lf 3154485291) (lf 8486529196882861523002) (lf 3154485291) (lf 3154485291)) (node (lf 119311441649815) (lf 15235530812) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 882802288551755824) (lf 8121147479) (lf 8121147479)) (lf 119855827861582))) (node (node (node (lf 581639) (lf 139646903238776) (lf 581639) (lf 581639)) (node (lf 33538661834773) (lf 8486529214475047567450) (lf 33538661834773) (lf 33538661834773)) (node (lf 141302345490641) (lf 8117288046444081840142) (lf 141302345490641) (lf 141302345490641)) (lf 3408159)) (node (node (lf 11879456911) (lf 1026916379263402030) (lf 11879456911) (lf 11879456911)) (node (lf 11953868501719538221060) (lf 1022407284896333838) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1080992019110461640) (lf 8117288050842128351254) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178841)) (node (node (lf 4228128791) (lf 1035947767908483124) (lf 4228128791) (lf 4228128791)) (node (lf 1062963874826322060) (lf 1022431475360464928) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13577312605488242360368) (lf 1153025968949411872) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1026915281966759980)) (node (node (lf 33538393350157) (lf 131948912214094) (lf 33538393350157) (lf 33538393350157)) (node (lf 66526426865689) (lf 1022431477910601798) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007707) (lf 936853181466918972) (lf 1007707) (lf 1007707)) (lf 131950321729620))) (node (node (node (lf 1187975) (lf 837764093925867564) (lf 1187975) (lf 1187975)) (node (lf 33539064487963) (lf 9371972933313251541088) (lf 33539064487963) (lf 33539064487963)) (node (lf 843875) (lf 999903580410855438) (lf 843875) (lf 843875)) (lf 3522861)) (node (node (lf 14161207443) (lf 138550142681134) (lf 14161207443) (lf 14161207443)) (node (lf 8486466154191170060422) (lf 1022407285298987028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 7674728322658879438870) (lf 1941675) (lf 1941675)) (lf 3490145)) (node (node (lf 2617548835) (lf 131949449314356) (lf 2617548835) (lf 2617548835)) (node (lf 12396716473473078722576) (lf 124809469263908) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974947) (lf 7010555471708161441828) (lf 974947) (lf 974947)) (lf 1080959577141149742)) (node (node (lf 34637904994319) (lf 138553900974158) (lf 34637904994319) (lf 34637904994319)) (node (lf 104576584816600607743361050) (lf 124809469722716) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529086) (lf 8117459209618201296958) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1008926169741606919)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144037459715145824) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695688749) (lf 1035953265466703956) (lf 62125695688749) (lf 62125695688749)) (node (lf 16980386013) (lf 999903580276637708) (lf 16980386013) (lf 16980386013)) (node (lf 3227907) (lf 1153042464039993412) (lf 3227907) (lf 3227907))) (node (node (lf 9887652990688889487364) (lf 1144008871808499756) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564859) (lf 138553901121638) (lf 1564859) (lf 1564859)) (node (lf 9003074083391570215076) (lf 7674566191972782178324) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244349)) (node (node (lf 3959644179) (lf 1135032462100693038) (lf 3959644179) (lf 3959644179)) (node (lf 15638012101) (lf 1022431474689376278) (lf 15638012101) (lf 15638012101)) (node (lf 2072813) (lf 999890387076431898) (lf 2072813) (lf 2072813)) (lf 3457393)) (node (node (lf 11745419427) (lf 1135024766324490298) (lf 11745419427) (lf 11745419427)) (node (lf 48933972254741) (lf 1022438073504071728) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 122056931246118) (lf 2007157) (lf 2007157)) (lf 1008908577555300359))) (node (node (node (lf 106501) (lf 1144040758250029158) (lf 106501) (lf 106501)) (node (lf 1466419) (lf 1135030265761759318) (lf 1466419) (lf 1466419)) (node (lf 53332555800609) (lf 8117243010447808053262) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293453) (lf 1153042465382170712) (lf 3293453) (lf 3293453))) (node (node (lf 1140973581) (lf 1135032461966475308) (lf 1140973581) (lf 1140973581)) (node (lf 2105505) (lf 1022421578413490188) (lf 2105505) (lf 2105505)) (node (lf 57731273498665) (lf 1153042460818767892) (lf 57731273498665) (lf 57731273498665)) (lf 3457359)) (node (node (lf 14832378005) (lf 8053702708) (lf 14832378005) (lf 14832378005)) (node (lf 14832722061) (lf 1022435873004388378) (lf 14832722061) (lf 14832722061)) (node (lf 16175194287) (lf 7010555469509138186272) (lf 16175194287) (lf 16175194287)) (lf 3416479)) (node (node (lf 11611234467) (lf 9371972912422530613306) (lf 11611234467) (lf 11611234467)) (node (lf 9076798002144061571270) (lf 17181925436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 7969849220534656024624) (lf 17114783975) (lf 17114783975)) (lf 131950455947342))) (node (node (node (lf 1630343) (lf 139654889250942) (lf 1630343) (lf 1630343)) (node (lf 93091568025196665124454420) (lf 8855473103149164445786) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 141302345474257) (lf 1153011674090078222) (lf 141302345474257) (lf 141302345474257)) (lf 3244321)) (node (node (lf 14026940557) (lf 837765193437495342) (lf 14026940557) (lf 14026940557)) (node (lf 15369576645) (lf 855762001170251790) (lf 15369576645) (lf 15369576645)) (node (lf 892971) (lf 999890386807996438) (lf 892971) (lf 892971)) (lf 3359067)) (node (node (lf 4228079631) (lf 1026943867054456884) (lf 4228079631) (lf 4228079631)) (node (lf 44535523106831) (lf 124809469231136) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419314353) (lf 999907979665391648) (lf 141303419314353) (lf 141303419314353)) (lf 1080958477495304236)) (node (node (lf 90673421184014633310388236) (lf 1080983764853276750) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 103972048137830297584074776) (lf 1044959921408114758) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056411) (lf 140750239547452) (lf 2056411) (lf 2056411)) (lf 16912539732))) (node (node (node (lf 1646737) (lf 837764096744439852) (lf 1646737) (lf 1646737)) (node (lf 94905178124558541550600218) (lf 1135039062526001248) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892579) (lf 7674737325460087685134) (lf 1892579) (lf 1892579)) (lf 3522863)) (node (node (lf 1220629) (lf 1026916379263664174) (lf 1220629) (lf 1220629)) (node (lf 4899528773) (lf 855765299705135124) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 1153030366324899862) (lf 1958059) (lf 1958059)) (lf 3424613)) (node (node (lf 11476983971) (lf 139646433427508) (lf 11476983971) (lf 11476983971)) (node (lf 16174948497) (lf 855775195309785126) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 882795691481989156) (lf 811059) (lf 811059)) (lf 138550143148078)) (node (node (lf 91277957943849737030778894) (lf 139646433427534) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610245066907) (lf 17181728990) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 8117504245614475083838) (lf 140203773386943) (lf 140203773386943)) (lf 138553095938138)))) (node (node (node (node (lf 1597573) (lf 1080989263955099748) (lf 1597573) (lf 1597573)) (node (lf 11215841098488869093392) (lf 1144039658134208596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123710025195735) (lf 1153040261258608652) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 999920076843614278) (lf 3547567) (lf 3547567))) (node (node (lf 1155211) (lf 8486484153190006341676) (lf 1155211) (lf 1155211)) (node (lf 2089151) (lf 1144046255204139120) (lf 2089151) (lf 2089151)) (node (lf 108203214782563847118798886) (lf 792714902304587796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178821)) (node (node (lf 14698111123) (lf 1135039059170557998) (lf 14698111123) (lf 14698111123)) (node (lf 8560262142083443769540) (lf 138003608682518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584211047) (lf 7969849208440028119066) (lf 7584211047) (lf 7584211047)) (lf 3424627)) (node (node (lf 1035923583015338118) (lf 1135026965347778618) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106488855) (lf 140749300523056) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 999907980068044838) (lf 7852564565) (lf 7852564565)) (lf 102263507845178))) (node (node (node (lf 1155205) (lf 138554572316784) (lf 1155205) (lf 1155205)) (node (lf 3959840803) (lf 1135039061854912598) (lf 3959840803) (lf 3959840803)) (node (lf 1585320401323098144) (lf 7010456380421731205134) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3195157) (lf 140753059430504) (lf 3195157) (lf 3195157))) (node (node (lf 2214731789) (lf 1135033561478119468) (lf 2214731789) (lf 2214731789)) (node (lf 5570601027) (lf 1022435872064864268) (lf 5570601027) (lf 5570601027)) (node (lf 62129454227529) (lf 7010456384819777716246) (lf 62129454227529) (lf 62129454227529)) (lf 3260753)) (node (node (lf 120957017735316) (lf 123151745450036) (lf 120957017735316) (lf 120957017735316)) (node (lf 15906611409) (lf 1022407286104293408) (lf 15906611409) (lf 15906611409)) (node (lf 1974385) (lf 936836688792485920) (lf 1974385) (lf 1974385)) (lf 3441023)) (node (node (lf 12550791339) (lf 9371981919621785370682) (lf 12550791339) (lf 12550791339)) (node (lf 9076798002144061472918) (lf 1022435875420307518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023655) (lf 1153030368069730352) (lf 2023655) (lf 2023655)) (lf 139646433083399))) (node (node (node (lf 335879) (lf 783720901215895596) (lf 335879) (lf 335879)) (node (lf 1564839) (lf 1135039062123348058) (lf 1564839) (lf 1564839)) (node (lf 123709622460577) (lf 855761998687207438) (lf 123709622460577) (lf 123709622460577)) (lf 3260709)) (node (node (lf 7674638256168252850316) (lf 8412553062806469427246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 56630687948871) (lf 1022435872199081998) (lf 56630687948871) (lf 56630687948871)) (node (lf 811083) (lf 936831191234347030) (lf 811083) (lf 811083)) (lf 3490139)) (node (node (lf 1288063580436086798) (lf 1144037459110920244) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 12322920480632667160590) (lf 1022413883442593828) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9445818464107210014896) (lf 1153035864554209312) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 138550008930348)) (node (node (lf 1062946280693907620) (lf 1035951066443415630) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15034163414) (lf 124809469624400) (lf 15034163414) (lf 15034163414)) (node (lf 1153060609606975708) (lf 122060286918716) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 1026938371845161046))) (node (node (node (lf 1812045835) (lf 981879282807193644) (lf 1812045835) (lf 1812045835)) (node (lf 1126004372998078618) (lf 1144052858850623584) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731139018789) (lf 8117504219226196017166) (lf 57731139018789) (lf 57731139018789)) (lf 3309873)) (node (node (lf 10000416900) (lf 1144009971320127534) (lf 10000416900) (lf 10000416900)) (node (lf 5436416069) (lf 1022435872601735188) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 999917874599100438) (lf 1663147) (lf 1663147)) (lf 3408231)) (node (node (lf 55528894341157) (lf 1080966172667134010) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107603027) (lf 1022431475763118118) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 7969849213937586257956) (lf 2007267) (lf 2007267)) (lf 8926167092)) (node (node (lf 131403519221903) (lf 1008926169741606996) (lf 131403519221903) (lf 131403519221903)) (node (lf 9224371956933029609626) (lf 666609714691473420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099197104318) (lf 8117540274411494113342) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 1026943867054456839))))) (node (node (node (node (node (lf 286727) (lf 1080987063388209159) (lf 286727) (lf 286727)) (node (lf 8781505959783715651750) (lf 1144034160575987796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 191321466445914) (lf 7231862344203410636812) (lf 191321466445914) (lf 191321466445914)) (node (lf 17249067233) (lf 1153042463637340222) (lf 17249067233) (lf 17249067233))) (node (node (lf 10403029131) (lf 963864884029325356) (lf 10403029131) (lf 10403029131)) (node (lf 173726931304492) (lf 9372026978707803340900) (lf 173726931304492) (lf 173726931304492)) (node (lf 134705812644005) (lf 1153040261392826382) (lf 134705812644005) (lf 134705812644005)) (lf 3359035)) (node (node (lf 1677910037) (lf 1135026964542472238) (lf 1677910037) (lf 1677910037)) (node (lf 7047159881) (lf 1022405086409916438) (lf 7047159881) (lf 7047159881)) (node (lf 16175177957) (lf 140752387751958) (lf 16175177957) (lf 16175177957)) (lf 3391851)) (node (node (lf 1026915284114751620) (lf 1008908577555513402) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430134419) (lf 96763667513392) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 8117540260117842952228) (lf 2023603) (lf 2023603)) (lf 9060679732))) (node (node (node (lf 1204363) (lf 1144039658738401380) (lf 1204363) (lf 1204363)) (node (lf 11879702673) (lf 138554572144724) (lf 11879702673) (lf 11879702673)) (node (lf 123160269373654) (lf 1153002877996924942) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260681) (lf 999917878491414608) (lf 3260681) (lf 3260681))) (node (node (lf 5301985295) (lf 8855446056262632734764) (lf 5301985295) (lf 5301985295)) (node (lf 1564833) (lf 1022399588180606988) (lf 1564833) (lf 1564833)) (node (lf 9076870068535266394278) (lf 1153025968144105492) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162439)) (node (node (lf 10805797013) (lf 102260219002932) (lf 10805797013) (lf 10805797013)) (node (lf 6107521035) (lf 1022408385213284378) (lf 6107521035) (lf 6107521035)) (node (lf 7449927759) (lf 8560262112390119358490) (lf 7449927759) (lf 7449927759)) (lf 3408249)) (node (node (lf 7046766629) (lf 1008908579166224442) (lf 7046766629) (lf 7046766629)) (node (lf 122610110881991) (lf 124808529051708) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 999917875672842278) (lf 2023543) (lf 2023543)) (lf 138550948454458))) (node (node (node (lf 122887) (lf 16912523384) (lf 122887) (lf 122887)) (node (lf 12550824099) (lf 1008926171352268890) (lf 12550824099) (lf 12550824099)) (node (lf 123710025179345) (lf 7010483402019495477262) (lf 123710025179345) (lf 123710025179345)) (lf 3162391)) (node (node (lf 5436219409) (lf 1144008871808794668) (lf 5436219409) (lf 5436219409)) (node (lf 8338874188302428700867) (lf 1022399588314824718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 7010483406417541988374) (lf 132506789404901) (lf 132506789404901)) (lf 3424599)) (node (node (lf 2214813711) (lf 139646433132596) (lf 2214813711) (lf 2214813711)) (node (lf 15906611341) (lf 1022421579755667488) (lf 15906611341) (lf 15906611341)) (node (lf 13577312605488510992464) (lf 7969849211738563002400) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 94566925893676)) (node (node (lf 1417261) (lf 1144016568390189114) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 124809469526084) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264484952) (lf 140752387964976) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 123151745449991))) (node (node (node (lf 598041) (lf 94566053478444) (lf 598041) (lf 598041)) (node (lf 1107989973884518550) (lf 8486529217773582450784) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9445746397716005126304) (lf 7674701296663068655630) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375405)) (node (node (lf 10403094675) (lf 1035923578652573742) (lf 10403094675) (lf 10403094675)) (node (lf 127008023044291) (lf 1022399588717477908) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 8117423158830949711894) (lf 1941731) (lf 1941731)) (lf 3408225)) (node (node (lf 1319057) (lf 1144039658134208564) (lf 1319057) (lf 1319057)) (node (lf 62128917192721) (lf 1022431475628900388) (lf 62128917192721) (lf 62128917192721)) (node (lf 974965) (lf 1044957170078908448) (lf 974965) (lf 974965)) (lf 1026916381478387758)) (node (node (lf 1433647) (lf 125352379449422) (lf 1433647) (lf 1433647)) (node (lf 12765696388745191374922) (lf 1044959922616074328) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14093884496544902529086) (lf 17181687868) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 138552827486294)))) (node (node (node (node (lf 548875) (lf 138553498574944) (lf 548875) (lf 548875)) (node (lf 8781505959233624260750) (lf 123153356161108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16980353243) (lf 972854491232043020) (lf 16980353243) (lf 16980353243)) (node (lf 1157564759124345056) (lf 8560262135479863541828) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 11476885643) (lf 1080958476085788716) (lf 11476885643) (lf 11476885643)) (node (lf 69823216705583) (lf 1080990362460094566) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229092) (lf 1153049057485979662) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506491)) (node (node (lf 5972893717) (lf 1008901982096457774) (lf 5972893717) (lf 5972893717)) (node (lf 15638012103) (lf 124804636573718) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 7969714100451206758426) (lf 16980484325) (lf 16980484325)) (lf 3375473)) (node (node (lf 10846892702916925472774) (lf 102262635135034) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 46734814781461) (lf 1022425978875985968) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 140752387866660) (lf 1859763) (lf 1859763)) (lf 139646903238708))) (node (node (node (lf 1597587) (lf 126452897874022) (lf 1597587) (lf 1597587)) (node (lf 132503030833297) (lf 139654889193556) (lf 132503030833297) (lf 132503030833297)) (node (lf 139652943790294) (lf 7010438366023221690382) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195149) (lf 140752388227152) (lf 3195149) (lf 3195149))) (node (node (lf 95667176464518) (lf 8486529189186280128556) (lf 95667176464518) (lf 95667176464518)) (node (lf 17248542881) (lf 1022408384273760268) (lf 17248542881) (lf 17248542881)) (node (lf 1908841) (lf 8560262109091584475156) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 14832328853) (lf 138550947823668) (lf 14832328853) (lf 14832328853)) (node (lf 14698504387) (lf 1022424877887946778) (lf 14698504387) (lf 14698504387)) (node (lf 7449731119) (lf 7010501426313609642016) (lf 7449731119) (lf 7449731119)) (lf 3506553)) (node (node (lf 3959791659) (lf 8855464078357723643962) (lf 3959791659) (lf 3959791659)) (node (lf 122609976631447) (lf 127550328954940) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800679) (lf 972874282441343024) (lf 8523800679) (lf 8523800679)) (lf 123154362794062))) (node (node (node (lf 1171591) (lf 139646433427463) (lf 1171591) (lf 1171591)) (node (lf 29140480991253) (lf 1026940569861783642) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025113761) (lf 999887087736193038) (lf 123710025113761) (lf 123710025113761)) (lf 3490079)) (node (node (lf 14026940559) (lf 95665565106222) (lf 14026940559) (lf 14026940559)) (node (lf 11953940559313576148996) (lf 1022408384407977998) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108541542600) (lf 999887088273063958) (lf 128108541542600) (lf 128108541542600)) (lf 3211609)) (node (node (lf 4228128783) (lf 119854821228596) (lf 4228128783) (lf 4228128783)) (node (lf 1062970472298791052) (lf 972865487086747680) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 141303419363537) (lf 7674728328156437577760) (lf 141303419363537) (lf 141303419363537)) (lf 1026915279751708679)) (node (node (lf 59927477755949) (lf 8053751886) (lf 59927477755949) (lf 59927477755949)) (node (lf 66526963769369) (lf 1022435875957178438) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007675) (lf 972881979022753852) (lf 1007675) (lf 1007675)) (lf 8926462036))) (node (node (node (lf 1646727) (lf 837764094328520748) (lf 1646727) (lf 1646727)) (node (lf 34638576115739) (lf 8855473106447699329120) (lf 34638576115739) (lf 34638576115739)) (node (lf 811075) (lf 1153025967741452302) (lf 811075) (lf 811075)) (lf 3408175)) (node (node (lf 12013756563) (lf 963865983540953134) (lf 12013756563) (lf 12013756563)) (node (lf 1035945575462789254) (lf 1022408384810631188) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958115) (lf 999906879482658838) (lf 1958115) (lf 1958115)) (lf 3514795)) (node (node (lf 11208532131) (lf 138554572144692) (lf 11208532131) (lf 11208532131)) (node (lf 15101206729) (lf 1044959919126413348) (lf 15101206729) (lf 15101206729)) (node (lf 974931) (lf 8560081973902582349860) (lf 974931) (lf 974931)) (lf 95666438078510)) (node (node (lf 34637770711055) (lf 131949449314382) (lf 34637770711055) (lf 34637770711055)) (node (lf 12765696388194831515674) (lf 1044959922884509788) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358953183) (lf 999907981678657598) (lf 141304358953183) (lf 141304358953183)) (lf 1008926172358901850)))) (node (node (node (node (lf 1138821) (lf 1035953267547095140) (lf 1138821) (lf 1138821)) (node (lf 62125695688721) (lf 1080989262411497556) (lf 62125695688721) (lf 62125695688721)) (node (lf 1843421) (lf 1153025967607234572) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 140752388128836) (lf 3293443) (lf 3293443))) (node (node (lf 1206973497100812292) (lf 963864886311043116) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819325103) (lf 1144040757646000230) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 999887088138846228) (lf 1892455) (lf 1892455)) (lf 3309885)) (node (node (lf 3959644171) (lf 9371972905825460846638) (lf 3959644171) (lf 3959644171)) (node (lf 14564335817) (lf 1022435872735952918) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 1153018271965249562) (lf 16980484269) (lf 16980484269)) (lf 3482023)) (node (node (lf 127005338427555) (lf 8412697184591615311930) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132995510293) (lf 1044959919931719728) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131109) (lf 140748628918310) (lf 8121131109) (lf 8121131109)) (lf 1026922978548154426))) (node (node (node (lf 172037) (lf 131950321795184) (lf 172037) (lf 172037)) (node (lf 3959857203) (lf 9371954913417183887446) (lf 3959857203) (lf 3959857203)) (node (lf 53332555735073) (lf 999881590177972238) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326221) (lf 140752388292696) (lf 3326221) (lf 3326221))) (node (node (lf 2214731791) (lf 9371972904725949218860) (lf 2214731791) (lf 2214731791)) (node (lf 17248428193) (lf 1022424876948422668) (lf 17248428193) (lf 17248428193)) (node (lf 66528037642343) (lf 140752387735572) (lf 66528037642343) (lf 66528037642343)) (lf 3490127)) (node (node (lf 14832377997) (lf 16912072756) (lf 14832377997) (lf 14832377997)) (node (lf 14832771269) (lf 1022438072027676698) (lf 14832771269) (lf 14832771269)) (node (lf 17114718439) (lf 999895885037305888) (lf 17114718439) (lf 17114718439)) (lf 3359103)) (node (node (lf 12550774955) (lf 8855473085556978401338) (lf 12550774955) (lf 12550774955)) (node (lf 8191327264458147414166) (lf 1022424880303865918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 999903582692556848) (lf 17114783959) (lf 17114783959)) (lf 9060679758))) (node (node (node (lf 57349) (lf 139654889193479) (lf 57349) (lf 57349)) (node (lf 1564851) (lf 1035947769116541018) (lf 1564851) (lf 1564851)) (node (lf 123709890896033) (lf 1153012773601722382) (lf 123709890896033) (lf 123709890896033)) (lf 3277089)) (node (node (lf 11879587985) (lf 837765193840148526) (lf 11879587985) (lf 11879587985)) (node (lf 1026930679425286276) (lf 1022424877082640398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909411) (lf 999895884366217238) (lf 909411) (lf 909411)) (lf 3391835)) (node (node (lf 4228046863) (lf 1080987063388209204) (lf 4228046863) (lf 4228046863)) (node (lf 12322920481182758551622) (lf 1044959918857977888) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132506789224625) (lf 1153030366995988512) (lf 132506789224625) (lf 132506789224625)) (lf 1080958476085460999)) (node (node (lf 90673421238057828838834188) (lf 119854821228622) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103972048137830297449857048) (lf 140752723689542) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056379) (lf 140750642249788) (lf 2056379) (lf 2056379)) (lf 139646903238740))) (node (node (node (lf 109960827551876) (lf 1135009372221947948) (lf 109960827551876) (lf 109960827551876)) (node (lf 94905178115550791936065562) (lf 9372026976508780085344) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859779) (lf 7969885230639977381902) (lf 1859779) (lf 1859779)) (lf 3211569)) (node (node (lf 46732801155093) (lf 1080959575597416494) (lf 46732801155093) (lf 46732801155093)) (node (lf 5436416071) (lf 1022424877485293588) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 8117504223624242528278) (lf 1859787) (lf 1859787)) (lf 3457381)) (node (node (lf 1351717) (lf 139654889193524) (lf 1351717) (lf 1351717)) (node (lf 1080987069898621072) (lf 1022421580158320678) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 679987) (lf 972867685371576356) (lf 679987) (lf 679987)) (lf 1144009971790233646)) (node (node (lf 97318524510351) (lf 139654889193550) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610245001371) (lf 140753059471464) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099734106334) (lf 999913479236878398) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1144034161180262490)))) (node (node (node (node (lf 1138823) (lf 125353252028516) (lf 1138823) (lf 1138823)) (node (lf 11216124826914795094032) (lf 1080990361923141716) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 140202833862875) (lf 140752387670028) (lf 140202833862875) (lf 140202833862875)) (node (lf 3383707) (lf 1153042464174211142) (lf 3383707) (lf 3383707))) (node (node (lf 1187981) (lf 981879284820557868) (lf 1187981) (lf 1187981)) (node (lf 17114325167) (lf 1144052859924365424) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 1153018271562596372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195205)) (node (node (lf 12550627467) (lf 9372026949020989390894) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 1044959918186889238) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 999903581216161818) (lf 8523751535) (lf 8523751535)) (lf 3506547)) (node (node (lf 2751782949) (lf 9371927876426256826426) (lf 2751782949) (lf 2751782949)) (node (lf 12618104419557713788998) (lf 140754334122032) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564533) (lf 1153030367398641702) (lf 7852564533) (lf 7852564533)) (lf 102263642062906))) (node (node (node (lf 1220741) (lf 138554572144647) (lf 1220741) (lf 1220741)) (node (lf 3959840787) (lf 138552827379798) (lf 3959840787) (lf 3959840787)) (node (lf 1585320401323032608) (lf 7969687072256372719630) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227925)) (node (node (lf 3288473613) (lf 1080958476622889004) (lf 3288473613) (lf 3288473613)) (node (lf 13356277955) (lf 124809469067276) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 7969687076654419230742) (lf 62129454227497) (lf 62129454227497)) (lf 3342673)) (node (node (lf 120957017735308) (lf 125351037141044) (lf 120957017735308) (lf 120957017735308)) (node (lf 14832771213) (lf 1022408385615937568) (lf 14832771213) (lf 14832771213)) (node (lf 62129856913489) (lf 122056528592928) (lf 62129856913489) (lf 62129856913489)) (lf 3473791)) (node (node (lf 11745452171) (lf 1080966173204283450) (lf 11745452171) (lf 11745452171)) (node (lf 9076798001593970114710) (lf 1044959920871243838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 1153035865627951152) (lf 2023639) (lf 2023639)) (lf 139647037456462))) (node (node (node (lf 204817) (lf 1135002775152082988) (lf 204817) (lf 204817)) (node (lf 1564823) (lf 9372026973210245202010) (lf 1564823) (lf 1564823)) (node (lf 141302345441441) (lf 122055320633358) (lf 141302345441441) (lf 141302345441441)) (lf 3309861)) (node (node (lf 1204243) (lf 8855274920576303972398) (lf 1204243) (lf 1204243)) (node (lf 98530627489893313900199942) (lf 1022438071222370318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 122055857504278) (lf 811051) (lf 811051)) (lf 3539291)) (node (node (lf 1288063580033433614) (lf 1035953265466703924) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1712209) (lf 124805576097828) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 999917875270189088) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1144008872278605868)) (node (node (lf 8707655931444491223180) (lf 1080987063388209230) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564376776) (lf 1044959922079203408) (lf 14564376776) (lf 14564376776)) (node (lf 1153060609606910172) (lf 1044953867785797692) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 1035945571099918422))) (node (node (node (lf 2885787659) (lf 1080958476085739564) (lf 2885787659) (lf 2885787659)) (node (lf 1126004372998013082) (lf 1135033565236215908) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 107598678076773038304280644) (lf 999913476015652878) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375413)) (node (node (lf 1237015) (lf 963865985822670894) (lf 1237015) (lf 1237015)) (node (lf 5973286981) (lf 1022438071625023508) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 1153040261929697302) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424615)) (node (node (lf 88253503491431971867082756) (lf 102262635085882) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107619411) (lf 1022435873809694758) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 999903581887250468) (lf 2007251) (lf 2007251)) (lf 9060384820)) (node (node (lf 96218744414351) (lf 1026940568519524436) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224362949183415074970) (lf 999881590043754508) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9408965512754617893054) (lf 999917877283455038) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 1026943869403299936))))))
set_option maxRecDepth 524288 in
private def p24365 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a7e01f8e9e9d37015474d4ebb8ba23aea75ec52b1d7939fe2e98e7e833b014c0ce42ed80aa0bb2178c05505e10bae02a82ea85d3015417442ef80aa0bba2fdc5d30bf517e62e985f88bfb174c2fe45f78ba617da2ffc5d30bfd38fe2e98e3e87fb17541fe43fb8baa0fea200c5d508010fe62ea83f887ff17541ff4e53881e394a2eec5d10bb90b1e23b82c68163013c05844ad88ea12b2082c051020902be02780ae8157013c05540ad809e02b207ec03f01f9123e239848e892711cc24944ab88ea12aa254c4750951129e23a84a6894b11d42524181808206020c4c041031106160208184830f01040c342d780860b5a13ec5d704f912462398490892b11cc24a45e18ba217822efc5d10bbd176e2e885da8bb317442ec4f45809e3d1279cc0411e713bde2ea8ef69da7014c7694c09839a072460446118c2200527a7c0ab01163d3604684fe858b0bb423b82c50b253d2e27c81c30382164c7a4c385070e00ca7a3cd411bb610e46f04f45819e3d0a161c2c305d53d0e04680ac9e8317342e7899c9e7f17342e58a649e7b01541db4f3b88d611b453f4a398b5e16c451c4c9598de07ac6cd4c93861a0c4c1634c21992a30841aa8c929e73008c0c24def98da37dc1aa8dee9a87350c62383551a89374e39b86f08cd71c5c3354dcb9b96374a35ac7170d69372e23e8dca87ef006400b83f702493cde11681e49e5f00f40208f2e8def094c341c6f70e2e1a0a79ac4f50ac139de73b85789e67067c5c14f239e4601aa798c06b1e460262797c1b703c53cb629985f89e570dcc2ad46d58daa1ce4372843a9e5314d4114855c9e4f1c5c37b449b8a4a126a312c7230c4a01aa78bcf1700d5191e39886468e371cd438d85788c4f189c0354e8d8d9e18f6399863c8c5f18bc74682209e4b01ac04a8f239e36188a790c65502c93c7e028805304cd3c762cf871d8e561c742bc46d18e461b4231cc7310c713abe2d9839f1d5e126a78dc7330c5d035e06b80769e33036403b46278c4e03ec38686409d3b01ac74e86d29e2f189439186ba845f08bc03b465b8e46196a78ac23100ed3c4e1128f118a6a082a787c2751e060fba786c383058a0ba2785c26701d20412784cef707fe13fc1c5838903723c1e0da80329e0b09241238ec89e071a4434d86de9d6f174c2da85370bf139ce73986d484f709ec2fc46c78e561b1a382c4e30a8e3adc38246b78dde1ada780c69b0d213bfe111820a8e031c5c3804efd8a9208441034efb8b9e04641f5427f824609fa357c7390d5d127e236849e9df316bc29285e49def13dc2c683fe9d8f0b7424d4e4f8bae06f476385150bae16047274ef5819a02b2766c5090c12176a724c3b104cd391e20b842a8503175c72382811c92091c1248ecc9cdf175c2ee85df0b0239ba779ce9d00d5391e2eb84fd0382070c7234ef1814e3232777c37f074109ee2c3827a9ddb147c2f24eeb8a6a1582384c70909c53ba62db85f69d97175c2c8824704923b2c2004ee7882e02840b4813e84ff175c0de829704fd3b960de84fe9dc7182c4b94e5b8a32396a770c1b71cb53b7e39c86d48bd7172c2f54edd8a5617aa76dc405128539b62eb8e6c9db314cc2fe4ed7852a1bb62eb824104f9186e30d86ec9dab175c13f43bd88360d3a1dbc3bd0b0a0eda2f3c5cb0b5e14942f34ed388ea11e40ce4e4d9c9a179230fc61f0e0a138a36ec61b0db93b462eb82809d9f1cd436b4ecd86623b2e19780329d930cb419480329d8f0a5c13d46198c321b5a762c6ff0e793b0e23b847900653b0628a89729d7f175c14a827e9d7b16c42f24ebb882a14542ef4eb98e6e1c3a75bc7390e1d3ad628f86758b96179a30ec61d0ce93aae1208eaa8dff1cac37f4eb38e7a1792278c4f509e209ea383c70709c5127e16e849e9d63180c4b94eaf8e021c5c3644ead89c61b6c38b87089d5713d4278829504f53aa611681dc9d4f0dec1cf45e58b961792752c4f509ca396a751c383077d19ce38b86728bdb172c0d8828f03ea17b433987170e7d3a86058802702093a7e07280fc9d3b1c343134e9b857e0baa74cc04102de061274bc5bf0209390e2de8e42894711d425184fe830705bc0c14e9580aa0b0c1744e419c820bbc749c30906160d22748c05300ed3a3e19584fe9d1b1ccc33b4e8b86160dda744c055061e01da6b5cd6b0a8a3572743c2a9054a34e2742c2a9056634d2741c3190aa61342740c2a705620ad46dc46598e661962000c00f0006000403582df0c421a9e39886a68d1309e40af86890e6a193273fc53b053e17e273ec28d014e056a73dc5d10a1e168c2ed4e79863201da73bc71d0e561a2a343c7390d0d39d6732843a9ce71ce437246198c321cea722ce45080139c628b81e09cbf11ac2cf85051cbd39be276827a891b11cc2464e6d84fa09fc2c084ed0bc139ae2df85929cbb175472e4e698b9614ac19085e50ade0f9a729c5d11ca5399e08c82789ccb1cdc3724e638e76398639a86889cbf05f42414e539ca617442bf8e5d86560ffa72dc0a103c139662e88e529caf090472ac5d704f5394608c81b11ca20fa2729c5150bc139462bb82789c9f106c2f04e4d89c61cec383c7350e0d392e2e6811904e91cde39c87369c930ffc2c882809c8f0ffc722c389071600ca721c4750a72066c2564e4185860bc271fc5b90bfd21760d881af10b9) (q (ReplayFast.packedGroup 6 0x2dfe5e78b7f09322f9a803d00712ea168451650078b32166c4a35005836207ca801c6e10e7940060b6817e9fff07640c34ffb960209445b7451b8822146a7efc1b71ff63f7a7fec5d7048239aa7fdc5811da13fd606580ae8a37146c7fa8a5d083210aa7fcc52d0ce93fde0a88c469feb09ec208851b14b93e961208fa49fe718cc3204fed9de63fb27f8c95714d205f44534fef8b5217a27f6c6d307a53fae1e383c3144939567a58e549fd309047c34fe78336099a7f2c0e902093f8e2b784d907cd3f860d68fb89df71b7c36e8f010e823bea7efc5170bb53f7612082951ca93f660bb84809faf05f42cf84809f9b138413c4fcb9cc21c327d5c2930bd13bee14885eb1c9717a426d857104f1391e14986518a5a17aa28dc3e50a36391a13dc60305323eac13d85da8a37146c2f88fcb0b72100c30189c11536194448e89c1088a100c4f883211df61b643708a75144e16641e48e4b1522066c25384af0b91392e2cc86e10b561712328c83b107e27c41908efb0dbe3c047ea8575051a06c472586510db61ad433985cd06423f347dc81cf1c3518762dc8e7e8a3716e414e85f90a363adc73f8fcb0806187436d86df0ca23c047eb841b1fb13f6e2d5871c9fb31ad433985cd107e20ec48e8a9113e20a340d8846d0642029c7e68e4b0dea073c0f94fd7883627027eac28d03621c327e9c1b303c13f460d9820a9f9b0a347e64fcf817a02627e6c1b102320c8429780a71f5a39f41ae8fb902be07d406282f703420884084867c9f63046413b461d8c3a04647d8898c9f9709041508fa9088a100c3018a2714ea2a6c1be8599079209f472a8113026213b427e83e90db23b7c36186e507323c3c1af82c906993ea615082410b723ea27e4c37d07d13f1e190852f06b918761f483eb06fa0c844e644e38c3a138a2c3c4dd07cd13c614c85fb0bfa161c2784fc5810a00ca7cfc53b1f3d3f0e11182b89f830f141d04e1b8a5e386a7dfc1c31da93ef625784a69f77046413c84e11df53ee6053852f03e53ede05085190366088c0f04fb5828a05246724fb3831607d27d8ceaf12f93ebe27e81e09f5b0c84053852f06b109ee27284ed04f53eae2bd85811f5313c42fc4fa7838239527d2c29904f93e8e15685fe9f4333f40a58c849f3f0a7c2ff4f6f86f63dba7cec32b1f093e6e0918f909f3306bc11b82769f2f145c2f04f95882639627c9c1b71ca93e46195841107fd3e3e37085c49e2f3c5c1b54f8d8dba1d042f44f8b883617827c4c08b01613e1e14b8f629f0b1464050834e9f07398c2f44f81829210f27bfc73707ce13642f24f7d8dba0fa27bdc17303010a0609182809ef30afc174462b8d9618aa7bbc14519d53dd66ae8d5706aa31427b9c2bb05c21aa434882ce9ee30b3434c806a9edf0f141cf45d98a1e168c2ec4f6d8e2e170435ec6bd0e491c0e2e58291046e19d438d873a8d6f022405543a386420dfc37e87031d9e1adc36583ef06ba05441d1467d8cfa188a7b5c29104ea09ca7b4c08901613d9e311867d043d3d9620b84689ec706f472a4f6188123d7e19583f89ebb022477a4f5b811202b2113c22700ed3d6614f853b0bf93d5e11b82789eab39cc21e4f538b6e39fa7a7c0cf015d3cde35a86da9e630f1c71b4f0f8792101421d4f0b88363c2628a85de9d8f31440a68c389d5f0df4750c32107cd3a1e11580769d0b16641e485c09ccf188c33e82209ca30f1c2e04e45836209e2359c6b30d8e0e7a720c0cd015d386e0d686f49b5336a424c8e1a8e7312cc2e04735878a1702399c0351e611cc62ea8f088e57173c78746898b9e1a22394c28d1ca11c8e0278f4e8e4311b4757471f9e3e3c2a38cc5d51c891c5e2d98ec684f7174c13d45ed8a5a17b238ac0551c811c362e78e66893711b424d470b8a1a3cda384c0511d411bee15a8e848de70a9c743447f88d611fa07cc03701f105fe01c817e859f00ec16742cd80760b32168c03b05a1025601a8094812f00d404b4099806a0262080c049020102a602380a88323012c0c8418f8096063a0c9c04b032503ee01b80fa85c3013417042df809a0b7a2f4c5cb0bd11276236849c8ddf1cd437946298e7218a235ec7390df51a8e38686a28cbb1c3432e46338e1a18ca33dc70d0cf51a8638686bc8c2b1c8c30a469b8e461a8231fc7230c7d1a1634d86848cdb1a6c33646518d361942365c6ef0d95193e377864e8deb1c5c38446e38e2e1c52370c72b0e511a0639586808d871cac36146a58e561bd234cc6990d491afe34c86be8d5b1a6435646978dc61a5a33ec6e30cf9199637186648cbf1b8c32f46138e66184a34fc7330dc11a46399869e8c231cc430846618e6219822bcc7210af118ae38f85788c531c642bc44e38e16138a035c62b00d5188e314806a8c43188c03546178c4201aa00ac6170029185630a80148c27184c00a42758d221a6c3a1867484e70a4408c82730aee172c13a84e10ae2136c33a8f518e761b5e39a86d707dd3b762e58edc84e3173c13842798b9e09e2139c5cf04e509de2e7827687d717341f543ef8b9a0fba1f3c5cd07cd0fa62e683e887db17341f6448188d61202241c46b09050b0e02a82c29e87013c7a14c9388ee324a796c5d31e593bd60278ef49dc314647704f0d80aa3c32789c1b31e253b662e98ed89d9b17447664ee98ba63ba274bc0511d2d) (ReplayFast.packedGroup 6 0x26481d82ce9e9b06fc1018f4ca29b033c7ad514b891206128a4c03b0d36189400482cc80cf033435b400d801a019a8a3c0cf0155451628584fea28716dc7965141823e046c761472383ee0334391420d86160baa102c20d09ea081289fc52303e5423e287908e9f273e4c28b85810bc144f63a185eaa2770ff41ff8383085944e6642839d18f144d612082951f2544c689a810507160fe20add13102b544de0658f5aa26b03b47f283fea2670e0c21183f8a263193c3a0512f856e157a7b6c5b3078a3db2896cc851c4e0d5470c512b8a621292390c2dd09661c82818c10720613a5e74b80ed0b2544a61d88104a24f181479651259de61b4c1ea51239e364422890c507091d27e623e89f8a06703c4819511f80f6447a88dc1ef2235447e05a8096a23b0c3403b511b8932064a88cc07d2215445e18683a72043112c1ed4453a06a18c404b41e588a60f8a0edc1db09da0792325c1010c960b82367c3d320421b3a841c4392106059288ac31505ad444e0c090890309444618d83dea21f0c3c174510d872a412a885c0c1012d442603e8096a20f032c05640eb81d60412882c30d05d10986072810484af098412b8592a20716e42fd5035809a40d2880c019004201da814c017003e01da009cf1b2051002e009800b207a025a87fc04d05763dc2812c3ab1fc91aa618a90248c4f00dc31340d1807a034403b42df85ea0aec16f82cd0d221aa20fbc1f703fa13fa87ec0e3072e412a87dc30f09420b0a87cc3ab0209188e02582fb0932188c0c8c66503213a36071810f072603ec74683d081db0ebc0768104a1ef0bbc1788075005602aa87ac07507b543ce1bb850b06a143c604581f701553de61848f78a1df036c73c50ed83f2067401480aaa1d700ec17f8ef295df2bbc24c8af88dfb0e7458f46ef8dde1bf2874cabb08722af25decbbd08722ee2873c0891d85439659a84391665438627c90e08dab0df436a50e3816e2b6a870d0ad03c5437e2a28b4ca1bb2bac0878b50a1b7145c2be8f8a942b12dc50a50d981820262865c95f12c612dc4b04f33a1962f2417e8bde96b72d6c7998b6ea003094480045558aaa132a86bc111021a2bf2862c0c921894356020803d03c5434e05e90d180fa0252867c0c701722b6a866c251127d2e9e5d3843917512d6e0d381a316b5432e18283011785432605e80c51575431e31286210c6240a631e9028a18b02140554b7396e62e5c0d08b8296e706a40d18b72a14b0c3485250c396aa2f765ee843917c9430618683e2a17f2be41ce8ae6a17b1bd43468276a0d314048344a21943212c451050bba176299c25d8a6ea17712cc25b8a68a1731a1c33f50b788fa2d2285ac04d00922c4a859c0c31ccd42c62c1858d08ea11dc17583baa15f0e5c49f50a197b62d4c8508b5097b72f6c21c843717c52f6e5ed843517b142b62398479030942ae5e5839517d542a61bf83e8a14f11cc23b82d6a14b11d423b83a705d9428e5f58be108722d62850c4331699425601f9094a13f0c5c1f0509d86220b5a403c03d09ee010c1a8480188e611d43fe88010962201a84dc67d04393a6674c8206a1332f4c5f2839d1635425e112855ca12b039c0438ec2a1270c841f5509181b60dda847c5a30bc14236090811d0065422e28f85a90ce94206024908118713a7674e83d0a113144c2465087857e0b5a842c6a30da5420e329863d01f14206025826318ad40460b781809f4f0dfc8084247848e3e9a831c59720c5417606c80db05713cae06586b69d971644765471989fa07040e187189e1f417439245658e4a17122b1c56509ca158a750c50b1e551c5e2368716988b055c62246d58daa3a82739ce731e1d41fe21185fea0e741cc2a34f6d8a4211b425b8f6c9d9710041988eca9e431894790507d8976170283dc73d0dc217027b0c41d1ec141e605f821d012a3c6c33b50778cea136c13850758b8641ce3708712a0e3400c33a506f85ba1c82836c1af04e141ae25782110a9141a628f85a90976414c33a506785920d4282fd05f0e7d41963778710a02b405439e50618976120483085c2a0c712ec23f50618dde1c9a7eccf271fb1417e3718548a0bb1cdc2f2505b85b20b1a82cceb90bc9415e091905587063e42829ceb90a8d41464558893080a2282827c1ef031d03ae07680eb0b25413629c820686a7198430b434b89ca13cc1a6434786a613ac1a54335868e0cd427f504b85ea0aec07d86450599412600180968cc319840c7904783ce02aa822c4ed09fa0d3a356c31b099e12542688507099d192e356864aa08701340248cf2a08314dc2ff503f887238da81ec2cd20771a6431b503981aa0dda7cec4111f39225e27284f3069d221e44b83c9078e221a44bc8910786225a322c6990c8940de2a28e3ca06b0bec31243418b7a14e40cd84a686670ccc1a084fea06703bc2c9503181c203ea32fc487030918d624484d280cf019c031806902fe197c3218635205303e40058094801b019c031800d002240a2817c26504b6164a816c65f0c6940ae3188094a0530254813cff301f5409624482d6a047038c07d50218c7a03ea80fc085019202b280ec56d0aea406e33a8e6304e140660c281e2a02f06840c850158dc2170a365c6cb0e5d404e2ce859f0b2e250a808c5ad078e0e7a807c5c5201b18a4392500b8342064a804c30317bd))) (q (ReplayFast.packedGroup 6 0x8dc1bd83c50b5a2eec63486291c823d3c3928db51be6151439a4e77836614ec111820b040e407c0ca81e103b6144c0c2439f8b7202442cc9201224e0f7445589a912b628d48c089e30b9e08dc1bd83c50b5a0e7c488828d177639dc72a439f8b5a0f141bd834123f212bc908839ea40338542799200a43b10448b7521b9e9e486614680a718d1024614e8090a42b3b7c7e440918122485452489a912b6278c11b91d30dbe3c047ea9217922246260d98223231148567a08599149226a44ad89e314e20df411b9213a3a63f6c36c52118d961cd2907c5010de9024614e8091241e0f747a08599149226a44ad8911146a0df411b828d1faa0f142d68bbb1ced483e14e8091084e46928c0ca7513c628d47b68a7097431a1c7d844e3827a050c0438124891f06048c0848e812302448e28f41149222ac4d4895b14ea278c48881af0506140c146852f042a2e8427140918b72174c29d861d241e0ad41598207040a13b427c81bf203e48441338581048a024407e813aa4233a7c08181250275483e8e2819b149222ac4d4895b14ea278c53881af050608dc281852102320c8423690bca3fb06bc14682151f7147162dc829d224d41fe21191a48487090c8e25077a26613cc8fe480788ee11e477b8807211940761c18423080139b629d8e158b6e41fa65ac1191df60fa2650ccb51c6a0e5470a45878e3a3b3c2c34c9b8b96407257acd6119fe0514694424ba11e39b4123811b030e03f464d8af51942092c38e501da03a15e438e8f010e7a41da80ec4df203948366f08dd7072a328a8b2c53522c9482e18983e2a41315fc1df5207814204fa902c1231ca5480e1959201882244ca8ffcd61190e052c67f5159949214548ac8a48a3fb108c77451fb898e157a8e5c32b08223e4477b83890716472c27f4f039e063f228fcc2d905ba390c53851f798d6339c0a58d48a3330d8c29091989eab10147aa8fc8a0cf024c8334e7386c639cc8f951f5a3560d42533c4af096e0d0453351f3880a3aba8f8c537094940368068734a3df3b3c7e446eb8dc61baa24ac043008212528f6c1b31fa2461480f816f03bd47ae1b9850b081310248f4c32b069d0e1e081838701e5479626383409fb711b47ed51b5a3ca0e627a5c5bf1e950dbe1a7836f06a141ae1bd91b4832f065c83551e78a220d328f2c4af059212322e0c52f0de90e362e0838d20c5478e0298055095947860a383e709c207ca8efc16f033947761af8f84a3b7038c07c51d9896e16ac2e151d78a2212428eac2a10d79474e08c8ecaa3a33f9c17551cf8a4215228dac46d23694736164831f01260d428e5c1bf037600ca8e4c3830b25471e01882d31cb1471612280328e6b166439a51c38b7a12aa8e0c31f20cd46fe16b8346a37b0d048be8e428e6b16b439a45718a0605f425d9061090215c437b51bb8a0212ec2a351b9a0c641968328546a36f137438e51b58b661c727dec6730dc607c42a4818b1f7946ce29b85b5094d46c607380fca35f173c36c86df0e3a3c0426f8278a35b3c047ea43a385ba0e8c38b51ab89d613f40f15033a03e04fa048c091206613fc0df8124a353010401e81daa34f04940738142a34b14ec1518e3e9f8316b47e0436f86de0b5a017c02f02493a3e2858e8ea3470f1452051a1882e02840a14ecb86fa0c841f747198e323b2c768519f9536467654284b31521466e25d8a94a3331b8c2a550618a0241828cbc4e5232b13cc1a451938592418a8c8c5230a91463e02a82e70065463675683eca31741947eb5189833641327f3c5bd1fcd461e25b8a80a30b081c77a820ea30700ac056448f89a2123a8c0ce59062a060424746bd9cae13d471f449d8b56147425b849d0d7a170a8bfc5cd06fa1c6a7b6c5991ed939660c084948c3f187c3874415882a39627ecc4bb0b2e14048b4908b04221cfc7ec81dca2fb0c3c269517b845a14342b051798336458c133802f020945de1a084af0b8541ae29c820720d6129a8bacf690162022c7684f0d8682390c1878f0d1d2a0ffa8b9c40d07fb45c484683fb07fa0e2c1988032a2e30e2419783f8a2df0cac050851906a1138e19084e31f7145b625d916ba02a422a85ec5cf217945a628f8501211612ec82f4efd8a720d040cd84af1df9459e0db8e56a2cb06cc28684fe8e5704642f585e909b613642b7872aa2c7390c887834082b714b4053815b0ce93d861c18f60a033146480c45dd8bbe177483ac4e50af617e2836d0750a91395611b828320d9285625d8a1489f7175c72a409189f60242367c10f0d9d43fe17a90fe8c47068c3114f4b8bae3d2a162c05505891ca62e78728a10b0be4842511b8346446a80ec4d720393aee3058ebaa2a316dc8a84f1980a23c62800c19f200143b606690ec900f139c40351578a22455a831c50120c5438627390e08e2f149c38b449b8b5e126a878c0cd21e142060239080a10f0c2484350418626429a7e9c5b520813a6e1848e9a830701040c14091a06602440924f078542395a398c0a108e60cac398835109fe047409082d31e0d08961128fd2a2c3104c847515f865610441fe515d8b7217e28adc60922b3106c2ef51578b463e2a8aac5bd0959454e18d83e2a2a314dc82083b109593926721819b1c91421608582bb073a0b4484283d2a29f0c5c1ef503b86160bba167c04902161892034c06900c2) (q (ReplayFast.packedGroup 6 0x9c60d88270a2b714841b191ba8bbf10642ef4fcd9cc23b3c7e65159878e27ea84bc50d0a6a425a899c3630a9542e628f8546a0fb073483c50698a6247ea82dd08b0e7a1b8483484331f8d3f367e683eea037137449f500d969e28027f0c419146d3f1e2cb907c9d43142c1b9831b06264654750472b835e217a139c2731cc61caa7e0cf010e861a3c36e837f0cea13641f74fb386c610ea7cac5090c123ca27c5c52b0ce93bee2968efa9dff05a415c4efb8a5623b2775c53109513b261b984669d673d24764905b00653a9610a8fe099370274196834e97d31444764803305a60d225d7c38323f129ce0538fc694db3da464583f31919299e19584112275292e01080fc934b142c11689a4847714c411d4a458826180c521c5170bbd278e25d91b88e633a9439849a58aba08b420880a11cb645bc38581b522952686208920692af463c256495588260a02489c4e51225252e29d8efe9227225c1a8831106ed243628a8f8a92170f8c1dd45dd8c061772456c1b313c5137626e908a914f0cac2078f950afe0fe23fec413146d1fe6201908e832f06ec0cb46fba03e45341a7423b8a0e08ea342c11320a91a0e2d48eec8b0f17342f2873d0b0e1cea314c47509962fda2bcc17d1fae1a0c12a44df846e06bc0be8277217209521c6c2911ca909361148eea84970a3c29681b12035024604886290b52092c28f85e503e712ec2d4859920290246048841b012218a42d4838d0496147c84789a10ffa1fe47ee8295226a09047c381ab1cde2294485850305260854845873f0e7a19cc37186e103e615242a583cd0df602ec26184c51e41092e048841b012218a42d4838d09be15e423d846b06fa172c2cc8a37134a255c7ee8295226a09047c381c11fe224340c3852d052619d46b9873d115a093412545798836423c51b8a6889bf0e3404884df073e104c51b89a489bf0244522860922b10e363148579071a0a442d4859922d90e36048841b0b320244314838d0d0a15e4453837d211e08dc28f853d0b52137c147890b14ce3edc4528283237a132c5d788ad8b961c7475944df846e16a42e5908b0e7a1cec38e8e6109be1c32453d15712a915e6048841b071a1a141be80910c5216a42cc908f146e29a42358957046e45fc39d8579114e3edc486828f115915e61418578915b172c23582370e3a1a2c72a8675114e14b4456438d812218a4489894b046e104c847851f0b52394c08985e50e760e34730829104f239540d888a51f6e242a4a5c5990826423c4aa85a9052245b2489c091082628dc31485a912ae08dc2098a371ca6044c14885e90e76398472a8279114e06c4456cfb71219204638e86d907cd1a163148685148a252c11b88ad148620441c6c4bb08d616a42e585990e7e1cf479386e1071a1c72456d15701212046148908a8d0b2d3c0484579846e16a42e5846b02fa15e434282528c53204431482951356024414d8913115a292c20985150552177a51bc5090c12177a456c1b10b9e2d3c53b852308362574847823714da3f5423584bb0a021a3479386e30dea3f5c2a3831f23ba22b2314c811012218a44d58241226a3e1c7ee88ad122613b47c585a312ba29b42828f0b0c1229dc4f2c2150d13148c25d918b0a9118a640880910b32173c5a78a7714e6104c8478a6d08d612ec3148a3706f616b44ae8237201918a64088091169e29dc53985bf13ca14844ae82370c52244c053828d0362104c28a8e530bc2044c2c082790d121a3407f86731f66099a314c81101222d3c539895d14ee104c8478a6d0a0212ec11b8413211e29b43148fb71ca622b408982831fae2eee13b86878d0e1bc2539c81114960df42cc89e523a61b7c7808a7312263f5411b895c94e71b7c78086d90b9e257411b8fdb14e6462445681af05063ec25a7c50922b52046048880d853a180c20d85dc8c2704642e78fd5235e1a2c8db83ee8b833854279913289bb1cec7308e548477131c2ae423986421702052c5b9084e17ea048c599012229f42d4895b014a0a2c14a829b1352244411b852d0362484477d873d0e761b1c7308279022641541ee8a3506f60f147e08703028a2fa41578b4e82b308a410240a5814a024453e8291052626a47f48910814b024453e85a912b6484439e86e1079a1d04327873b1d9e2eec4d482410b9620444068599073e29247f4827d06fa244408983ef09ba0c94193871d047208ec30a86130caa1924052839b078a0f742148dfe814b04040ac80a502bd2eee90f895b046e024453e85a90b9616641ee8a3506f60f1464d8bbb05061c74455873d0cea179c296921714e1487e4ad8237012229f42d485991df60e0c908873b1cc239544558fb7122206c435e82789df7172c524837d02323bec2f483ef236e1cf20acc10102ca0562908c5e914f9480627a81e0a3f310447af448d8a0e12328c0c50d03bd416e8c78fd185a60b1a1e6c599079a17127d2c19523093c1e29585e493c7088c0f0901f1fa11af60898f908c5306c40d789131f6e22b21aec4b31fad0246048839f1492024415086bd084e3e9415085b9224e29d47f489110a46090478f8f070386203c08d82470066044c27e84fb1e92278c2d283211d96029c36d86b505a6416c1ae439f82463b5a048c29d012216e42cc920107ba449c1cf8e77122226a44ad8a75146a278c14680a70b9e) (ReplayFast.packedGroup 6 0x13e47ee89c308e62a1c23a8a931ab2230c13689710b2e12cc14182370ded356686d8a9e9aa703a48734a9da36a2a6e18b837694f329e43904a8f86324972541ca29145a12ec50e4a7b884217ea53cc0911425296e04887209477359471a84391c592896018819905d51f1604887c493df10dc21a8e28937f16a42028599249215967bf8564934f49242e2496d848639aa4acce2b19120d5470e491b9c5e388c1aa8c8c917f0e0c7af43db80de0f6a41cc5b707061b2239cc5ab0e7120de2959228901301bc1f1471980de0f7a38bc5370b6a478a37fc14b1aa60d546ac46c980a201541df452985223eac7318e4482b70a4c0ad427180aa4472136c26d137e09c452d8839106e14a428d82808a5309b44df827114b620e441b81230e3109b654d8529153a0a4413645298a52180c54d4671a03a13cc70a4529923614a49288a8e8a530a340d881e712b210c424b89ef014e14a40c5867114761bfc36487010e2e0f747f58c8721ee36a237fc9ef147616cc16e8959144a3fac753467184e2202452d452984e2296c4f780a70a52079c0fa86710dfe127c51d8809a0ee48942018a6c84e32a6c20d89a7153a2a6c8478a8304e222fc89a880904da26fa138c95904e226fc4b6817d050611ec0e38a25080a291e0c48d788ca31cf434082370506167c0be825284e325644d38a9d04e2289420286510e763b3c522d2591f91269e4068a9a9237187448d495995363aec390490f81561adc7df48a9828e31b2404c271052226fa138cfe90526246a136cf0b0c062a744b682370ca21cec7308e55117e3edc48d81b104e209b472246519dba27ba136c80904da1cec7db8651123509b613681131012398454d8e530e1a296a404c28f1f6e246a26dc37f1f823f3413c873b09b619d23a1c30b05d9127e2d9849e8e4329e44ac920f1012269c3908809134e08dc4878a4708264884454908f243a3e740508e530622044c16b8031203206ac13c8f010e8647245228a7aa443483c40489a724423952390c6030e41483e7858a78941f06648aa49e188d6483a487c9e11012269c48786dd23a6283a930c09d06a1497e2b983eea4bb11d423984cea4433c043a191c90c0629ea8e4c809134e0a4492e490f921e29e28e3ceb70339243e4ac880d14f61a3c40489a7121e0e34454490f901a29ec3a08809134e3edc487828f24b9202676b88090246291a535cc5d1a76052c66d480b99c2052c6314809901229ec13d8a7885a70b4c1a8480994f2046c08f82950bc60f944058809048e00cc4ac8247226a10ac53585a3238d29ae8e49135115229ac0c39220a4bb3b744f0449f8a4e127a8e4ca7904f629ec7f48293121d3e36043803287d73e341f5517d8baa472213ac5770ade0a3c13a8e448e430a4453d4679830612b48be84a68cb7312c0ab8cca8c7f3adc7968a908c2b149c390405b8c7e185402d80f882ff069410e86790cb61894003817e8c9b173c326523f86be46ac1a651f58a3247d273ec37f02320fba326c119064248fc34686db0a5f14bc7ea4361851a0464190864d06c21a3436d925c8a5f15dc1f7436182c6029c2978321051a06c42e7846b0ce61ad491f8e1b1f7207d47d6850103420d84859464d82320c8473e864d1d9e398492ec3ef0aee391292dc0d51d1539462d68e509c3711ac70d42258a1a089292cc1131dad495e0b881c4a4ab36ec23e8d709edf16b47b752538c0e494614e8eb6893712cc24d524f851e45a2926c1d7017e074a7bfcedf1efd492e8f986198c323c1a924c3c90121386e2828e1aa48f1794295852d11a9491628f852d11ed490e2d4868320063f1a920c52d051e17aa91fc1b1047146be8d783eea47b18342b14dcb9b9635ca91dc2911db948d678087431db9489e11181daa27f0f0c51f51278a3e17aa80ac1ad042a44fa747c4b10e2d0e8e2d983a2951314d47474a218c0e39fa50fc29f224d26f614e85f893770eac1ee49b9862e42424dbc0cb015526b62d490150d05268e50b8a250966287a4c5ca15144125ee25b84b115111fe60d592348bb326ec91d87f91346489c4de89bb131626dc20c860b0bb226e44d681f383e61a0a3fcd227137a262c4dc83c9247a26dc34187410c3625ec91389bd137216a491e89b713160f24341873d0dc23f1c4d687f9137548f64dd923b8c1248ea913c9bb244e3c2a91dcf0b137548e60a78c8aa46f16fc1dd50538a3e414c7765235845a396a919c0e924630224092522f8c0a10aa916c35519f548ae80f8c62a2070a748814fb3991a052c683497b9f6625ea914c5a90bc9489e30189baa44b0cac80e52238626010c02780cd00ed48860be8d7ea43f370c64f83951b75485e79190d2a3bb142c8ee4273852209ca1aec50506b918a62398628a0ff41fc8b151c78a22471a747c5d51d1d41a62839068a42316c47c55189853646227ebc5051fad05ce0b9818486a7012c1a94f8f8b363e3a37bc5051fae05f437b52078a1615728fdc10d0c4d0fe627983f8a3e316d48f851dd86e615828ddc28311913b663028ed8a00b051c8024961896e12cc4b051b98836183a8dbc50f092926961168e5b09ea2692398d1a90baa10443984ca9872232a28dac07507c5177e30585dea0e7147425b9072a32b14841b18546a31f02840ed518b8a1e168c1e485990d861b848b75073a0e63a128b7d1b51d09)))) (q (q (ReplayFast.packedGroup 6 0xb6c1e8843100262bdc23a84771786118c18180c503262cbc331812d15ae2adc88f86370d7e0da41aa8bb717820bb4588419387aa2d240c9811307aa0b6c09f43d582d20f4216dc3d105b62f1a1e8c01315ee11d45e38f33073638d45e28ed307622f0402682f9208e04bc09a8139165e2e8c5a48ab7022200d405e83d521a618c4368862507a210e45e18bcb215a098c7418b5aa08f004c57b8ed301ca3ccc71a90bb208d3b4e7998e350b0613dc2c684e716220eec7698e93216142ee2c1858d209f014402a83ba9c6b3ccc5e383ab16223b4c0098af71c6a3c6627b84e71e31411e01f8fc11d8529c65388a23080a29627e2c4e70afa17827c6cb8d0e413cce0098af704c22c447698f331dee049c71a4f33884e2f1a78cc13306a13b4e0098af7026a38d65db8b489b53013c7e24bc9862e0f8a5dbc01315ee05140a58b2f0cc62b5a5c6c47308ea42ea5bcc0e51d852d8e07290f88e87154c2654663809e489232cc47508ee1d0a1eac1c703a2439c5b143d187a249241ea42db888a2f2a162c47908ee00f47c6422f83f23b4a0c7c1cb010f01f405f809480cb04ac1a84013831e0b140098b4917960aa45db814f010d004e0098b8d058a063c0328f1b02522e8c55b81cd017e025403d8087a29a2b5a009c2c500ca18f4239847900262adc01e80871ffe2d8c5d1825102522d2408680f901be038476180511621004e11782db00ca42b45b182b11692043400981d1174508be05e822e85b742b416d464983f61ada162c6491692019478d8b2f058a2adc32c82b11719196605f866321a11926597810d0c910b1659782c50cb219265d180e300ca18f407c82510c9119660c7803d021e041c5e28b11062e3c6216dcb6304a22e8a162cb49165e064e80f814715ad063e01b82c516f2012c16d8659171a06845e48b49021a063c0f381eb15ae431471a8bc9058a2de432c8b8d0342012c0c98037156e198c6d44e358cb22e341628b79006e012c16d81a117922d24086818f03d62b5c0f38f68831f2f0c0c781931ecd2f2632c8b8d00ca0b6c78d84f709ce2f2471a8ab697930264331c47308f2071c0e5818716c519660328659058a2de416d8f1b17922b5c7998ab700f602540e390e70cc62d8a799c47908e63ffc5b180650c7a2e8c12884f709ce0d240988137165e2d2407192649793019431e804f215a2d8c7998b49021a2f2401e80851d86037c5d1900b84a203e25e4c2c516f2019432c90ad17922d8a799c0650cb20b145bc8b6324ce2f2655b86639746074480042db978603040628ab724ce2d220c9c2f303250b1612e8bb704c62c4476984ef09f249ac162406589de13e4032826304ba49ac7698b11176e0b16105814d02a62d2489b8b2e845f0ac45a4410181c2041c080419388e611d42678f32831f11cc23a853d0a8a132c5e4406596f20b145e3825f176e198c2398475031e0194086810f16922f1488b90f91782009c0c98bc90636133a0c9d11b09322b5c0c980cb208d063e12f8bb70cc600dc11782db031e05b4324d0ad16c50bb61d882f0831f413c0c78ad703ce02ba16dc1a103462e349348bc8845f0144239847500ea0b6c0cf81a103462d8c5c68bc9045e133216dc0b300ea012c23984750c420bb42678bc8858b2de402586630c9200dc2c1858f0b1211d42be8b1104ce041c070810107360a945c681a124da01d405991c9058a188456b8bc103d60b6c805526da4da0a9c56b814b169147262c1858f0b1211d42be80750166033c16291c90c4149b61538b49028a3d6c597526b84ba3b4c13181f9176e2c440ab8ad6a4d311cc23a8555179547265e182f717810bb617991c905f60bb45e0526789ee139c71a5265821a03e2931c0b701862b42794ced309ce3ca4547824ca4c312cc258826ca4a349440a28147158d49660be8878977b2ef45a35251960e05445655225807e11e423b808901ce00ca8ddc9c9237625da577caef160148869108bcca42f485c5a55009a0120c1c1828bd8a01340245f3522197be12645be5217967e12645ab4b85970a2fda8e4c301060e2f128c3cbc108fa2d928a0c1cd03a22d72892cab7157a0e545524b85970a12645eb511d97ee2f2c23e8b70a0ef40745ab4f5f9ebe2e4a6acc4f90b1e41da54bca971ab215f476646879fae1a1c72a50f7863649721dec4f709ce0ef2873c47308f2061a754cb4103922d0a6acc977215a2a5c27c84731d523f746ac4ea989f2139c7544e1da14e105c70e50aba1562c0a86fcaab1682072c59e50db83c2061a582cb051592052c5914d599ab22722117c47308f20104117818685db11d423b83ad05d942de1f9842aa0ef4504768501da16e2cf280ccba71685356680e88c905062d7a54bcd5908e6139c23a857d215a132c54b8b6f203225dc86d886b1762176c0e482b3172d406623a84730996356454b90ad16de13e4273857d1fba2ec47fd9019203a176c2f082a9056604bc5df8b97167207241358878a03b2a340be88c8a0332ec427c84e721b607740f1885913920a9484a8bbf04d62ce27e6ce5b030d3f0627b84e724c13efe08891249ebf2bc41ca8b8c9cd7139c2be81370bc138d609b834897372dc45cd81cb15852a5e23a8e35097612c454b4e3588e611d48c38a8a9c532d5c86f8b409c3b13dc2738311069d36a65a48ab7165e02f408692169ab3) (q (ReplayFast.packedGroup 6 0x1882000c01306120cdc04188010612004c19b90090dfa0b1400088050106044443689db0d76239c310806b1e361afc88489dd15f204bc59849dd866e2774229812f06da151459d82b31651277657d8ae906da0d542a28ac51eba2bc2473c8050106044435d806b0d7e239a4edc345002521b61848013066e402416288050106044401b86250cab195443648e780260cdc55d836d0a8a2b0c1598ab090db05940414001900a020c0888013066e010c853806f068a432435d862100d63c6c35f8369179a2aec8848b33012e447c0008adb073a354c58a46bb807200d435d480590fa098c85a4801868a432237ec01308ea3a6c041801306120cdc5ef80c5022240245ea804d0da62b0401a86211e36429c03a8097223e01e40568ae28da7004c1a2830888a72bec0978b32858b0b1400941938106004c1848337017a11d4872819300fa00d422946d1835206948568b6e8d7742b4556469f88e611d425d84b7103115e60288b78880f167c2bc4309802611cc23b91150026101c1844663818602f455846618222042458b4627828a2aa22abc39d1d390c26041801317b64024369886d0cc2155c1848add159a1b4435d43098106004c02184e708f211dc184811121ae042458b80e500a2326c01943098aae020c0b0830908d21b4c43686612012198c31381a703520acc5ae46278da6189c023808317b63c82313c0390c4e1a7c0968b248aaf020c4368ae30296053c58f825f177d0c26041886d0cc21b4c8048bdb0dfa0c245718be716de2e5c023811100720694790430989de139c37e855f00261b4c4368557010619848048bdb08e611d45c68801214e0c2447389db14de29a440284b513ba277c7f88b6493bf0d5416e8fbf15b927765e68bd905ba3efa4edc66113b62f645b386bb822200e435d49db8a8a2b441aa8b8e91cf11cc23a89db13ba12c44ef46fd81062f6c27784e705661bf243ec04d00962dea1dec3bd17a121b627b84e7203e0d3a37ed20f0ab62e345fb46d389ee11cc23c8f85030d1b4602682c515b11aee0d38f208d3f00e401a8aac8cc7051c0414661818a438a313c03700722bb21ebca0b096628221a9c721012224f20c7cbe70dfa2f52051c57d1219020e04182b5014505b62a983768107028c041801308e611dc5659115080e2d5c8568b3d034e00e45a6830502da41045a882b3168238a4063818f059e3a7c583418f818e198c591904116a218c435d818f06a62d4a0c7c345031e2aaa1a9c43306d905b65ab8b4d060a2bac1eb8aab0182189c0b6810f24462d420b6d0ad167a08bc59f816d00962d5c0d380390c423c6c1a9910916450d4e1178b3f019a02241a94627969a0f5c55580c115d62d5c18290ad167a069c01c804f008613bc27c84e71c52157c86f81df0eae189c6a98b07020e1cca313c75715562bac59190d10c62189c31243d795d60f5c313c10f0c4d0f5e5a683d7018e0acc5a040df967a08bc59f816d01be02140648aeb0cc22d0c31d900a87af2d5c8568b3d034e00e45a683050d3e3bcc36986250d760d148208b5315d60c14239847516a210cc1c9836d142a0f5a34fc473009a421c5a54627a0822d422abc4f71f09028e0418b5915ca2fd40b480cb015e3d6c2c180a31cfe10aa051c4111ded020e00980830146004c853831108ea3a6c15a8bd706aa2f821e8c50113c50bb60d081cd03d641e2051c4751d362d2c1aa85568107004c23a80a301063a6c5a540838026101c00983d507a2189c27b858d08e611d41628bd515f2020c09b81291cd60ffc4f489ed006e0c1405d8047096212d478b8107021e2c4c5e78bd308960bb2041c2c517aa189c18280bb0105189e23a81939d362f32051c0130326028c2ab43d1826604d41e840a387aa101c16c84ef014613e423a862717721a7c9108b7d041e07bc473469f84c6055c58a4627855e2f8216dc47308ea0b6a2abcb4d080f0c4485342db8aae13320c9c01305ee064c16d8b5307aa0d7c5ac80bb068a2aac03d80970c6e1afc1b582b31c510f56239847722290b6e0c982db00250ef65f1839d16310b6e1af82f701760b6c041c58f07a204ac27c8ed1082204d4820847308f211dc1de911521c2061c0418ae9154a2bcc57681d110fa04644364083806e011c2398479030e0f545958ab317522ec45af8083012e043c0d38f2287ab24dc1288b2502aa0a9c5b042db89ee04dc735813317562bfc7c2847308f2061c2038b6a832713dc16c835f05ee02ec023801309ce100c16d819307a204a40998ae919363e141ea90a6880f094449b43d5808611cc23c847700de0c541898033030e2ce459a80df164a043c1c981a70c4d064e591819308060d7c1e8c4f709ce0d3a0c9c4030086139c23c84770afa064c58385e10f7642340ab8b55168e2d642c1858d0be610ac217844907750b6e201858d09ee044c1ff84e70afa0b6c2f089d885b70b6c2198431080613dc1af84e7080a0d3c4e8858d09ee044c1ff80a31cd649445a88b5505db0eac21342db8806044c17b80bb09f2163c273857d06d21ae434f8ed10bc2101c08c8980858b11d474d419380a203a41624013978e064c597801315ae0b6c1e8844b204a2d240a58b1080270f54588804f00262bdc91282ec87ab004c57b82db16c62f1a176cb2f07aa05145a442db85b60f445e3844d17950b6e5e283d51692) (ReplayFast.packedGroup 6 0x2ffa003c047186e012c66a9043163a2c6c003807500ae07fc10184ff21f60d041614057808e30dc0038075009633548218b1d00ae011c7c48c3680af28940ce84a3001302340584007808e30dc0258cd520862c740f5821c800b015c0048007000a000c02c825100b640aa06fc0df0a8a335a10ec0ab0052022c04684a3033907ae0238c370096335458e8b1b1e9a02b206fc2b31a0d01960f5821c80c715141828f6680bf0a7453d401187aa00042c6858f08e611e4008805f160e04dc099812916322b9c0798b0f072e064456380b900c62c3458f8fff161211f4866406380be02ec05c8b1505b62c32030cb9501722b7a02fc01100020b2427b84e700be04e41a483d50022017c0998061025a192423c84731ffe0004164813305b641dc273857d0272178423a822f08a6485c53f40618022017c09683d5026613e42c684f702720ffc273857d0bc22d4c000847308f22d040638b4d00c20e445a88fcd09ce15f42f08b5309f2077459e8ea920a2116c5ac406189f2139c85681dd167a3aa4449405f80220f54000805f025204c45758b53072e01845a080b9203e2b2a030c3d516862bac0088001059211cc23c8fff00c22cf406f8aca80bf00441ea858d0b1e03cc0c886490b1a163c0798063002200f402f80b309ee11cc23c81371cd60ffc03280bb0172113c22e8317044a3ffc16d8e910b12054459b458980020b2423a8a711f823b0c02a8aef00aa0004070839720961dfc5d2825116c908960a88b2880cb04dc000819100be2b1456f80e1072e412c1124063802200f4000858d0b1e11cc23c847700c63ffc030858901e6019456e8ac515a62b341ca82510efe027401940658022018c03085890c9604dc23c84731ffe000405d844f05b601945f38afd16d22ea45f1847d04a242ba227c1511665019623c801108e63ffc000844f0cb20b6c0328aff15da42fc580839113f1019600082c908e60e540328bd5174a2d948c390cc80cb0384032464b87aa19269288b228b1311e42398fff00020b241ea812916a22bac59e8acb16860e5406fc251017624fc5a682db20ed018623c801108e63ffc1ea805f00c216342c7819101e604a406f406387aa018c5a08b5115d6031c0708b4d08a601945a54063802216342c781291cd603cc0c880630c922b741ce85888c930e6c05d80b917222e4c32c839d171d018e3248589017602e45c8844f00c516265688ad90b12433a324c58d0b060b641dd806301722b14070806515b9064601e847908ee36a2032c05f221a0002031c00105923d7c4fd401187aa017c00082c900ca02fc36986fd089e19640088b8f16822c34324813515e23d7c070904a8023019405a83d5002208bc1588aca80231bf416d86d3089e19641ea805f00c60184000874305622d4459f921716960aec1ce82e10c961aac00881908e870f541588b06889f160c2c6844f07751bf603280bf01820f545a68b91056e2f82369c06501821b4c5f080c107aa2d3405f82b717211b4e5e483d50d76000416484f709ce0d4422b845516b11aee00082c90cab13dc273834c8b131964227c30b216101962278ab9154e0f545558001059213dc273858900ca2aa22c4c0b302a6054455a8aa308a62aec05780c703f62ac2227c44f1576031c55883d505622aaa227cabf07aa2aac35d8aa3009e195402f80b30b0613bc2c484e7089e453405680af002e1b4c18b8377143e472c21546d3954e2a9407080010592449482546bb87aa2aac05c82b1156119561ea8aab026a192600082c90c4f13dc273835087ab02f405b864921922a8c1ea8aa7229a189a1eac0bd0c920f5486482db158202dc551822f155e114c55c84990d76013c6a986548d77000423984750082205c23e8aac8cc7198c5544655817a19245548649017a0f5405b8aa321921954331c149156919560fd8f4e8c9302dc80f83d505662b9231bc05100ed114e23a847704190b6e18c82da87ab198c80f9262834f06a40d38636861311cc23a8742844b2b648528ae083273fcc884401385ee3bca000c0132082004c1ea801306120d14000408388e611e45b98fff16b5000600081930346020c22980830002064c0d381a90c6e004c184833702c2098c11282b3214518de27c847309ce11e486d8b5c844b11d423c819d04ba020c009822516c20534584422588e611e40c382251c3a3e32229c45316e62c2c0a28b270296053456782c516ed114e13190ad16b5064e00090ad03250b1606686488327020c5ad825d04c62efc0a68b1e8003004c18483372012020c0008bd917ce03140c982c5068a2af40978b35221218dc35f836d0a8a2fac1598b92858b00041628bcf0326020c0098309066e2f640628be721ae2bf401b90350ca9064e0098473210e1b4c35d8001157a020c0098309066e2f640629009100a064c59a814522122c5c31886251d3e435a0c9c01306120cdc80480010da62af435d880501062f64062847308f204bc86b86211e3602640e3818716d207445d3400180260c2419b808302c2000485184390326030c1598b908327020c000801306120cdc80482c5100a1bf40888453006e188478d801306120cdc162808308722f7421881110086160c2c683451576064c88f83f315b6013c6a983bb084d114e04180010872004c184833720120b144028111068a114c35d8abb2246))) (q (q (ReplayFast.packedGroup 6 0x12c482f85e6871f0fdc0f981f10f0a145c86a81b70f3a1f3c11b8457051e060c40f859f08d61254136850109ea06ac8d482110a5a172c1c78eb50e7e1cf47de871d0b760dec3f1438f87ee07cc0f8851721aa06dc3ce8457051e060c40f849504da140427a81ab2352084429685a71f7a1cfc89341f383e21d6422b849503e607c410a826c83e707c40f98784849f35c42848c0c83e707c43ac8457092a0fdc0f881f300e20064119804102fa35c4154838e83e7060c40f41f187ee07c40f985171e5d07ce0f981f1092a115c00c8071008208cc14a838f03e20fdc22b852d0b5212540c181f300e20064119844f08ba1e042cd874d007e010c2508c9d170e093c6d644a1807e00f40e8825117f5113e0388495003208cc1fb818308ae010440d87830eaa0a540be838e83e70fdc0f8849500e6060c2698457007a01040218211235207cc40d87830eaa0a540be82931b96073460241f3842246a422b821503e60a4c19cc5970b5245b20f8c5a908ae0ce40f88211042a46a40f987490b2e12ec147916a867316a41fb8183092a115c01f803d10361e643c1846b0b2e0a3c11b8ff90e76398472287cd022645fc0a084130fe107c624a807307ee060c26984570a5a128428b90d5035613d4251844f051e422c39f873d0ce61b842ef81f10f961fec0c58339102e16f425344a38b52115c296845d8b2e140422e44a1892a115c00c8071046612840f9924f0e91128624a807307ee060c26984570942113c3c0828f09b9128602084bb22d235bc147817d0ef50fde2508495107a00640388847094608cc1fb870f0e6e1a0a251c8470942125441e84570a5a00f402080430946133484588210e7e144c3718491095e48fc2a644a1892a20f422b8211094114260e88db0899b45a4251c28f226a1e8a250c21509450fde2668495107a115c296854909420fda266c495107a140c251d1a90eb512862a484af0449125625184cd0942125401e8073108e14240e58c110c1a1f4c1f19249181d14262518457099a1e2c42385a904961e8c0208295052635ca266c4a30942125422b81c9039a1e2c01e804105061e8c14a82931809128e2508495007a182425184cd03963042266c4950942182425180411af5128e01e8041181112865a78457092a0a4c0d6852d0bd61cfc3398fb90f71092e11b824a871f0a4c6b6424f8b961e0440f87cb049e16a41ca838f201d125601e80410e161d642d48457092a1d1c7d5873d0e963e3c7f09248892b00f4020870b0eb5115e00c877308ae2d3c3b5445780321d8400c877303061d9c280851f0b3e00f402084570e8a076c108876f0b52117625d906c88af00643b981830ece05f400c877303061d9c2cf876f0b524182112c0410086475a10ec5a90b8907ce3ad81830e99037e28f8548803b0a5c15c4019803a3fa40f9803f007a006400b841b0439007600e803d0082489c3ad401d81be211c00e8fe90f4500763c5801d044a1cec730838c844b20dc3dc41f38a2a00f4021832b081e0d4206fc0df03061e047f4879705063aec0c1881f0f9601cc1f192491bc21824269881b1bbe12dc11240df88ba037c3be8ebb003a010403983e32492490c24a87830c12362a06fc0df02fa1174282801d008201cc14d8fe903e6115c3cc8ebb05060f8c9248d7688af165c00e85a90a1218247ca8229146e093425782b90902115c79392490e5a171224ac17d0efa007401e807307c6492492187830c1208a460e81cb1b8511763c2817d0f0a11741418e4f0f3911763e7803f0082010c0398d7519320e541cb8d771af210641f140df8efa037c3a58fe90f260a0c0c187cb02fa0074020829b052235ca1fbc821097620f218fc56f1dd90b0e25b8816854711ac78e426f878e16b42e2421d824a0502101c151199d07ae6868ff7198d00760f5801d1e1621520f5c01d03d6182c42a41eb803a21343eb924900e60f8c7f487a9040600f40208d77181e07ac3af81cb056636ba101c1eb0f1e0a0c3af401d9fd2007400c8017024a01c401e804300e6469420f83f707e643cc1a3401d8c3a00743018846803b18147f4821d00e200f40218073003a1e648d282a30b72181c1f187c5249209bc10185111c8612547458581069a392474a426f8b9e166401f804300e6134c40d834108d620a42d584b31d0a32bc7078d271c021c9c1c7826f0e35007610e801d0c0e024200ec21d00e200f400e804300e610c416186d908ba134426981831c8641fc74587f306fa10141f3831f23cd117610e82c30dd201cc21883e3079200fc021845d097632bc7078d27072e0a8c7c08e0088bb0d04301807304062082161c21d0dc20ce4161444f8f2e060c3d143398b5612dc74242c3879216642e484af09760d0440b81831061089603984af09760d041018816843b180c3e942038082010c28884d1092107ae11191a88307168c8db40df8366145c86a405b80a601442c8858504cd0166029804f09fa13cc10740578b7e3a8a003c04b008e410c66a8c37000e015c02d8bff03d6142c288818300b2334c682820319ae072c3ab874f01be11f467c833919dd080e066823283d71464003405b80ae011c8628c3680b30c3c25084cc80af337c0258cd5008e30dc0fc8cd700ae001c0258cd5038e072466985110305015e0238c37009633540fc8cd703ce000c02e9079203e) (ReplayFast.packedGroup 6 0x1e8c352817d146e09ec3058a770cf23f5c3788edf0f0228a233cca3704f6182c53b84af24c22a4c75585bd094a19e45149249080a361c6c687a9874e0f72352c50504f612ec7eb86f10d4a3b7c38982951fd239bc3058a790eee1e0447e47a38a0a28dc902827b14be298c25d8fd70d4a1c4c902827b146e297c7f4877712111e7628289e48f33478c4174797898e12323c9d01312c6168450c44d98a420d8c2a344d789b2135c408478fa07a442a3c5cf7d0ef917ae3be85e90bd61b747f140638352018a3c2c28f1ff11e062028fc88efb1d043be8fef1dba17ac3c0811912fd1e0e4d8892d1fae21d23bec77d0e823fbc76e85eb12fe1e062968fe911d51dfe2ec8fe912311df63a0868f1c961d042f5405f8c0e017a3bdc41b06911bae1e4916e8a8f10ec37585468eef08548c846b3814246ac7c2465d867602743b244158b461052241c0390076167c2414579a002094432e864101f10d5e2d982dd0a4e0c841bf86b306ad005e00b85788ee7005c6ac4271802e09c23b7c01712d91dae00b8eb28ecf005c4ab4765802e2fa23b0c01712a9090e00b82428ebf005c7a5475b802e45ca1fec01707f90a0600b82808eb3005c87744fb802e13ea3abc0171e91089e00b82268eab005c74340d7802e035a3a7c0171e291d3600b8ec28e97005c7444033802e00ca03bc01700ed155e085855687471fd43f487bb074620ca3a4cc11039635ea24fc49f1d8a4842178c38907060bc23a3c61d238d1d167638157029e33423a1c431137d004e026801289b716c426d44078a0a101a13ac52d04e90e8e29383a289bf0a0c26f40f9820e03e2002c1d100091cc62db8a7a8c6f0a7c31b4387848a0e1a003c049000d108e21188388e4f05248f04613851a184a385c29f1ced1bfe01491ec8dfb16ac83946f78a221cc2374c4f3122515c62cd85708da716f48bc44df8b3e137a11cc5cd04711aae2d4916a8cfb16f47244649807643fa31bc1b3129503e607080f880270314009458b9ad238240a78c8c8a9b340c645814b1ac913363418dd320c5121e3fa84050fa90b5e02a805100de15ec2bf890a844b13343248225090e15341b186370656009403788410a16162a112c67d0c9208942a68487004a0144037832b22761aac369839705ae0d1c67681290296353a369c54d0c6e1f52357c14f02ae3322355c487065644ec012806f237e01540278051025a04a4648814b184119f62a68025009e01bc33e82d718e119f6243804f0c9231fc216838300a230c402a8c75044a0b2472e8347025a308c32cc39701c2041c8254065834219f4032464b8af615fc1dd4225809e014411246498a9a1eec31bc487004a01bc19585150b170b5c1a4422599ee31f402a86ff00aa013c028858b06aa387c1128cf08b170154027805119ee38b4112c157055e08922a6c54d211e21222a6c54d211e1eea2a6c4cd090e0154028854d0b160e0c40492368b170154027806f085a1fa41f083c7225915368b08486899b296c3e4449582221712249c5a920f63c1a243c04f00a210ac2498495090e1fbc3d784cd0946153476e873b1d9e162c61b81451d961f222c5c05500a2052c2c4ccf306aa33e22a6c04f00a215260a7814d186d133602a8053009e0adc1578def040a0a4c3b24487899a121c3dd44cd8c12121c266908f0f6e16a43da806f0f62134c82d84bb1c711426029804f05360acc10244cd85260a443b18fe90f21121e24384cd056a128a266c04f00a210dc63f814b19f1128e02a804f1ab6313c1aa8d54894310cc6ad4495885620543fb87bf090e10143ec449388560154027891b1e161eea243c055009e256222ec0ed205d021e0e6808688af3d1405780ad06ee022c29a9144889f005c73c43f788fa0e5449f42d185760bd4168432d8b26197c24384d3099e14c450742cd85ba3e9a161c5a90b5e295a112cded18d60d546fa41f1943a167c11b82830dee28bc1418a1d02fa071c5418609030706246bd40ab802e162c7828ee480e70bfc1664043821e0314841404183b607840b88184807f005c31b403d9f5a3cdc765401b80560cb464d909d06a100660388c8e802f07c40c18019007a115c039801b007e005c3b9401b8082010c24990750921005e039801b003200f40f884571d6e0674038801680e700f40f884571d6e0fdc03984d080e3382c0f78daa807f00f40f884571d6e08941fb82c3105a12c440f40178032005c03880ab089e00fc0208c53184a09446304457853a07c2112c3f7030620f202fc5b700bd00f61fb8183107a060c42381f10c0e117422b803d097612bc0c182251041115e038807307ee0ddc0c180410a06203c3ad836308ae1f4c1f192491b0900f6227859b08ba01c403983f703e2181c1bb8183003200f4021834b0ee6203c1b191950e261c3c37086af1ca21f9c14e8e151f5a1fca22ec1830f71115e01f803d0082115c65582b303b5115e2278251007a01040ed82b31bb5113e0c1878a87ef47140f8c18303e221520c1c1831e150e3e2dc89bc8307180c0c142c3871e0b0a0c1c18303e22094785884d0c12210c25d80190eee01cc269878f07ee1d7c15991a887ef00640388041038e08540be82331add0e3e25d84b3105107ce1908ead23e507c61fb8183092a115c29681f103e6145c8d490d504da207c10881b70a021e74147838f105a)) (q (ReplayFast.packedGroup 6 0x1b5255bc7371cd12ad67bf86e4887b10f430d877c95630a4c46f4aaf84ea1c0a554c9c3051a247a553c40514b907de7a181f6954b07f47204aa382923822549ce3b1c5e10dc6b44a839ac634040a58c8894ff32540f481ed18ad29ee53d8a7f02a6055461c4a7f9886055c6614a7b98de33ac0a88d2294ef0aec17a82e094df04643c547d78d4e0b823bbc2030eee1f5a534c21510f128b67d98d68944b14f454e401b813a006a410c0bf10411e2e202878a8407044c101432986523f42291c5231f790196025806482ff00e40bf4063818e018a3b3c5bb0ecd255e4ab8dfa93db27b447d4a21890e204a50fc31710a9283e2bd920893f330040e58d2e93db24442028906832703040c949e59c5e40dc6e349e3a0ca12024efceb51d72037a4eec4e509da081a4edd0590a9526f628085030ea1244e4898d62934f269c6b446b7819e1ada4d3cd2d028a341a473c12d108d112e473844b2205258605d80c718b520964128750903f105c0a1422b8456216a225c961089604b44b0844b025e0f7c8a789a69017202c6a0444b937a407c88888e70a7a276c469844b0c3a08ca225c96107ba111c2259025103d276e05089bc903f239c40f49bd937e26f4223909e937f105c1ee49bd92c2050c810812b134f0c4c1a349938c3a067248cccd9029a36e240fc919103e20bc2a2883c8ff7000479087fb05ea2f324bdc0b7017a2fe241ec83d1ab925861ee844b0886258481988e704c2211a4b6c26103d525861ee8443089604f24afc137232d25769288b0492b314640f049578a8a382a309c37f0c2525560fd8e409297252c691814d1985252e0a48f76928f051c6374847908e251c621814b1985251e0a38145187124666b58d38922734ac0a28d00921705340a78c2c83a706bc0e94909999a055c626465591fa04e432a48fd89ce13dc1a440f38b1e163407948e78c0e0f72469c07507bd232e54d834c83c7139c27c81e28017002c82545c989d63eba2e3c4e524010bbe18682ee8acf171c2b385c8917706bc85e417182e2061a45bc8b723e1216e880885a916f0e9c7e948b586c624d2459c53d12c212ec4af48b192f6466c53f48af915e08543a884bb10cd22be46684bb119d22960a6814b18cd226e25d88ba90c714f423a84cb1c5100be015802e900300040ed8ab117122e5c3e58b5c83d720040f5474d90c60712079c0f30e9922360a98d0a8d5f30c43578ce2860b03141828f208ff700ec062888c83d707ac3fd8c3b02ae32e244ac145029a347a007d149112a00ec3128631012e003c7b848958c624122446c2fd1e4121c668b8d39028a33623a2c74518de35340a58cea90db32fc0a68d1c90cb00a4431c02d024921866968c8d02aa38223c7c2fd0f1d216e814812490031fec400814f029a30a242ac16706ed21360b381691535210e4218c48908f344c628815119a1210e3578d44907b320c0a58cfa9073097c2c54831886e36fa417cc5b1a72052c66c482d8a061d72414c4d10e2e01da04cc1cd0131209625d84b1117520860e580988f93072c3e445578092155a40fcd090296323a40dcf1b000602521f0c30d075a0f8234bc03b1ee119161ce87de8c870bf415d878e850b1914168426ba3b609ac321869705091d7e120875e902f351c634814b19c9204652d8a0c8f170df43c5480f8b760eea400ccbd1a1a052c61e47fb8ff605540a4815318551fee0f58147028a30ba101c7d70406051461b47d79a22080c627474998b60d546de424f849e30243a44587880a1f5a26bc4d70b0d149e293906e81a7034c11947f78c1639ba227c0d9089d1fce0d9851388e6144c27f40ab8b1e02aa3f8c037218d1fbe065918305d105b618c816c8dd70df42cc86ea8407051c10147e790c60854465471b85ba1c6c3628ea68fc71b9421e47d782323c0c7d847d380a601da3e7c0cd057116762ce85a112cd1f3681f8e2e8f9707443e4c47d0ea107c64a3889503e2264a1fbc25107ed1f1601d8039006a301a3bbccc1029631023a8c8b50f8a22dc3a8890d10ca22342bf88b30b523aec452874311361d847c88871022608dc14885290bd2216c3fe873d11621b843bb8e848e870df43a147c58f8a180c45a47c58b720a742fc84f50f8a3f7443847c5853a3adc45791c51162187445984cb096e216c1468e0a8f7310843038ee88f4716d45104777895e12dc1a088ae882b12c47eb4399882a481413d89531fba44d427681c1128e1ddc4b385a31cb20b244ba900707311dde20a827b226a21ac2828fe911a63b5c089920512a63c2c305860912ba25c44ba840509761ddc8f787108d8316644d34547a4923d5220ad1570a8d0e6676b8113082a423c201837d24920e6490a86c08a8f151c20d87819dc23c2c1568f928cf306dc3048a37045a3f7c0988e708a8f106c13d8679116e3b5c902827b1146231c51b88c30976140408985151d76178453c88950b020df492484051f0e21842918fdd09fa0fa42a386db06be3c9c8c983488d4b17348c646798cf209ec51b8a870a06481428a8ebb0bc2287453c85811f0e245c29182150d4a1b6c371854b06c627aa352ca5323e627aa33cca3704f63b5c08987a30b9a19e41368f090c161c8428a85e1145a16041be84051f0e248c0d68523042a1a9436d83e88d4b14140be8f270cd6278472f91cd03a919e67848ed70226) (ReplayFast.packedGroup 6 0x3c6c5a68b2322322aaa588cb3d033e2cfa57bcb4302222ea2330c66115ed2b66026804715b12c3600082fd05fe2f62583d0d721b92bde5a8810b160d2ba680f895c87af2df40cf8b6681231c8404883d681870f74061480389321f7a3ffc7210ffe12cc4014ac7a23a2e6c3a849cb89de139c4e5855c956f01bc92e4aaf86360eea4e5ca8f0ac114ce1aa8aae801314cc2858f8900111d363a689ca8eef1ddc0a781491885002600484fe911b2adc563888d19892b9e6f28de10866376a0b9c581211205ca563c14d029232ea55bcd3b19b6051468c45c58b721712507c2f505fe2f3a4c9c50b23d11d1e2b18531099d083e4c9820e8b8b1d1c13342eb9d260baa138c5a920e2171205cc0b904e2283a534ca6911c929fe53f8db91b2607bc62d471d89da3cd21dccc131b6a072c6be40b98af615fc1dc406581720192020c51900811b9e0be850503ad1b9638e8eae887f0d8c21f86e70dca3b3c55b47e39efe1f8a3a6c3c30e992ac60d68e4c955f0bdc78b4aa99f1e1cf24f1c50113c522c629c80aa8e3b1b743a0883688df22c48cf438188de0e0438e4aa7833a099a551c4bb1fad0166198832f00b200ca26dc23709b52a0e4ab834893a7398c147495789d613cc2ad489592ae36e2395c8950e56352a4e5c9cb0792274a176c07b05d928ee5538a26947328e41e4913e94734564515495b806e00d45fe474d939e0f1c4e5408f811e1d32484cb2302aa2b2a2b5c56b1a1e351c0a98cca8fe71fcc0d98e988f9b1f346b444c9899201da2a7c54f1212351a489caa31ad124262a78d0f02aa312a454c04d008e31e244ac72b1471196e18a87d28aa3154432d41e983d2068484d41c5803e008c05081c5066521b64368149115121b668f814f18811cae3958895198113d627684f50abd1dde6898c5102aa3532395c149028a33a22b5cfb510d9153e2a78d1d028e31a22a7c149029e30fa061c54f018615ac2be84e70bc200042148bed17ca0e44508456b8186153c2148bed16aa10d45f2454f900e030e06187770e42153c1cc8091146e423c408872b1411153e06187770a9e28dc2b548ab98da33a40a58d4a8eef030c563472b8b2e0fda2b5c7210122261c53c82910e4202444c38a791022222c26e893c8a9f1c840488a37211e3e5c2ca8a79102228241fbc51f09762aba156cad7121247da0fec60f057107b64ad88ab050626a20bac3971961030e55480c302ea04f474f891282eb030c5548175027e04f457c81ed055a28ec74f81fd086a28e20fecd250292357a0f6c13d15ee423c58880a11d3e03f4016818703da34946af814519f907b621a8887039234c2061c0c302ff46c40a140c3955205d40618af9055a12842e88fe50e56431487881fd0665030e0968aa9094205d451b833b01aa2bdc57c908f06ee05b405082f3061606240618e131c6632cc71c83f71b19030e57b8af916220aa451d817f1eb6098c586820503da153c2b580c282eb1ddc0ba826102791dde0ba813f203e1dda51ccd1102a6333a3bbc17515521dda0bacaa915f212840ba8a3904c22b9c0a14a3989424534541417595d22aa457b8af9147205d45589051039a0acc588cdc1086a34da586cc4f086a3212574caa909422be4573c09f0c1e0dc403b456b9b8207246c4417f95ce05fc2b54ae7886a15aa558cc03086a306a51cc17501423edc0a18a3915522be4156806704c21cae51d872b15e128e6050814301ce3b8451c8e5a955305d4212428f851e391251cc1b902492456148887691ff2ac455448ef922a2c4421984351a891bd6040807f0de91cae56b84350aa105d60ba842d114e183c57c456b995a38cc67e8e0d0cb238622a8c14d029e30ca0bfcd31192e359c1fb8d50818732b46e08d5f1b120434061825102fd153e2a783c9078623fa2a7c8f9078e23ba0bac28102e90ba6188830b058d05d65898175065644ea0bac371065628dc2ea8113024210b48b88af915ee0ff48fc82e90a9e154c5738551161605d42bf8585095a495c89091bb1df63cec5748b0d14721cac2b54915962237cc21b8d468e572b1425989148ad72c3c2b5872a962710b42504b119bfa37d421c8d48961f0a4414988e28e5717a47f785b1147d15ae39e873b0dc23984587856b0e5624bc2cd89c4961f2c3c58889951ca22712588c2370e552c3e4a48e5112e51cae722872b04f12c362ec88bd12d62b8454a4aaf8b523c3c2e149658b2e170a48ac9b3122a2abc4b24b0997e22fac21a8b58894312845844af795ee378a51dcd4b1bfe10d470249ef93de28ea57ccaf91c752c2e0dd8a8896132c246b141b5836a00ca584ce2b087238ca582ce03086a35324f7c9ef1ac210cc6ae44a1960a12846af4ae7865614342ea83fd014206d45734b05886a10dc7134afb86423d447c54af99ad210d471b4af79a7e10d46ee4af3886e319c0a58ce295e3313c0ab8cce8aa3153c2a84aef886e3812575c4eb09e61582574c9c512e623144f98291246a3952558c29115612b9e1a7854f09fd2b9600082c90142189a570c29115bd135e20284d695bf39547318fee89af0df426b4457819e115a2a8c55109fd2b5e56b814d029631aa56bcce7029e30d2568c31b062e158a567c00106020bd45ea4acd846e47144b74ac794b62842562c59b0b32251255dcf0122792ae642d877693f327e469a46d5880a))))) (q (q (q (ReplayFast.packedGroup 6 0x6a45ca4083832200140068001007611cc273847517de2d5c5f383d515660bfc1c8811114121f1c40380a315ca41440418e9d0c920e6c38a8bd4810711cc23c8179030e2dba006c5830b1a031c0c7800d088e1b2438c400d88620dcc09c8005156e0154029805100020b242c184ef001a189c041819d13161a7c1c88b7f0f3106765678011000200ec5f38b1f0aae2f5209cd0bb156e01540298051000a11d45f78b8117a20ef440140c78322063c0638139033a116c27384ef013a15720cec00509ee139c23a847705d6116c2238583000a0004164858d0c520e5c581914f077e3f0400b4191951e063a09cc0c7031e116c04340c7818e18340c8800500020b2427b847309ce11dc1b78fc1025a005c09c419188ea11cc26580c701e62b644c5818f089a2fca0c7c00510f9031e002846906e6031a09cc00515d204fa079c47508e6132c002800117c62fbc57f83951315031e0008087157e18a2043cbf1000b001404380c700de0792063c41b000a42ec0438ab700aa014c27c858f08e6139c23a8479018e04e409b812b1da20adc0f0818710021f240e481ed0ea6221c5bf40c7810e001422c80f2810f001420b806f07c6001420b8139010e031c302816380da01bc1bb40c7882e001406390bb02c60fcc212416392ba001209cc00501e742ec55b805500a6014423a8beb16422e143228bd6810f139c2778005156e03cc2af84170566021a079c005082e021c00682b300a2198455b80550022014c022804f000200ec2398b7310c61fec58a814b1595031e55b805500a2160c2c6847308ea1b241ed90990fca1f743ef84b317e5021e55b805500a211cc23a90bb21461f6c3ff818e801b42ec55b805500a211cc23a87e1103a20ac930818e800b106c0438583018e105c2778005001a2fd2002cb17000900362ac800c818f031c04380f3215a13e427381e115f903ce06386bb0612272a063c139000b031c1588004818f021c27c847309ce031c0f080f321ce20043e587c881e7031c07983090d75031e09b8005810e00141598bf4801b3e8c3074005800200ec27c847309ce031c0c881e11556439c0ce88010f9207243a880050602069c0b1847d0a7a2ab45768221021a19dc40d90b2800b07240008b6f16022b047fd81a5000a04343f882cb0019064606384ef09ce064419f855e832303cc0438583082e13bc15485ff2371031e27c847308f23f3423a8473099615f476680870ee603cc184841709f2139c0ee80c7000200ec164847308ea15f435684cf160e430c2ed830f14b61f1c3fd8b5481e72fd4043c0870562021c07982db05662b0c2c18087056613bc15285f901e6105c19f90b7027503ce04382b108361dcc0438417032203cc09c81e281e70acc27784e70ab611cc23c80f317ee0004164847308ea447456390ca832313bc239847521ee1554265925d214614f4187822f22f63ca487381ed16860f541eb409d81b60c5c03b4087882e064404e8135010d058e23984750ea2498444d88b8810f027420b80010592021c5e48654810f105c04e81390ee604bc0b18b1708a6283c55584f909ce0784000803b08e642b4402819d10021b443e481c903be082c29e82211cce19dc0888f1b166a021c55e420b88a62014507812f0272105c30785f304163a7c330420b8e66198a0b1ca8f09de11d423984cb09ce158427c813903c211e40c3812f099e0c3c40282a90c0a2a5c2ed820b0cc22bdc1318207161e07b40b18b468bb711e423981870bb62d040d28b3c8bb7176c0d28b8917262e4421c81ec8bb72d7c58e81ec84172c345558001007618845898f1b20322b6c8a08adc833b13e427381dd00020b242398b248323104c273857d033a176a04ec41703222f2435d8191082e26ec04e419193460ad40c889a30826105c0cec603085506460c889a3082e13bc27c847309ce11d423c86bf02620fcc58d81e1229a439c40087c9055248bc105819d08de208235fc13b067e268c20b84e709de1dcc09d82a909f242b40ee809d04c6081c86286be8323268c1848b1b027611d423984cb1346105c3b9860505520c248568909032210441c38428921313e427381dd0d7f1afc0f689091779268e27784e71346105c2398475099610448e2842a939711d423989cb099524264848149029e2b224d1c55d1345078e85682b303c50f5e5868af707ad268e00082c9215618a6314898b88e611d44c589a28d7f2d0c595814715a50f5e35f8b1102ca195c350836d07ad1afe000803b00d63c8435f836d1699268e239847513452bf63e58bac957f0e445f545578722155a3e5c00108e62fcc55f87cb16d92b6657e800081e73ffc35d409d813a04c40794ac3a15a04e40f1c1e3000211cc5d98bf715861f2c5b84ac797662c0c1288b7090432b045808b6f170620840e6902d200107260e481cd1559077e27c84e703be00041648473158d21f600082c911f908be56c822f10f92c5e00082c90ca92c5658a8439162d2c9659e90771d521d424aec05112b92c8e5a98b37028a2c6258ecb6908722d9a559cbef086a2f9a3e4c00108e62acc5af87c917612aae1ea8b41017e2aaa57ec391072e2bf258dc001059213dc273813106992b7686890d916652b6e8748aaa95972b2c56d843915b9031e1ea8b4d018e2d024aec04f12b9283e50780009627000401d86211e42) (q (ReplayFast.packedGroup 6 0x1b3c2598178815304140168184810302040b086f281033a7c0548c9f1b62098c68b8db902ce04341c3805100ee0bcc6c9804b06be00dc5cf8dc702aa43e4894830118b6370c08782e11ae209440cf91db04d6190412780811de50b86170802901590b8632f818509160c72086cd171b7204140138155015a316a054d13718b604a4606911f0c5a18e403d80c101d2098c7408d9303de02a46e391290e9103960ed85c70b921fca059c3190fa5020680f896080ff409c88f404382c20394438882f060633646e3914d1b7e0b8404480b3009224640868b9d1732010c6e288311e420ebc0b283b3181a194c32b8f1b0d423f3c04b836906da140c040807f239e148430f404382c20394438804302623032021c0e519b20584438882f1b8e04bc64f80e1123236c41f98303229a36fc1708089016605340a28049021a2e745cc80431b92158c1d986251de647ec318864101f209446b8851b10ca06040e387328a37100c28d853f0a821ccc04b86f5038e1b6c39f81891f92449c73d829914c9010e0728cd902c221c44178dc7025e327c0708db1229a36fc2aa84431b86487c02182511ae21aa4018914a8887110c8a9455582c20394417887119b2371c8a68dbf011202cc08680e1206218f43298165086210e46e187a9241636f48258dba8767068c12e8d92875f03940b0901f105d0c0e01b8035193e04b460642e186060bdc17e8dc31b7a36ec0a3c3a71ef103966e385551b86051c68b80e5087236fc8a68c5b029e155a072c5551b8603941d88dbd1d3e327c01b83af05f2013408682e11e410ebe05e80b7181a407c62d42e1828e345c07283b3075e0ec45cf825f04c6096c6dc8d93029e067c0d18c5b1ae2372417080751eb5051e0a4855681cb04140748d17028e316c0b080e5193e009c2aa8dc3015a02c40678dbf08720c0c2ac839b1d1a37142adc41708ad156630e842d085e103423440b3816602b22aac5550aaf097c6dc45558292345c8128dc6821b04240868cd91d3e327a2a3c589186d14be2198e368a4706b410a852289ff14ec2fc44f98a723a6a27bcfeb14e913be7dc83210dae19ba273c119064214ba23ec44b082e119223cc7cd08ad11de25b84b1136111d64ce88a10506254222ec0511e79115e52d81b7836e284c22b898704f628420dbc45d11e60a4c2968a110e4216a433a873f036e222c23a9157141111d67938721083628dc49e8aa3141906de508872108ae261c22e88f3052606dc28b915714123f6433c8a0c88e745d462e445d88ae3fa44c34457927a115c7858a1088af115c50886030c12284c3908a0d0522458419c8a0888af28444fe8119046e180c3048a130e4228341488fef0b3616a426e873d0a52222c37088f32312476450540d78a72066c2539155061e035c3a580cb0409114e20b8462884b0df43f143db835e08dc141858687af16a47f783d5a0063a121dfc5010df90ef623584bb0e090e461b186d483730acc1588744836b06e40da436f87b21d3a104c71d04110d164898d2c844f08a4126829b0336277200ec22700390cd61178f451e250cce3f38940801314e40ef4001800200220e2c00103890cb60008b0a8613000454440eb800203aa180c00108b90bae000845685c3000419642db800240ba165c0010e450ade000876e84af00048be422f80024592110c00104ad083e0008e968417000419a41f780023ff20f1c0010665077e00084fe83bb00042c941c983623d5a0d3c6191d5d064624a8f20831f153c384856a830f0b74539417985760b8209cc2991d6e14ec0de820e81e70a4414988e0818f3904051c001019a07da048cfa11abd021e1a085d8810b248c14689c6810716a42e1406180c221b46888155189d01864368d4a80772a848d18a2e802f0a2c3bb4011880a1baa006c3450cb9001621885468003005c037801107c60014273857d0bc2005c09c80050022003400082c91442189c0948ef6802f005c0088bc900c200ec00684ef09ce44bc2ad4061831e003400b8011143d00ee87b8017800a3f1401d8191002e2b6400288070022003400082c909ee11cc273847508ee29c4313812905d601840638a2a80c300045f38b0116722f5408790fc80770014006800105923c6200bc011002e001400082c901060f8a00bc00d000a000416488fd0c4e04cc547800517de0004164862711fa2f8c00684f709ce11d423b8aff01e60e5408782eb17a2021c2ac80a300c20214883401182d200360028001059211cc23a8479002e014c02a8ab7001a485c5ab8819203a2b940c3400d802e01bc006800508e611d423c803b0ffe004421a8ae503020f8c55b805500a60004239847516d22dfc23e88188023005c006813900220e6c1ed403b802e2adc028804f163e052c5714011956e015456780510022014c0228005000200ec58c8b8117a22fbc08481a3057612643eb8616802f001400b800d00020b248da807701070c5c47e4017801a001400082c908e6139c23a857d01060244313801702f2101456c90951dee1784239847514c229c42598a5082f30014273857d0bc205e20cec1af131d05e600b800d08ea001423980831456201c53880c78966286a00bc00105920014313800d08ea11cc041809121422c245a98be307aa04442298bd101460e5457f90951f82005c59140a3800a00044c586490ab2) (ReplayFast.packedGroup 6 0x1bc30e80bb09a200643b68769096e004c7128e3106aa1d8a00cc71700de02ec268804f03b2006400981ef04d50766146879a817718743b8828d0f3d006638b8019096e1eca00cc28b00a6013c00c40458022080c14b80450176067e2dc8f2c81771efc14980570ec5011610180111bf601546f882f7009e004c05d80531b36014467582970a7a011401182ab194e00dc083836b0a661ae40d0819f1e36002c6c1911f0302076460b42ab840600446fd80551be20bdc027801300a233ac14b853d01760dac35c8f1b02a2447c691812d182d0a5e101801100aa013c02880130412055c9168cf4841337ec1aa8df08407080c008829d041109ae027801300aa014c6cf83551b4908263df804f0026014c053814b0ef20aac29a82088297013c02a8f750026014441e814b06aa33d2101cb4f0022013c009828b00de1eec76e873f0e020a5c101882304d6133c41984b309360d5471842038a16080a14bc011009e004c283824d014e1dd2101c011040609343b842038022013c053801282b3090478f405b8866154202bc053009e0562008c05b00220c7c101805705c20a5c1b4c42b20ae10b214bc60500af204c0368053009e01bc420860f0e2e17cc4148833052e12dc6408da31bf207bc02b42e18f4e1814409885904d6142441987751df21cec7678e6105c21fd42438728867f1a0c2d483d4863f2124101c01100b6180c101429786c61eea101c225082610aa02dc05b0c161834420405b80b60a5c101860b096e1e342cd89ac863b16fc2c8904e852f004402d860d052e125c300841f0842212442084b70745016e02d860b0f75016e02d860b1065016e00882030e2e112402d82978c16216202dc60b00a601548e184af00a20a5c40782a900b50a5e41b873d0dc21fa439a87d48407182c42440578a121dd2008c0570c0e015c00882b5040647543c8420380a2013c101829d1155080e14691a50ec5004602a804f0022202489640118022080c02a801100a20f041db87e88407204c02a804f101244b41e183c70fa1015e00880570f760154027805110b2151c3ea837d052e080c027805500a2151c190845d08be21242518837028a3d4214bc2971025080e3f4832100aa013c0288ebd06fe1cec76783ef0406054422f913880af004402b87f486070b7441940578f76015c3f487d500aa013c037884907be0f14896405780aa014402b42e18822089216fc51123d1004630586090c060b843df87af0f6a1edc2d486830e7a0b7c36186e122c2168c28787ad00221eaa16fc0550f6e1ed4028806f0f62134c25d8d05248613347109249073a0b7a170c457052f0154028806f07c60edc027912d050b0a143e883c70f810a1692483c30fc909ae02a80530a6245520f2c521226505fe0bf813e837f395407141a38a061bf20cbc9c112de0a0c46041798b4241aa084c96d0279038e071897281f33e7490e83110142424437b804081c73c2c071886701f244d449640e381c609b4304897281c703e449680e3129e05e47588975032e1cfc08485ea832f14f47718eb10c1e1c844ba91570a06071c37188b512c6147c07c892d1d821e1c2a590b9115e12c4086896882f3038c4a78edb1dc61c82086c29711623d8a084c2931fd2233a07cc97301f2182c39041038db61cfc18f83e681f325cc07c860312e903e6071894f02320a443c5894281c725cc304826d0f0e1d8449684131d82180c30589750bc215fc07182910e6e449a071c70f082225cc49a8f9b125a0a4476e873f0ce6178c8fc842d0e423b042d1896301c61ff4050826d10ce26f48ca8ea5095e4984467834112d1038e2d1832b23d20d44188908701c6050c9058e9f0c95038e30488548153210c45286ae810316fc82782b680d335344a38d22807316fc77e819b1c8614e40cb81bf05ce1d9c12181031fcd004e631801318a200e4094805100870a9c53d403994962fe40098c5100a6315c0288c390046309c083806918aa00e40c08f39038e010c05f8080807300e45fc40818562002a01cc0511872014c62b806918aa00e479c406983a215e201ccc7300a230e408380e10026314402a8c7b00de11ec01c8397072a322c0f28c8680730a1407d401380aa31ec0288c39004604240098c5503023ce40e3847b00722fe44bd804318e60aec034805518f631cc17a81c700a230e408490810e65010e02a8c7b00a6315c8408489191e068c17d87328073004c62a802301420602009c0511872042402a8c7b00a6315c01c819f015231cc0718081184e010c320833b0026320a040c051187204b404040e380a6315c0288c3917f207442bc8a4b184d02a60298c57033e014461c810900aa31ec84082f501522fe44bd81d10e6502a607180a9184d038e0298c57033e00e40288c390212015463d80430c82004c641833f0cb2322a054c05102c2239a040c1451885010e12880f88017010c69c800b0102336468b8153054e36e2040c0431a72002c66c913718b6055c740400b810236fc06c8e9f193e02a40949137181a316c05a803f05e60c5c188830b1b8636ec90f8dbd021e002a054c0811b7e3a7c64f80a9021e370c18b810c81533a7c64f8d1701c602046df8051089e37240868317015104360408dbf01b200fa054cdc3060e327c188830b1b76487c6de80fb0c76190435386a305a211ec92a80a90736))) (q (q (ReplayFast.packedGroup 6 0x147c89a8ed71fba26f408981ab0f161a94190829311d508e65a7835504720e64136874304720d5413683c90b320e647f489030a5a0a4c138435584720c7e75d8a5a84730e640b18225083624348ab8a370b02285c136888f1f0e11ac2d48505248a23dc2f281ad0e7e08e44e6431d8b32166c2cb893e8607295c25882ab13ad0b860e1811f1da90b5e89a8eab22ae0b5c25d85a905c21cb44b242e1a26a3aac8ab82d70976165c4de8fdd09fa13b479386e308fe42e4164835f0ef50b5e4de85a912021d441498fab042a1cfc4ef8f27096e0b5c2de852285af22744a68aa314990af63418e471fd2241215bc38d05222aea155c3630b5e414a14cc4b3096e26ba14bc29d1db10a0614088e5101a238a140c28111a90a162cb85a906fa10142b2428191c20a1446d85a90502236492588d685030a043fe88e2850b0a044718285146e238a142c8e111ae100c20586e511b10a0646a88df11c20a0446d88370e7e1b8c8ad88dd050a23648b088e2850b238446d8e7311ad0a0675d88e284f7274c920426b86f611b42d9871a8487103c15a80c2845739040304225a26a06d620d81b50a2e423c00d80a114860ad4101d1a7027d06d628b85df036a004629e8010836b145c0da81ef8bbe115a0ecc57f0af60b8c1da41c59bee2bbc6a541b7a2aa133a0dacb4f086206d448691350b2a09b44068fb7002223fc218817b14be240c924852d04e106d640681b504da44d47db88ff036e10141be8cb502323f244b8891f0dbe08dc8d641b7886249244e1892b0b522aa42f441b5883609b452189410c0628a42d48781131a046411b85291f6e23da0c1ccb50aee0a447dd417b940a06d40b18985211e27fc0e28a0702f606dc305893b1486060c44441c5836a28dc5008a03211e27fc25d8163130a180c2ee8a43051624ec343888882f706d451b8a011406423c4ff84bb0a02165c0b189850b9e1f0c2d4893b046e1a0c39f873d1e4e1b8c37082a320c6120485c8fc7057a05ec1b38365079e1a5a0dac41b1409060e0e3828302fa060a0b1ca0502c6106414a87f682c728148ab89ff14060e647f488f102c606d4500829322d106d6502816322ae27fc13d893b0c12002c1168189111205f42158d8e82c728148068fe911e2085489a888882b30f448e083bc8297111422a845908a2114a07cc3dd0941004600880f8821b00440864039802200e206bc01101ad04e600881b4803b004400e412580220dba04ec0110139030e00880c281a30044264400d80220032055c0110155024600882b68103004437b407780221daa038c0110ec901be008824280db00443af405580221d6a029c01107f9014600880d0809f0044140404580221d62021c01109f500ce0088756804300443aa401f802200ca00cc01100ed004e28185228023010c010801100322102008c013003e16c4008835f00a20114108804e80a300840218fb71059013e0108053009e0a6c10240458a3e276a010c01f008600840b4801300220d7c3dd87751df60a4c908873f0ce61ad4022884100a23a947d6875d0fea048c4d0405180860114420806f0022007c3dd80130526484439f86b50ce60d7c02a80530f4e06c47528fad014e3ee43ae87f506b60844050921d00e2076c2e386350951007e021801e808b00441b9802080873aec010401f803e1fa2012cab50875008601080130bc6007c2164021803e115c1428011213e013c02880911c6e33f464282af02ae37fa00fc02100aa014400f8809076d0086028801f0022013c0b481391459007e036802102d2004c2f180430856007c01285d507060202021c02102d20564409804302c2004c008835f008901b6010816902b2204c0218161002600441af805500a2192c022c3c1008a00643ba4045888239947234043804205a40214021802201b4037802106ee00845a7814b0226004c2f1842b02461eec3d3923b05221cec73088490f1a2b7c7ab87f90eb900860a5811300220d7c010801f0272111c20e8f0b063a04947c38044829700440278051029604e4423415985ae24320a5c0130bc64154215413988b6113422e40bb9cea1792038c3030f75008e226854c8027008c009801100e2113402a805108b60edc3f58461009e1f6404883c510a101c60118013002201b40378071106a0ddc02a80530aa63baa038c023002601c4304885880e3008c4288815002600441af88450c1e106c84787d9077e209a011c0130046181402140238c0e004e009807100220dcc0b4806d0042007c011804f00a2052c14e80bb046604e47ac841f024a07aa05dc41702d2028409f806f0176440c20f822a8297004420b8169029611940ac8423229d05660b4806d09e2013c028806f1571052e20b8169083e174c008806d00de0ae42fa8299053e216c0e2813e80e33c2c42c40458faa1eec3fa803d0ee9004e022801280af0a748a14045802201b403791c506ed010e0b1801080270044036806f06ee1efc0278013014e1de400cc29b00ad004600c8011009e01440228225008628b485b88468087004400c8045044a013c028812b0085011600881691e16052c3dd4019808a004400c87b5009e004c38b87b300a601bc30e829d0ec613443db84b700e100660088045003201540278013053a082205dc5b90542056200cc28b0032008c02882410b89006638b8055009e) (ReplayFast.packedGroup 6 0x37840078ce1073a37641cd8127004d02de0b0800f19c2202c0a2814d1a36375405b8f6880d703140a98d4100d610c40078ce1024e328c08380370092202c0a2814d1a363754162800b02ca3c840a98d41001e33840a28d1b0312376c6f382f705fa37640a38dd682cb068412e8d9682ab04a4608415382d20316134800f19c2049c65180e1020e03140a981551e5604a403fcc6300fe30420aac153018a003c1684153801e338468d8153028a35020a9cd1b018a003c67081511fea318a062c00f19c203140a980c5025230440078ce1024e328c070810704d201fc0f940c584d205546ed800f1016003c67081271946350406281e701c2041c02480fb0c8218f40a6867b0ca637540b281fb0402002c6cb81a123f60d9410f426982aa003c670812704d235044058145029a346c6f38dd5057a03240a182c3001e33846a081451a360b467b4880a85870b140058ddb001e33840938ca3020e00dc02481e700c6110c6f442bd801e33846a0880b028a3d6c68d4269824e328c1348de5072e482c6eb4269801e338409581539a36054c1538dd482ab0c5c1348d1b001e33845da815484d3062410dc31701b3036400c4189a29a062205bc955040202dc005415582a2086a093c155024e346c0078ce102a637541538154847304a468d410ba29a042a0f4cf791bad0626007880a82ab003c6708d412362042e0a28d1a817b01ac6a0400f801e379a05bc1a11b2d009e7bc920c801f02dc1538dd5004e318c00781551a3501961588db0801f009c63180b7176a0c047f29025024e04ac09483b104c637846518de51bb2365c087839305f2304405a895b056207a400580650342071c00781890916375a013c0b7017a04140139106817b02dc1d583b11bc2376415882a705f202f409a81371946256c0878238817b02dc05e83ab1bc20ec46ec82f9054e0e6c89b8d1b01963d0c5da83010af603b46f2810b1d1a3a7c65142559bae483432142398016304405f80b701962ed4057910701ca00a40c0826303d2365a085c3ff15ce3d3c27f842a817b05a405bcd41016e097c6ea814f245502de6a08e9f028604ec12f80e9016e37540a78c62816f0fcc9188fe91c820ae2035c0bd016e48ac608403582160e746eb8de905f600d402482391b6209a416890850d3a1a643538a77092e126425c8d9704aa01aa134c0491bd2375c1ce810b047236c417d803504d21a9c36683d30982185c05e82b11a8109a611c8db105f600d453b8497093212cc25a8d971fda095687680b518c508e617d8035017e06a431086171fda1a4435382d1096629da10dc2eb18c508660958d1a83e744dc63141e980960ac4153800b049e07a46ea41938326408a051cf4f067a028a0eac08d0801074e295835881570a3419081190c9a15cc2b4856d0aea46ba03ec07d082e00941b9847b07ca05a430684691d42075420b860d06e605a42348ec9024a10ba03ec1f313ee07cc03e802503a63abc42980ab0db507ce5a7802483a7101453c40ab8a16173453e89f70642074c89a88c91c36249429a80ab1f0d074e42b81d313923edc1b0892483a725dc0e989c883ab0dcc3a391dc82c70dcc91e410d8b9a07ca012c1d502c604340128219139244d455089250f3a232210cca9f03ab058c086802507ca075400989c283ab0894280839911ca271c43c8a690d11058e1f281630026058c28a802500fa270c0f789c71ce6260a0b1c0251fd22722086c02512620f940098976804b01f4012897112ee14540f789751ce624e2012c025153e043401288c300fa14541ed81ee804b04340b18ebb04d211ec03e859d2376232411b81af174200920b1c10d00fa058c53e81d387b62322012c1af02fa140411b86f10cce19fc2418fd7249a095442b84bd097e03dc01241638a02043403e81d50432199c0b1817d0506074a10cc07d0a2a08640f741d580fa14540f7810d08f616740ea82199dbe47cc03e851503de04341ed888483ab140437884830cfe08dc0b1817d0506086410d8fd71cbe095425e8545072a03dc36a87bd0049058e39288c7097649242b3410d844a2a7c7db822508d61404492864d13ed01f623d83e500f9037e19283270c2101f606f8a2e804b06bc141823702fa14142cf86250c6200940eb86690d02094a012c097050601f4193802481bf004c11281f0804b0df40d7823709be09dc346868f1e4e1b7472f839707d9004e75d82250472004c01281630732115c280851f0a7a24342c08f87021a48a425d873f1e4e1b8c8ad80df06662a8c43d410d8a02147c2e58891128623e40be8e47035a085439f89e11e4e19ac3718325064e397c0ea878f0a95004e01282390732147c48691570af6160450c8f87245223d439f822522ae1d4410a8399143216a44de82931d56004c50a89de804b0c7c11c839922ae04340128fe904720b5c1cc4025886249242cc85a90a3e172c1be84052452135c0128425067e490c39f873d0e7608d42a286731d9e3e3c7c38fc90e4e2332086c3990472147c15e85e50e763b3c0868405148904361cc823922ae293c28082c3021a0c0a161c3990472147c15e85e50e7e241414982c3044a227a161c6731d4a275a15ec3990472169c1aa82c31fd20af489a8eab120a1cfc44f829300250d561cc85af22ae09a41aa81e70efe043628a810c86ab10141cc856d0ade)) (q (ReplayFast.packedGroup 6 0x104c8b081b508ae009400480e10202025c43d40e181c21d42081d161036a2634060c009004a16a4776873f1e4e26240048aa310dd01a68b08063124e0024012829112820ce449f4063801200942d4806305223fbc39e86e10d81018e004802508ae040c92480c100ca0f5c03185d9096601a44cc9161053101a630487fd1cf6265a031cb4f004a115c0049249020603040328fef0e82193c39f86731e4e178c140852d036a24ac4398999035a458420989af1cbe0b2428a890d114e394c195857f085a018c08983510692057c0fa903901fe062c03440c1804a00242cc80c10bb20d0409684af0806124c51b897c8183002401285a91df21cf43708e85018212bc7ca899922c226ba096c025001216642d48341095e3a14249872f0c3610ec4be835f0c12089a081c0250012492422b833f2486455c0da8009004a1d442d48eed0e7e19cc257810305222b8449988b31d4a0d044664103833a25e40328ea5050103864c480e1203503de92480f58b522aa49144097835e12ec11b82831546004c20386f9022603d4336814101261b9a03ec751050624fa028c98d12820a0c4474025901a0094028807d0a2a00245a7890d03de168c50e8a871ce627aa03ec515001208945a785df121a115c2bf85a3143a294c3a88a8712ce3e440d78503050608dc089827713d61a341b186e30dfa46540f28a81095e08541a0891680a300941cc9157136900961cc8051101a00945a789c2804b0e6403e899f0a7a009203ec0090b2e0e644988ebb13561ff44e184bb130614841b1822524b2278a031c0a712f9014623d8009044a01444068b4f031201f44a988a3050615c2028c80d1d76104c3fe822508f60e640048f0b0a2a0cac72981ef03e2044c02888c312e206bc14181b880a3140425d92490b9e014449c886b06c6148426c81af07a205641648397025a027c1a48a9b02da32ba028c5010976044c0098885232a1c4c3708566802708dc55181af05062eea004c1a11e16182413680090c06004c4fa85210c161c841b19161151611ac1cc89c7044a231c0d789bd1096213c82a80e300c607c48038113046e137c0be8277117603dc4f1868d064612fc25e866b012e4934791400980263c2c304826d0c161c842e88051044a01ac8b08875137a0a44893873f0e761b8c73081a11102465441285150656415407181131eae06ac004885c80a33c2c304826d0c161c84301810300d6038c281851f00a20adc893828112fe1cfc10a91988343004c78586030c1610b4453419d895e11dc04341039fd20a6c785860904da140c28f80130c161c8430180e322c2243445382430b0219f415b897f0bb211dc1554013837e075c00982910341004e112810311023c2c30587210206273c11280130836423c4bf840501c60a0c4f3817d148d040e785860904da0674112810303ae147c0df80130c161c840d38291131d069e20281a70ada04320cec22522ae26f2081c1d7037e004c785860904da182c39084e103c20d8c0ce8405020610fc35a814f03a506760ce889083c322040d7897e83af3c2c30181d6837f3c2c30181bf03af298c78586030836423c03e8a8a837f004c785860904da06fc0d082250836227c84780e3149e194489341bf844a3c2c305872103ae1df436e91f312fe3c2c30587210efa1b748f98f0b0c1209b4893873b1cc206fc44041d79e161824136912711221cec73081bf131d06e611b82770d1a3c9c3358e5f20ce1b9a0d0c013133501a62dd82e5155e12aa00bc01700d1062652f807d150d060e49280a713ed059680f820482ab0ad400740e58366078427480e482a7142c189831b1505051e6508393195105161048c6e824f183c007410b93f210d41dc4097a49a025c0eb41078bd61cec730877d0dba060a080c8371d72456a07dc2611fca04ea079c4ad221e129a070c2911311035e1c482c681970a940dc40c18b2e1ce205ec5bd01ad02de1d3910481470c743c94085848a00b40748aa680ff047c00f4079951a01f4532406ba40a004a032c29105260a02031c0e3138e0a0c463405181e6021201bc341117900d614e8e3e804302840ed86b323ea0c44010402783f23902007c027017a009c0078ce1006a318c05a81510472304201ad137203e009c0938bb51822050406080bf1bb6028c6d8402780d6009c01b8ae71e8e00d4631800f19c2054410c4037806a003c4058037006a318c0078ce1024e328c070810701f605443208d1b0c66447c0aa403780d637840938ca3241a0e4c19b8de4806b009c03580511bb200d46ed8f47019601ac09391071fea407c03c8c1104aa00640f3800f19c2049c6518107006e012418a8de900c6019201ac06b1bc2003c6708431024e2ed480f82eb18220c4418c920d00690146013806b001e33840288d4102163d1a028c02708622ed4065901f226e441c7a18c111fea346c045805106160baa028c02700d62ed46ed8ae700a213e41a181de80a301ac0078ce1024e328c083920d0325009e013812700d601446f08ca30726156c6f24051801e33840938ca301c2041c07d863b0c8e0402013c06b1bc2003c670812719460384083804907360e746ec802701f6190402890eb03d101460078ce1004e01ac6f0839d1bb20e6c05b8d4100a237a40d4806480a3003c670812719460384083830f0fde014403f402780d6) (ReplayFast.packedGroup 6 0x4e609c8348828f10ac23c4139828e038a075c1a50311023614282550532089c05382a0811704e44ac405d8a7a0db2026c5b901d5012e7b48060800f337c6e8814d1a7d000e0018263000d000e0018ff5009634cc001804d1b3a001c7b48f4f0e123e2468a81751b420eb46d3845308723afc3f681190f29000e026804b1b3a407c14d8003220e00ac045808d05622774103904d09f208341a64003809634cc14d8d990292012c80f8c0b03ce000c02e8f5d1b2241e40e68d948293052468a4145a24e3fbc13640178e8a409400b4099817e0262099c16907b903b619981f105060852062ce09191a055c683409b82d2086c04d83dc817304a48628a7a81370e4418683130b7e026c1ea82b505620a9c7fa80c5026602e4177814504ce40448ef84a509e603b42e38137227505161d58263123629fc16b40b9862604cc186856301720eac131891b14fe279447440b9862601d42df826723be05bc45b9113085602e2099c1731ef50316158918f056a026c7fa82b1054e03140948137026629ec53f83a5075638ec1fd83b0818b0ad4062809b1fea0c3418983d505620a9c1278145032a0d2c1c74195832a1bb41cf812b072a10ac71d419580ca0e8a0a2c563112a051443f409b87aa0ad41588563054e0f040b08f530b7e3fa4004816700320c4c22b809b074606540e5901104b2093c102825723ae0672102c395079e0ee421e41cb8562158c10289dd1e86072a0cac2b102520594099c263203e29ea04dc2b101ca04cc094809b02ca0e1c0ca8033003e324c27584f3115901b60368e5687ab059c18d43bf877e115a1a5c95f06950e460b380188653044c77343058c0e440a177c671025617020e5c313119506260e5818880af109c02b842a833f1254182418783ce48643848f691fea15aa051c0a30691051e141833c8147028c17a82eb0526391c39f86731d4a0d0a051c2f5014601dc19e40a381c60a3472a868d0ce647f41a14097853a0216303861d0c0e067c0c380850c0e3adc3988329082e051c518890314aa0b74053915d01463fd41c8809681470f5417780a287ab31ec6ab87091ed2252a194c187010a275420b8146830f0e4430387311d6e02140c342a1851a04646378f691a45061e14c82bd050a089412a8321030e3cdc73e409789ca1c544cc8a311206275404b8a5481db04a42e340858c0e1cc42258eb701da105c0a385b902d2005c3a2808504c20e4427141478c0e107c2fd85fd0b0a0fe2076c417028d01de7f48fdd03863b5c08d82a10722091c00f8eab006a0e7c2e980ed0542091c7558035048216e45538427038601b403b819c81db0c040769129065206721e9cd652472381a1e1d05d04650e463038fa8837b06f47c442e785ce203a18dc31b0031049e1e183908013002409341838012060a03cc00900f100de0048036832f00240cb43d1801213da1e7c00908e900ee004803a878b002423743bf801228e21dec00914750ee6004891483fb00240fe41ed801207b21dbc00915890ece0048acc876300244f643af801227a21d1c00923750e76004863e873300248ce439780123bea1cac00920a10e4e0048f4086ef002479f436f80121e221b6c0090c1d0dae004883a86cf002454643658012241a1b0c00911a10d66004898086ab002449b4349801223121a1c00913e50cfe0048a3e867b00244e2433980122922199c00913290c9e004892e864b00243d2432380121e8218fc00914c10c76004899c86330024519431780122962187c00912dd0c0e0048a2e85fb002447d42fb801226a217cc00914690bde0048a9485eb002449042eb80122a82172c00912210b5e00488ec85a3002449242cd80122902162c00913910b0e0048a98857b002451e42ab80122a1214cc00913e10a16004891c84ef00244fb426980122a7a12ec0091191095600489c0848700244ec423980122992113c00914b908960048a90843f002441f4219801225da10ac0091291082600489508403002443441fb801225aa0fcc00910bd07ce00488a083e3002444c41ef8012220a0f4c00910ed079600488bc83c3002446041dd801226ca0ebc009145507560048a2683a7002451141bf801227ea0dcc009128906d60048892834f00244c841a1801227420cec0090b49062605f8f2482eb1c24058838303a90186030901f0e5605b674f813a82b3407c55285c6816b0c64268409580f602d43178094828f3d3c7fa8468828338ec2978e2e825b16ac360406f8226299a02cc4fd09e60cc41978fa500de01641c581dc80b702a4477805b0559040e1bf85ad08da18ac166401b8036007a004cebb001104060a38ca102ea3842043c4af096e021c14040f78b421c0a070c29101b3046426d40c19d1e1bbc20a40b381660812051d03b1ec901f62d6807c812f0a3416e80a718c901f62cd82370c2501ae17a8f7280d3116c516406386320362028d033021100966db8c59029e34da004c06b169e018c02880691256249c22b802500121a0c39e86e10b524924202837d1f8e462c494406980a22d3c22b802500c6002448685a300d226344d79249050901a648685a300a206d401280090a3e03dc06040518012009422b80630e862d3c13981b5004a0024028915701460fdc03e406380c601a43fe817a80d3018c0bd81b500c6002401280690206025c570888e812f)))) (q (q (ReplayFast.packedGroup 6 0x425c0024171a0d200120b7c9a50009058e29e86e882c309340024153a38a00120a7c23b000905268f28004828f08bc00241458a7a3a2a099c4c7000904b62a98004824b14d400241178a62001208ac50d0009041e28580048207141c00240f786ea001207ac37300090396306800481af0dc400240d38abe0012066c563000902de15c80670b1502a6000860d1dfd02961e480f481130a74044408d8522041a026c1bb0099022604280a481030e14173407f8002058a037c32f01ad000e00188a8809b00a47d24031848e0afc376811b00fd009e20f8304803b46248b18e4303361b4c29c8030802b097c4d34005809a089c03782550232007440881d5077a3f24002828b009a089c36e877d053a09a2002c06f04aa00141468285009a089c0378255003a20440ea8fb703c20f6c1874005810200740028089004e26e400a801d102200ac14c80a9011900ae1b680170b15009e04480cd01020134113806f04aa0464136801d002a3bd47ae8aa521e2009c7a1802b1a3e2cb40ef80b70752454c28884ad07323482044c005010201bc00e8811009a005415c836d053202a4069808d203e080c044813e81a7007454e40a9802a0a641e0804d044e01bc12a811904da007420190930db21b842b384af116e089409681d4811b07141d583a701520ab421b8d42800b00740b0804d044e01bc12a811904da204400281d4810300741368811010202346e74081803a09b44088081011b0f240ea4081803a02041b6804d044e01bc12a81191a3a00bc046804d044e01bc12a81191a3a00542db80d324623d6c91980f101de01d4070d1d10775034e0378637032d023614c806f04aa0a147b49218810301bc0268015010209a42db84ff01190206026801d0bc610ac704406f80ee09a400e8811009a089c0378ed702261e2c0ea401d85320074303826904da16a402682271e0e1cec767808104aa474c0ea4081803a181c134826d0b52013411385cd0102051439f867304820a5489a8fdd1fd207840d582850a5a0a648ba8321014e3ee456a8ab1039e11ca040c01d0c0e09a4037c2931fd20a1200ec04d044e00540ea837d04da017c13485a9003a095414881190205007600a806f02d20f6414a91671dfe0074069841702fd01be0b4806f1eca0a548b38eff1fd20f0a037c26d002a017c13485a9061e095411b804d044e04642948285053605a47e181971ed614ac14c404d802a0204070841d009a0a14091806e809b005418780e1009a09a404082990a561074091825501ca0adc0f040e58536088c0b780e481c30054040841d009a299a040cbaf002901be1878255046e0134134806f04f501369018015857a013413480e1050a16c400a818b01ee3b5c040825481ef0384142804d04d20af42d88293022603dc12a839f044e0dfc081cafb053103de29686750e7639840e4830e810304942f6404d81c20a1414e8299010a0af41e8807704aa0f740c34015857a005413485b9053a0214187826d07a2166c026839d053201dc12a85cf0766053a026c01504d20a7404282bd07a209b418785b901c20204113804d0e3e0ad41ee818e809b090412a8581053a021440882bd05320f442e980e1050a061c053828d026643d454d804d015e07ac4558c4707e62bcc56b40818b360af404288110b72173406c823501020a6206cc37f0b5a099c07f83a10d9609ba040c08510220af42cd8103044a14dc8d9814722a9005600a82bd01c20a1418780d90102095206cc0d9002a125c89a8fdd02a613b40e0857b091d03661878015092e038414282bd0556020412a8295226a3f740f083c5099605c4149817d1b0102062d885cb0f0a08dc39e817903a900561878015054a03841428293057a08942de815304aa036411385b10496065c11b8fab0e7a172c0ea837b054602041554015844a16f40a98255057a16c40708285046e14a408b811505263eac39e852d0b960dac10f81d506f6168407b838108e22dd400a8665202e05245c582b11689054e14a82410e3e3b5a070c2bd05360c3c0a982690b62038412a829102e605d4112918903c23e0c1c6417585220c3c2f3873b1cc20e340f0822302cb0594072417382a609a4070825505220af40c5819b044a127c14c416f825207f2070c27f057a054c134830f044e03847f4825482a70c3c14d808500ee095411b85cf04da166c29d870b02a60894721819b22c646f436980319ef200ac01885811cb213b48c2415385320af41e8814f84d607520a3c2d9095e3e9c3658e50824b029c14c409d8b6e17fc29d80611ed2015e69f8c5f029e374201fc131094100061598001045a08a415282b1024a115c04e803f13de2be47a78057009e05d201fc09d056204940008411028e0dc402b803e828f10440a3409d854a0ac409284570a1608a4118816f013a00644ab8153062610441a68057026208aa092c17305620dcc20b812508d105ce11882b102e60dcc20b84691d4200620b9c0010562115c1ee80c3082210a43e68371007d000611482a50562174c04286051e5a0a5c0b9800108ae15ec1ee8301032a0efc0c4419582e60214213418988220ab42a88b0482a70dc40a989ee82eb003c1d18065160a0f4a0b9c605228505be118831a807f08a415282b1009608c401f80ca82af0a3c13c81af03f105267d5873f0ce614b411b90050a51) (q (ReplayFast.packedGroup 6 0x480c22b802b002e0fc41fa80310be60ad4028403182a60d8c015838b002e0fd42c285910afe112c2ea820f1cfe1d340a8402b86be10447c8802b0252225c15a838e805710441af8153089600ac4f7845680573e447f2802a803f104400f402b802e17cc208815308960d7c22b805b003f407c0bf4017a3f20d7c2c2915f0822115c07c8129112e17fc15785f6800b3b5c2eb80051fba3aac27684fd002e0b2c0654017800a0a5400b824702d2046c170801f1fba09047c3839f00ee0ae40158449010210ba015cf890329005e00b82b500ee001414a8fdd073e10ac0de8194802f3f742768005052a175c00b82b9018e1d1200bc005052a09047c3811b05c20e7c03b89b7002e10a4062400581d200147f2801782520a5417081671fba04ac123801f006613f482282e90031001600280171d3e207a00bc2951fca01b400b81310151005e00280e91fca105c00b8e9f0285005e7ee84fd03860a541238033003e0ba4012400581d20a5400b82471fba3f9427e81c30066007c1748005004b035400c4005852a091c0748fdd0386007c0029135002e048c27e8fe91fca00cc17481810d6e01dc03387c5058e10ac1f08deb1a9635fc6368c151bfe0064023807b02220bfc06d80eb0049005e00b8fe9052a44d40028fdd026204bc123818100e23e2402b8d7f182a32940e882510401005e03b839f08560a5400281c508ad00161458017000a01dc021802b06d20652015c0430516005c018802b007e0acc2c5402b8516091c7ee81c31dae03a400f82bf005500fe1458017226a3b5c7f2824701d23f740e182b90062010c0028077031e00cc036801f030213f427682c707c20b8c00c803f025a02da01fc0dd007e115a015cfdd008600c4145824703863b5c074801f1d56005c0028077058201f404d857b005600040e08485062a098c0db402b80560ed47f2409b8bae0b6a03ec0170676019a038c07706d1019e74f83370285010e76b8fe91ed1005e15a801680630e7c00280ae802f001403b83691fd20a2c04d824705c2059c4db80c504823b5c132801902363f9402181d9003d00160b4800500ce005c7f4828b00c201c422986b7032a44d4123811f016a3f947ee807d0b7e00cc0c084ed076a00c405bc491033901c6145801700c23fa405b80710516005c0ca8fe9009501c622d814b0516005c03080e91fca0e940fb819d048e047c03840b7851602da002c28b0009019e1458247002e3fa403382b500c2047c05e81951fca03a41318eab0ecd02f6145804a80cf005c7f4828b00ce243c0b587ce80cf05a42c540178516005c033807d02961134054c0a9033902062df8081154d019e00b814b009e01dc21740178516001489a81691fd20a2c76b8eff00ce005c06d8204815f01dc21540ad85223e2c57d873b0aee3f2a00bc0171ec901f614a806c80ab05a47b0805480d3181c23e405580fa02b402a8029015e451c0ca840d00d20aa42324069815a015401480af228e01f403440af881a119c0568055005201f405882a9032902b620680af00aa00a405680cf11a6118a057c07d0536065203ec055005a0412026c72106720be4172807d06a501161a180a705e900d604b8045007200f422b83bf006a01347398363037e0d5c0e940358a6e00e401a4045848600f40bd803906323db418b9253048600f40bd803906323db418b8537006b109c01a4039812e011401e8457009a0d8c739803905fa3eb43588ecf1cc2139a01cc457007a01dc1c983211ce6148408c829f1f6e06d428181af00721c44767925f0e0d00e62818e730a42465425b803903a5013622b811903420df420283e90dbe3c041aa83db046e07bc7ea8fb705ad01160bd85b7007a01dc121805f24920ce41b1829d015e3e7c022804d017a0c5c37e85031f6e07ca05ec19b0cfa454412280bd0ad648c42a8404d8b6e3e7c1218363074e390c3858317034607ca022c0770a760a74026824306720d8c0bd803d008a28946e6870b079d0116121833906c649246f98fb703e6140c37e83170682390c2578181008a018c0f0810b09b102be121833906c60d9414680a7015e486c6f940afa36a28940578c66807b064c0868537063e01dc19e834303621ee43908fb7007906c618f8343064201dc19e8119067e0dfc73e86db0d6a076c30380850516187417a81b1015613bc2a18fac83b70d0c08685b5063e01dc19e8721084e3e7c01e4193863e043405187a30e4201dc19e834901c60f6c0eb410d812e0c7c17b819303ae1c8403b833d0a3a11b438583490a0606bc086834283271c8418f8077067a0d0c01ec2f502320d8c01e81d682a32bd467f8d291fea0544643410f821e064a0d9c551102d0656455854915e1051e2cd8326822b29ac4858c451989034e0ed851303090166000829b036617540a38125032a04540ef80d3203e1bfc02c865f03f902a617082470152092403840a98a22326c123827d023601c2002c0a9000900ae29e802a8003000400242058a7a08ca05ac53d0169002629e8008840747ac00241fda302001203fc07f0009078629e925a83bf0cd400241d5932600120e7c53d10a9072e895800481a3034400241c189ea00120ddc32d000906961848004832f2bac00241959e2200120c7c53d03f906265688004830f14f4426417d8f2e00120bcc48d000905d6903800482e7) (ReplayFast.packedGroup 6 0x29b201cc1190392038a01bcfb7004700241a48005067a147c15b80e2801300e4001816900120104148908b0e76398402e84af096e010c7b08023040200dc11b8157022604fc09e90c504c201ba011cfb70006008c021c05d096e0104148908b0e82193c39d8e611d9e002403982730232011c021820106de0a240fd869323120d847ea8275047a08fc06f83ee80870a4484581190e7639842d4859b046e3d5c0318042808f0124023815e80e7017425b80410522422c39d8e610012000c0f98209062e46241b28329039101be0898169108e0aa40f5405d80820a4402e406389c200841f5405d876e1aaa021c29121161cec730873d0dc21cfc371851f1faa1c340fc81ab09aa0a6c77e91d903c901060018005001207a40208043054a017403182a90015018e26184c503d2010c14d8281028e1a0c3a0864f0e7a1b8419283230b5210c410b819100c60a1c34a821d06460b3c0ae806b814e0d62031c2a9001d01760f48041028e1aaa021c147064a0c8c021822305021aac10886830e7a1b8439f86e30ce60c9419185a90a3e05a421884c500ba13542a5819f0566353202ecfb906b1010e341873d0dc216a428f816908620ae41388083060e131404380431a6a36dc0cf844d1b65010e26281690862085c2a281911a8a11346a540418516019411181652312062c2ec814709390026341873d0dc2002414980050522021c0a380828013422c39e86e1001216640418005096e12bc020808709ba0d841a081fa8083422c39f86731d4a0d6426e83548013071c00280088073105c0014015863e082457081f2802300f4038804d00960464009400983ae01a40d381b909ba06d2001c05d08ae00e4004806d0022059c15881cf030e018c0a2800b05e60c4471b8e3d0006388c70b81a9057605541538015183e407c0948860802b02fc0e680990e6618c41e5869b00e50046004806d0072017400a914d107228b2004c0390baa02040208043005e28941fa914d08220e7c02e8457002246c403583d3160a050c02e833b0012040403b8291034d01ae12f82210286078432540438822017422b8a2515f10106208803900ba061c02088bf077e38da020c411007202040e7832b02520c441a88511033a059c0a2806f0242175401783f5012100e622b803906c601040218411010204a416f834706860ebc16484cd00a1010e020803900da017415889e508ae0d8c1a1804322a60502021c137025604d48a98c1f1a5a32dc71b9249021d010622b803906c60174020841100da1f344df91b507360c6c1a190c11c7a482c71184bb096e01ac70b404188ae00e41b1805d152601b41cf8f9d00120d5403b851f06b20adc0f7403980ba115c01c84110102010c0208a9280873e74208805d02ce0ac489b81290016002464182df068e306403d82ed039a36943a8865b1c6206a425d907d03ce028a020c02f08ae27bc1d5883d203e482c1a3403980da38ba011c5d502d2015420680a10a3200848d0840900723a7c011402d82d2105c0508042804302842018041004200b40a180e7027d00b628c80a102ce0ac400c85c905aa0d42010c041005a100c0c28020808302842018041056203f40a14043a34246c409f40418a32028420185c901160b4c0204007800e010a004c00700110176003805c810b001c0c14079800e01e2040c00714cd00ee003803a80fb001c0614077800e0e8a03ac00706ed01c6003836680db001c2154069800e0c0a033c00705d5018600382d080bf001c166405b800e0b1202bc007058501460038276809b001c12e404b800e08e201ec007043100d600390b68067071c1a08149095e3f5c3c1883712f100be003842c804f0e34923401f839a025200bc13302fa3de40e5400782a6007c007829d0c0e115c00b85f1000e009c00f80331c2a04547f284110211005e0038027003e015a003c03d000e03247ad4007807a181c01a80771ed23d6c8a68075002e48cc017923101e203bc00385b701c1001e3038027003e109c0034017804e007c00b8e6d1b9a34f407d814d19b900f6013801f203e05b444640358896009c00f8035053a027201ac0350c0e46d42258027003e0eac2f9888d1eb6045201ac01f001d009e0aa801f803e009c01a4039816239047c4815900520cc40694027804e004201ac01f007200cc03b809705f63edc026403380ee00e401a81a700ee0ccc18e8127006500e60258077006600f401c81a71ce60c72025c05f08ad007e03b801f0096017c0f6404b803e01dc025801f00ee04e41f28077006639cc01c8077034d012e90183ce803f018403b80ed009604e41e3801f01fe16b4130805b079e022477780510d8a044c0748ecf09c6100c854405b84c210447f2813c809701dc0f6802700b5007e03b844b003e07b43038169010a3d9414f8f4f23fd007e14e844b00c206cc218801f234a012a030c2b502ce05a414e80890c3a0e3c1958411226202e40b1401f803e109a028c0770c0e112c2e9829d00c217bc2f8805100ce07b420883cf077e0edc2b582610276431410581ff04b603640f8821506660f6c0df4067877e153a02dc44b00ee174c0f6860702d2105c04280691eca0a7c2fa8f4f04be211c04781e302fd005600a834480870b6416e8e430585007614d801c807f041c1a74033806a0d62018c18907c500ae0838160802f))) (q (q (ReplayFast.packedGroup 5 0x1cb439f8ef9004e45dc2ec400f88ae00842028005072a069c0d78119015a0682006c009000a008400a831c8017115c0028009063e0cf4148800a800f00140048457000e0034148833d0e86069a006c0070012115c005800d034e06e4570808d004206d2006c0090e86115a003c003000e00040048457063a0c7c0bd8291002a0f5c25780cd02e601b47a782431de20d92005c009067a29bc0eb40078016115c00383dd042a038c0178f3080170e0c8fc9055000600d408e800d0706000422b800b0572097c4f785bf01fa0eec0a1830b0049002e09091070252000c0068001000e002422b80e3037200641eb83c90016003c60e81a9003e321a006c003000200c2003c003000200440e3839f0032005c14d800b001a1cfc39e873b1e4e19cc35a86e11cc2395419e8281035a084c00d85d906ba07740018103001214b42d4832308ae001c05381f508220cac040818d0df6322c08981a702b60f341eb84370c460d6a00dc0031caa045c0a781dd1fae12bc0ba4017802e00641cf8e09003600bc7b49054803700241cb82b718de01ac1404019873e00241458065002f000c0928001010200ac0ba914d01ee02ca008c01100120e7c1dc800d0e763984001839f03d208dc00483b90102004e08981571eae06ac0d24011800605ba006c0091fde3b741a1400980d2000c0048411001a075407b80d700310036004800d1f223e6c02d803d046e044c03385990126028404f804d00ee06bc7cc868d0d1619ac34086e700e20044009817704a5004e001809f020e124416a80188023000c068400d800600241c1803b00be0e241c5858506f215fc033841100a2004402b82f105ba149c30a84af00e205e40068029037602c40428c7700fe0f72006c0030822014c0068203005d00460018107022e03cc0cc801700350026001804b06fa01d4000800500b6019c2cc800908ae492402891f30daa1b641af803d00f208dc0b88fdb00ad002600180670b32001402d800100960df403a8009007a01e411b814f00a2484c02b400980060392003c35906aa0e340f74003800600240338023000a3edc008805b007a08dc03b804d035e01440098f61009601a40038fb08027014402f801d00ae3db40344011807a00147db804d082e016c038801100263d84089805100be3c340608056800f1a3c36e868b0d8e474c0258f6100be001c7b74023800600b400480230096018402680050a06002402d80ab00a1008e004806100061034042804f00b60a34011804d202a19bc7308e550079008e02080548013000c0028009067a0a440119127006e1cec17a8e6100720c7c02a804500833b9c7ce8021089a) (ReplayFast.packedGroup 3 0xc07185bf000a002c1c18009067a0d0c148923b0a561cec15b8e610692016417a86bd0391003622b8f9d00423edc1af83970175002e00580090b52003c14885e90e7a1b8400686c102f5003e0068005063900360068009011a003c0028326801f00340048457011a002c002800f002a17648c48010802b0014006800908ae023400b800a801f00340048457011a002c002800f00230a042968014801f00340048457011a00140f4800f1e4e002c00885d9002f149400ac0a5034d0046001800b0b3600242d4800522ee1c9439b8032801f002c2cd800d001202342d480050021003600580090b52003c00640118d1a)) (q (ReplayFast.packedGroup 2 0x2c0078009002200340d381a105222b7c41b81b50e76016473082fd0d0a0722006c00f0012115c1db8005079200341ac88370e7a1b8410e400d88ae003c1e48011001216a4005838305223fbc39d8e61001a000c11b80090522004c7c84011801e002422b83b7000a0c9c1aa81b9052214ac1e48270801f) (ReplayFast.packedGroup 1 0x3000a01fc0028417000a000c00080e501ea065c0b484690636000c04f803e800b002c0028007082201f2003c2b5000d001600185bf000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24365 : (runProg 6 (evenMask 217) (s24365,get4 s24365 0) p24365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h62 h64 h78 h91 h92 h94 h96 h102 h103 h106
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24365 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4655,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1172,(R Z5764 u106 106),Z1172,Z1172⟩,⟨Z2347,Z6784,Z2347,Z2347⟩,⟨Z3293,Z7789,Z3293,Z3293⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z5145 u103 103) u124 124),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1498 u94 94),Z5856,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2582,Z7025,Z2582,Z2582⟩,Z3566⟩,⟨⟨(R Z517 u27 27),Z5286,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u4 Z1834 4),Z6162,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R Z7287 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3789⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5540 u62 62) u103 103),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2097 57),Z6434,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),Z7537,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4686 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1208 u32 32),(R (R Z5780 u106 106) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2433,Z6886,Z2433,Z2433⟩,⟨Z3351,(R Z7830 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z5170 u62 62),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u91 Z1592 91),(R (R Z5872 u62 62) u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2649,(R Z7128 u94 94),Z2649,Z2649⟩,Z3635⟩,⟨⟨(R u78 Z634 78),(R (R Z5310 u62 62) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u53 Z1885 53),(R Z6230 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),Z7368,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3841⟩,⟨⟨(R u4 Z976 4),Z5566,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2212 u47 47),(R Z6533 u94 94),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2956 57),(R Z7620 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4413 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4716 u62 62),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5816 u62 62),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6929 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3417⟩,⟨⟨(R u4 Z347 4),(R Z5188 u62 62),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u65 Z1694 65),Z6022,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2681,(R Z7185 u47 47),Z2681,Z2681⟩,Z3707⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5378 u90 90) u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u102 Z1966 102),Z6302,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2871,(R (R Z7452 u64 64) u94 94),Z2871,Z2871⟩,Z3885⟩,⟨⟨(R u117 Z1067 117),(R Z5582 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R Z7679 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5072,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u92 (R u91 Z1374 91) 92),(R (R Z5835 u62 62) u124 124),(R u92 (R u91 Z1374 91) 92),(R u92 (R u91 Z1374 91) 92)⟩,⟨Z2500,(R Z6999 u94 94),Z2500,Z2500⟩,Z3498⟩,⟨⟨(R u1 Z389 1),(R Z5232 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1789,(R Z6090 u47 47),Z1789,Z1789⟩,⟨(R u53 Z2735 53),(R (R Z7256 u64 64) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3743⟩,⟨⟨Z758,(R Z5404 u90 90),Z758,Z758⟩,⟨Z2035,Z6366,Z2035,Z2035⟩,⟨Z2909,(R Z7482 u64 64),Z2909,Z2909⟩,(R Z4190 u90 90)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5735 u103 103) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6670 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3209 u94 94),(R (R Z7762 u64 64) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4662 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1178,(R Z5768 u106 106),Z1178,Z1178⟩,⟨(R u102 Z2376 102),(R Z6805 u64 64),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u96 Z3305 96),(R (R Z7795 u47 47) u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u65 Z212 65),(R Z5149 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R Z5860 u62 62) u124 124),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2602,(R Z7031 u47 47),Z2602,Z2602⟩,Z3591⟩,⟨⟨(R u4 Z551 4),Z5291,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1848 68),Z6178,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2781 117),(R Z7292 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3806⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5545 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R Z6454 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),(R Z7558 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4305 u62 62) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1217 96),(R Z5785 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2450 u79 79),Z6901,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3357,(R Z7836 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z304,(R Z5175 u124 124),Z304,Z304⟩,⟨(R u96 (R u92 Z1639 92) 96),Z5966,(R u96 (R u92 Z1639 92) 96),(R u96 (R u92 Z1639 92) 96)⟩,⟨Z2662,(R Z7151 u64 64),Z2662,Z2662⟩,Z3644⟩,⟨⟨(R u78 Z680 78),(R Z5334 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6246,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2819 53),(R Z7391 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3860⟩,⟨⟨(R u4 Z989 4),(R Z5570 u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2221,(R Z6550 u94 94),Z2221,Z2221⟩,⟨(R u57 Z3000 57),(R Z7626 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4418⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4724 u62 62) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1280 121),(R Z5821 u62 62),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2486,Z6940,Z2486,Z2486⟩,Z3424⟩,⟨⟨(R u68 Z361 68),(R Z5192 u62 62),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨Z2704,Z7196,Z2704,Z2704⟩,Z3721⟩,⟨⟨(R u15 Z708 15),(R (R Z5388 u62 62) u90 90),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u102 Z1971 102),Z6318,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2881 u64 64),Z7457,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4134⟩,⟨⟨Z1087,(R Z5586 u62 62),Z1087,Z1087⟩,⟨Z2254,Z6622,Z2254,Z2254⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7687 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5086 u62 62) u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1447,Z5839,Z1447,Z1447⟩,⟨Z2506,Z7004,Z2506,Z2506⟩,Z3530⟩,⟨⟨(R u65 Z424 65),(R Z5264 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1813 u103 103),Z6106,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2739 117),(R Z7262 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3760⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5409 u90 90) u124 124),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z2052 u38 38),Z6382,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2916 57),(R (R Z7487 u47 47) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4236⟩,⟨⟨Z1134,(R (R Z5741 u62 62) u103 103),Z1134,Z1134⟩,⟨(R Z2318 u47 47),(R Z6685 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7768 u64 64) u94 94),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,(R Z4616 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4667 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,(R (R Z5772 u62 62) u106 106),Z1182,Z1182⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z6847 u64 64) u94 94),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨Z3317,(R Z7811 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z5154 u106 106) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u15 Z1569 15),(R Z5864 u62 62),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2609,Z7047,Z2609,Z2609⟩,Z3596⟩,⟨⟨(R u4 Z564 4),(R Z5296 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1857 68),Z6202,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7304 u47 47),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3827⟩,⟨⟨(R Z941 u27 27),(R (R Z5549 u62 62) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2147,Z6470,Z2147,Z2147⟩,⟨(R u121 Z2944 121),(R Z7575 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4702 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1228 96),Z5792,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2454,Z6911,Z2454,Z2454⟩,⟨Z3375,(R Z7842 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z5179,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z5982,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2667,(R Z7166 u64 64),Z2667,Z2667⟩,Z3682⟩,⟨⟨(R u78 Z687 78),(R Z5339 u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u117 Z1917 117),Z6266,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2833 117),(R Z7408 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3866⟩,⟨⟨(R u53 Z1038 53),(R Z5574 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2233,(R Z6562 u94 94),Z2233,Z2233⟩,⟨(R u57 Z3011 57),(R (R Z7651 u64 64) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4532 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4728 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1305,(R Z5826 u62 62),Z1305,Z1305⟩,⟨Z2492,(R Z6945 u64 64),Z2492,Z2492⟩,Z3467⟩,⟨⟨(R u68 Z371 68),(R (R Z5206 u62 62) u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1736,Z6054,Z1736,Z1736⟩,⟨(R (R Z2717 u84 84) u124 124),(R Z7201 u64 64),(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩,Z3727⟩,⟨⟨(R u15 Z716 15),(R (R Z5395 u62 62) u90 90),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u102 Z1975 102),Z6330,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2899,(R Z7465 u47 47),Z2899,Z2899⟩,Z4168⟩,⟨⟨Z1093,(R (R (R Z5715 u62 62) u103 103) u106 106),Z1093,Z1093⟩,⟨Z2264,Z6638,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7738 u47 47) u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R (R Z4580 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5109,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1469,(R Z5845 u62 62),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7010,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3539⟩,⟨⟨(R u65 Z431 65),(R Z5269 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1817 u103 103),Z6122,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2743 117),Z7274,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3775⟩,⟨⟨(R u65 Z843 65),(R Z5414 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z2068 102),(R Z6398 u64 64),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z2922 57),(R Z7511 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4244 u124 124)⟩,⟨⟨Z1151,(R (R Z5748 u62 62) u103 103),Z1151,Z1151⟩,⟨Z2322,(R Z6698 u64 64),Z2322,Z2322⟩,⟨Z3245,(R Z7781 u64 64),Z3245,Z3245⟩,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4676,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1195,(R (R Z5776 u106 106) u124 124),Z1195,Z1195⟩,⟨(R u78 Z2390 78),(R Z6873 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3331,(R Z7824 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z5163 u62 62),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u96 Z1583 96),(R Z5868 u62 62),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2623,(R Z7085 u94 94),Z2623,Z2623⟩,Z3613⟩,⟨⟨(R u15 Z615 15),(R Z5304 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u68 Z1863 68),Z6218,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z7353 u94 94),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3833⟩,⟨⟨(R u91 Z958 91),Z5562,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2157,(R Z6489 u64 64),Z2157,Z2157⟩,⟨(R u57 Z2949 57),(R Z7602 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4406⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4712 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1244 57),(R Z5809 u62 62),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2472,(R Z6916 u64 64),Z2472,Z2472⟩,⟨Z3382,(R Z7849 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z340 4),Z5183,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6002,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2675,Z7173,Z2675,Z2675⟩,Z3690⟩,⟨⟨(R u78 Z696 78),(R (R Z5372 u90 90) u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u102 Z1962 102),Z6286,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2845 117),(R Z7433 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3881⟩,⟨⟨(R u117 Z1059 117),(R Z5578 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2238,Z6578,Z2238,Z2238⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7659 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R (R Z4546 u62 62) u103 103)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4732 u62 62),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u92 (R u91 Z1369 91) 92),(R Z5830 u62 62),(R u92 (R u91 Z1369 91) 92),(R u92 (R u91 Z1369 91) 92)⟩,⟨Z2496,(R Z6979 u47 47),Z2496,Z2496⟩,Z3489⟩,⟨⟨(R u68 Z378 68),Z5227,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1765,Z6074,Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R Z7237 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3737⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z5400 u90 90) u124 124),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z2001 u47 47),(R Z6346 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2905,Z7475,Z2905,Z2905⟩,(R Z4178 u124 124)⟩,⟨⟨Z1114,(R (R Z5730 u62 62) u103 103),Z1114,Z1114⟩,⟨Z2273,Z6654,Z2273,Z2273⟩,⟨Z3205,(R (R Z7753 u64 64) u94 94),Z3205,Z3205⟩,(R Z4588 u106 106)⟩⟩,⟨⟨⟨Z175,Z5114,Z175,Z175⟩,⟨Z1473,(R (R Z5850 u62 62) u124 124),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7019 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3547⟩,⟨⟨(R Z461 u14 14),(R (R Z5274 u106 106) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u4 Z1827 4),Z6142,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R Z7280 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3783⟩,⟨⟨Z877,(R Z5536 u103 103),Z877,Z877⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z7527 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4252⟩,⟨⟨Z1161,(R Z5755 u106 106),Z1161,Z1161⟩,⟨Z2342,(R Z6730 u64 64),Z2342,Z2342⟩,⟨Z3259,Z7785,Z3259,Z3259⟩,Z4649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4656,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1174,(R (R Z5765 u106 106) u124 124),Z1174,Z1174⟩,⟨Z2348,(R Z6790 u47 47),Z2348,Z2348⟩,⟨(R u96 Z3294 96),(R Z7790 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z5146 u62 62) u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1505,(R Z5857 u124 124),Z1505,Z1505⟩,⟨Z2585,(R Z7026 u64 64),Z2585,Z2585⟩,Z3568⟩,⟨⟨(R u91 Z535 91),Z5288,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u4 Z1836 4),(R Z6166 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),(R Z7289 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3791⟩,⟨⟨(R Z913 u84 84),(R Z5541 u103 103),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2121 121),Z6442,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),(R Z7538 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4688 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1210 96),(R (R Z5781 u62 62) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2439,Z6895,Z2439,Z2439⟩,⟨Z3352,(R (R Z7831 u47 47) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z281,Z5171,Z281,Z281⟩,⟨(R u91 Z1597 91),Z5954,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2658,(R (R Z7136 u64 64) u94 94),Z2658,Z2658⟩,Z3637⟩,⟨⟨(R u78 Z635 78),(R Z5311 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u53 Z1887 53),Z6234,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2810 53),(R Z7369 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3854⟩,⟨⟨(R u4 Z980 4),Z5567,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2215 u47 47),(R Z6538 u94 94),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2977 121),Z7621,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4414 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4718,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5817,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2481,(R Z6931 u64 64),Z2481,Z2481⟩,Z3418⟩,⟨⟨(R u4 Z351 4),Z5189,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u65 Z1698 65),(R Z6026 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,(R Z7187 u64 64),Z2683,Z2683⟩,Z3710⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R (R Z5379 u90 90) u106 106) u124 124),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u102 Z1967 102),(R Z6310 u94 94),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2875,Z7454,Z2875,Z2875⟩,Z3886⟩,⟨⟨(R u117 Z1069 117),Z5583,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2243,Z6606,Z2243,Z2243⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7681 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩,(R Z4559 u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5078 u90 90) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R Z5836 u124 124),(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,⟨Z2502,(R (R Z7000 u64 64) u94 94),Z2502,Z2502⟩,Z3500⟩,⟨⟨(R u1 Z392 1),(R Z5233 u62 62),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1793,Z6094,Z1793,Z1793⟩,⟨(R u53 Z2736 53),Z7259,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3756⟩,⟨⟨(R u15 Z765 15),(R (R Z5405 u90 90) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2038,Z6370,Z2038,Z2038⟩,⟨Z2910,(R Z7483 u47 47),Z2910,Z2910⟩,(R Z4212 u103 103)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5736 u62 62) u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6674,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3211,(R (R Z7763 u47 47) u94 94),Z3211,Z3211⟩,(R Z4610 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4664 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1179,(R Z5769 u106 106),Z1179,Z1179⟩,⟨Z2377,(R Z6815 u47 47),Z2377,Z2377⟩,⟨(R u96 Z3306 96),(R Z7796 u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u65 Z213 65),(R Z5150 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1553,(R Z5861 u124 124),Z1553,Z1553⟩,⟨Z2606,(R Z7033 u64 64),Z2606,Z2606⟩,Z3593⟩,⟨⟨(R u4 Z555 4),Z5292,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1851 68),Z6182,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7297 u94 94),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3809⟩,⟨⟨Z917,(R Z5546 u106 106),Z917,Z917⟩,⟨(R u121 Z2128 121),Z6457,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),(R Z7560 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4306 u62 62) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1222 96),(R (R (R Z5786 u62 62) u106 106) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6902,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3359,(R Z7837 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R Z328 u79 79),(R Z5176 u62 62),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1640 96),Z5970,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2663,(R Z7162 u64 64),Z2663,Z2663⟩,Z3649⟩,⟨⟨(R u78 Z682 78),(R Z5336 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6254 u94 94),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2820 53),(R Z7392 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3861⟩,⟨⟨Z1023,Z5571,Z1023,Z1023⟩,⟨Z2222,(R Z6554 u94 94),Z2222,Z2222⟩,⟨(R u57 Z3001 57),(R Z7632 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4516 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4725 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1293,Z5822,Z1293,Z1293⟩,⟨Z2487,Z6941,Z2487,Z2487⟩,Z3430⟩,⟨⟨(R u68 Z365 68),(R (R Z5198 u90 90) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1726,Z6042,Z1726,Z1726⟩,⟨(R (R Z2714 u84 84) u124 124),Z7197,(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,Z3722⟩,⟨⟨(R u15 Z710 15),(R Z5390 u90 90),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u102 Z1972 102),Z6322,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2883 u64 64),(R Z7458 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4150 u106 106)⟩,⟨⟨Z1088,(R (R Z5708 u103 103) u106 106),Z1088,Z1088⟩,⟨Z2255,(R Z6626 u64 64),Z2255,Z2255⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7733 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5087 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1450,(R Z5840 u124 124),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7005,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩,⟨⟨(R u65 Z427 65),(R (R Z5265 u103 103) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1814 u103 103),Z6110,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2740 117),(R Z7264 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3761⟩,⟨⟨(R u96 Z804 96),(R (R Z5410 u62 62) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z2053 u38 38),Z6386,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2918 57),(R Z7488 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4238⟩,⟨⟨Z1135,(R Z5742 u103 103),Z1135,Z1135⟩,⟨(R Z2319 u47 47),(R Z6686 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7773 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4668 u62 62),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1185,(R Z5773 u106 106),Z1185,Z1185⟩,⟨(R u78 Z2384 78),Z6851,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3319,(R Z7812 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z228,(R (R Z5155 u62 62) u106 106),Z228,Z228⟩,⟨(R u15 Z1573 15),Z5865,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2610,Z7075,Z2610,Z2610⟩,Z3598⟩,⟨⟨Z599,Z5297,Z599,Z599⟩,⟨(R u68 Z1859 68),Z6206,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),(R Z7306 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3828⟩,⟨⟨(R Z942 u27 27),(R Z5550 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2149,Z6474,Z2149,Z2149⟩,⟨(R u121 Z2945 121),(R Z7577 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4704 u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1231 u84 84),(R Z5794 u62 62),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2465,Z6912,Z2465,Z2465⟩,⟨Z3376,(R Z7843 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z334,(R Z5180 u124 124),Z334,Z334⟩,⟨(R u96 (R u92 Z1650 92) 96),(R Z5990 u94 94),(R u96 (R u92 Z1650 92) 96),(R u96 (R u92 Z1650 92) 96)⟩,⟨Z2668,(R Z7167 u47 47),Z2668,Z2668⟩,Z3683⟩,⟨⟨(R u78 Z689 78),(R (R Z5367 u90 90) u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u102 Z1954 102),Z6270,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2834 117),(R Z7420 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3868⟩,⟨⟨(R u117 Z1053 117),(R Z5575 u62 62),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2234,(R (R Z6566 u64 64) u94 94),Z2234,Z2234⟩,⟨(R u57 Z3013 57),Z7654,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4536 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4729 u62 62),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1310 u28 28),Z5827,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2493,Z6957,Z2493,Z2493⟩,Z3470⟩,⟨⟨(R u68 Z372 68),(R Z5207 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u102 Z1744 102),(R Z6062 u94 94),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2718 u84 84) u124 124),(R Z7212 u47 47),(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,Z3729⟩,⟨⟨(R u15 Z717 15),(R Z5396 u90 90),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u102 Z1976 102),Z6334,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2902,Z7470,Z2902,Z2902⟩,Z4172⟩,⟨⟨Z1098,(R (R Z5722 u103 103) u124 124),Z1098,Z1098⟩,⟨Z2266,(R Z6642 u47 47),Z2266,Z2266⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7739 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R (R Z4582 u62 62) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5111,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1470,Z5846,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7015 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3540⟩,⟨⟨Z436,(R Z5270 u106 106),Z436,Z436⟩,⟨Z1818,(R Z6130 u94 94),Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z7275 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3776⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5415 u62 62) u90 90) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z2070 102),Z6402,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2926 57),(R Z7522 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4246 u62 62)⟩,⟨⟨Z1153,(R (R (R Z5750 u62 62) u103 103) u124 124),Z1153,Z1153⟩,⟨Z2325,(R Z6702 u47 47),Z2325,Z2325⟩,⟨Z3247,Z7782,Z3247,Z3247⟩,(R Z4642 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4678,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1198,(R (R Z5777 u62 62) u106 106),Z1198,Z1198⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z6875 u47 47),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨Z3337,(R Z7826 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z262 78),Z5166,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5869 u62 62) u124 124),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2634,Z7086,Z2634,Z2634⟩,Z3620⟩,⟨⟨(R u78 Z631 78),(R Z5307 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u68 Z1864 68),(R Z6222 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,(R (R Z7361 u64 64) u94 94),Z2806,Z2806⟩,Z3835⟩,⟨⟨(R u91 Z961 91),(R Z5563 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2189,(R Z6490 u64 64),Z2189,Z2189⟩,⟨(R u57 Z2950 57),(R Z7604 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4408⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4713 u62 62),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1245 57),(R Z5811 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6917,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3412,(R (R Z7850 u47 47) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z341 4),(R Z5184 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u1 Z1663 1),Z6006,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R Z7178 u94 94),Z2677,Z2677⟩,Z3691⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5374 u90 90) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u102 Z1963 102),(R Z6290 u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2847 117),(R Z7444 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3882⟩,⟨⟨(R u117 Z1062 117),(R Z5579 u62 62),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2239,Z6581,Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R Z7666 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4548 u62 62) u103 103)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z5067,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u92 (R u91 Z1370 91) 92),(R Z5832 u124 124),(R u92 (R u91 Z1370 91) 92),(R u92 (R u91 Z1370 91) 92)⟩,⟨Z2497,(R Z6981 u64 64),Z2497,Z2497⟩,Z3491⟩,⟨⟨(R u68 Z379 68),Z5228,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1773,Z6078,Z1773,Z1773⟩,⟨(R u53 Z2729 53),(R Z7248 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3738⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z5401 u62 62) u90 90),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R Z2002 u47 47),Z6350,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2906,(R Z7476 u47 47),Z2906,Z2906⟩,(R Z4182 u62 62)⟩,⟨⟨(R Z1123 u94 94),(R Z5732 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6658,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3206 u94 94),(R (R Z7758 u64 64) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩,Z4596⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5138 u103 103) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1495 u94 94),(R Z5851 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2560,(R Z7021 u64 64),Z2560,Z2560⟩,Z3548⟩,⟨⟨(R Z462 u14 14),(R (R Z5275 u62 62) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u4 Z1828 4),Z6146,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),(R Z7282 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3784⟩,⟨⟨Z879,(R Z5537 u103 103),Z879,Z879⟩,⟨(R u57 Z2086 57),Z6422,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),(R (R Z7530 u64 64) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4258 u90 90)⟩,⟨⟨Z1163,(R (R Z5759 u62 62) u106 106),Z1163,Z1163⟩,⟨Z2344,Z6736,Z2344,Z2344⟩,⟨Z3260,(R Z7786 u64 64),Z3260,Z3260⟩,Z4650⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4657,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1176,(R (R Z5766 u62 62) u106 106),Z1176,Z1176⟩,⟨Z2349,Z6797,Z2349,Z2349⟩,⟨(R u96 Z3299 96),(R Z7791 u47 47),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u65 Z202 65),(R Z5147 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5858 u62 62),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2600,(R Z7028 u47 47),Z2600,Z2600⟩,Z3570⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5289 u124 124),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u4 Z1837 4),Z6170,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2760 53),(R Z7290 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3801⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5543 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2123 121),(R Z6446 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z7552,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4302 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1212,(R (R Z5783 u106 106) u124 124),Z1212,Z1212⟩,⟨(R Z2448 u103 103),Z6899,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3353,(R Z7832 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z289 15),Z5172,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5958,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2660,(R Z7142 u47 47),Z2660,Z2660⟩,Z3641⟩,⟨⟨(R Z651 u79 79),(R Z5312 u62 62),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u53 Z1888 53),Z6238,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2817 53),(R Z7389 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3858⟩,⟨⟨(R u4 Z982 4),Z5568,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2219,(R Z6542 u94 94),Z2219,Z2219⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R Z7622 u64 64),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,(R Z4415 u62 62)⟩⟩,⟨⟨⟨Z88,Z4720,Z88,Z88⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5819,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2483,(R Z6936 u94 94),Z2483,Z2483⟩,Z3420⟩,⟨⟨(R u4 Z352 4),(R (R Z5190 u62 62) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1700 65),Z6030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2684,(R Z7192 u94 94),Z2684,Z2684⟩,Z3718⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5380 u62 62) u90 90) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u102 Z1968 102),Z6313,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2878,Z7455,Z2878,Z2878⟩,Z4122⟩,⟨⟨Z1070,(R (R Z5584 u62 62) u124 124),Z1070,Z1070⟩,⟨Z2245,Z6610,Z2245,Z2245⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7684 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩,(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5082 u90 90),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u92 (R u91 Z1377 91) 92),(R Z5837 u62 62),(R u92 (R u91 Z1377 91) 92),(R u92 (R u91 Z1377 91) 92)⟩,⟨Z2503,Z7002,Z2503,Z2503⟩,Z3505⟩,⟨⟨(R u65 Z415 65),Z5234,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1799,(R Z6098 u64 64),Z1799,Z1799⟩,⟨(R u117 Z2737 117),Z7260,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3758⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5406 u62 62) u90 90),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z2047,Z6374,Z2047,Z2047⟩,⟨Z2911,(R Z7485 u64 64),Z2911,Z2911⟩,Z4228⟩,⟨⟨(R Z1128 u94 94),(R Z5737 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2295,(R Z6678 u47 47),Z2295,Z2295⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7765 u64 64) u94 94),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,(R Z4612 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4665 u62 62),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1180,(R Z5770 u106 106),Z1180,Z1180⟩,⟨(R u78 Z2378 78),(R Z6828 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u96 Z3310 96),(R Z7809 u47 47),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R u65 Z214 65),(R Z5151 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u15 Z1567 15),(R Z5862 u62 62),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2607,(R (R Z7035 u47 47) u64 64),Z2607,Z2607⟩,Z3594⟩,⟨⟨(R u4 Z557 4),Z5294,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1853 68),Z6186,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2783 117),Z7298,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3823⟩,⟨⟨Z930,(R Z5547 u106 106),Z930,Z930⟩,⟨Z2138,Z6462,Z2138,Z2138⟩,⟨(R u121 Z2942 121),(R Z7561 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4308 u62 62) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4698 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1223 96),(R (R Z5787 u106 106) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6907 u94 94),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3372,(R Z7839 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5177,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1641 96),Z5974,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2665,(R Z7164 u47 47),Z2665,Z2665⟩,Z3651⟩,⟨⟨(R u78 Z683 78),(R (R Z5337 u90 90) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6260,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2821 53),(R (R Z7396 u47 47) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3862⟩,⟨⟨(R u53 Z1027 53),Z5572,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2224,(R (R Z6558 u47 47) u94 94),Z2224,Z2224⟩,⟨(R u57 Z3002 57),(R Z7644 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4726 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1294,Z5823,Z1294,Z1294⟩,⟨Z2488,Z6942,Z2488,Z2488⟩,Z3462⟩,⟨⟨(R u68 Z366 68),(R Z5202 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1734 u38 38),Z6046,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2715 u84 84),Z7198,(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3725⟩,⟨⟨(R u15 Z711 15),(R Z5392 u90 90),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u102 Z1973 102),Z6326,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2884 u64 64),(R Z7460 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4166⟩,⟨⟨Z1090,(R (R Z5713 u103 103) u106 106),Z1090,Z1090⟩,⟨Z2258,Z6630,Z2258,Z2258⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7735 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5104 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1453,Z5842,Z1453,Z1453⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7006 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3534⟩,⟨⟨(R u65 Z428 65),(R (R Z5266 u62 62) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1815,Z6114,Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z7266,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3762⟩,⟨⟨(R u1 Z814 1),(R (R Z5412 u90 90) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2056 u38 38),(R Z6390 u47 47),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z2920 57),Z7503,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4240⟩,⟨⟨Z1137,(R (R Z5745 u62 62) u103 103),Z1137,Z1137⟩,⟨Z2320,(R Z6690 u47 47),Z2320,Z2320⟩,⟨(R Z3237 u47 47),Z7778,(R Z3237 u47 47),(R Z3237 u47 47)⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1186,(R Z5774 u106 106),Z1186,Z1186⟩,⟨(R u102 Z2388 102),(R Z6853 u47 47),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3321,(R Z7814 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z249 u14 14),(R Z5156 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5866 u62 62) u124 124),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2611,Z7076,Z2611,Z2611⟩,Z3601⟩,⟨⟨(R u15 Z611 15),(R Z5301 u62 62),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u68 Z1860 68),Z6210,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7329 u47 47),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3829⟩,⟨⟨(R u91 Z954 91),(R Z5557 u62 62),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2151,Z6478,Z2151,Z2151⟩,⟨Z2946,(R (R Z7594 u47 47) u94 94),Z2946,Z2946⟩,Z4395⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4708,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1235,(R Z5800 u62 62),Z1235,Z1235⟩,⟨Z2467,Z6913,Z2467,Z2467⟩,⟨Z3378,(R Z7845 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z335 4),(R Z5181 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u92 Z1651 92) 96),Z5994,(R u96 (R u92 Z1651 92) 96),(R u96 (R u92 Z1651 92) 96)⟩,⟨Z2670,(R Z7169 u64 64),Z2670,Z2670⟩,Z3684⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5370 u90 90) u103 103) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u102 Z1959 102),Z6274,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u117 Z2836 117),Z7425,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3875⟩,⟨⟨(R u117 Z1056 117),Z5576,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2236,(R (R Z6568 u64 64) u94 94),Z2236,Z2236⟩,⟨(R u121 Z3036 121),Z7655,(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4540 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4730 u62 62),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1313,Z5828,Z1313,Z1313⟩,⟨Z2494,(R Z6958 u64 64),Z2494,Z2494⟩,Z3471⟩,⟨⟨(R u68 Z373 68),(R Z5224 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u102 Z1750 102),Z6065,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2725 53),(R Z7224 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3733⟩,⟨⟨(R u15 Z719 15),(R Z5397 u90 90),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1984,(R Z6338 u47 47),Z1984,Z1984⟩,⟨Z2903,(R Z7471 u47 47),Z2903,Z2903⟩,Z4174⟩,⟨⟨Z1099,(R Z5728 u103 103),Z1099,Z1099⟩,⟨Z2267,Z6646,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7740 u64 64) u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R (R Z4584 u62 62) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5112 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1471,(R Z5848 u62 62),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7016,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3543⟩,⟨⟨Z440,(R Z5271 u106 106),Z440,Z440⟩,⟨(R u4 Z1822 4),Z6133,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R Z7277 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3778⟩,⟨⟨(R u65 Z849 65),(R (R Z5416 u90 90) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z2072 102),Z6413,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2927 57),(R Z7523 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4248 u62 62)⟩,⟨⟨Z1155,(R (R Z5751 u103 103) u124 124),Z1155,Z1155⟩,⟨Z2334,(R (R Z6706 u47 47) u64 64),Z2334,Z2334⟩,⟨Z3257,Z7783,Z3257,Z3257⟩,(R Z4644 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1203 u32 32),(R Z5778 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2428,(R Z6877 u64 64),Z2428,Z2428⟩,⟨Z3339,(R Z7827 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z5167,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5870 u124 124),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2635,(R Z7108 u94 94),Z2635,Z2635⟩,Z3632⟩,⟨⟨(R u78 Z632 78),(R Z5308 u62 62),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1865,(R Z6224 u47 47),Z1865,Z1865⟩,⟨(R u53 Z2807 53),Z7365,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3837⟩,⟨⟨(R Z966 u84 84),(R Z5564 u62 62),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2198,(R Z6491 u64 64),Z2198,Z2198⟩,⟨(R u57 Z2954 57),(R Z7615 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4714 u62 62),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1253 57),(R Z5812 u62 62),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6923,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3413,(R (R Z7852 u47 47) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z345 4),(R Z5185 u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u1 Z1668 1),Z6010,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2678,Z7179,Z2678,Z2678⟩,Z3692⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5375 u90 90) u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u102 Z1964 102),Z6294,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2859,(R Z7447 u94 94),Z2859,Z2859⟩,Z3883⟩,⟨⟨(R u117 Z1064 117),Z5580,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2240,Z6582,Z2240,Z2240⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7672 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4551 u103 103)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5070 u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u92 (R u91 Z1372 91) 92),(R Z5833 u62 62),(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,⟨Z2498,(R Z6992 u94 94),Z2498,Z2498⟩,Z3493⟩,⟨⟨Z384,Z5229,Z384,Z384⟩,⟨Z1782,Z6082,Z1782,Z1782⟩,⟨(R u53 Z2731 53),(R Z7251 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3739⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z5402 u90 90),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R Z2003 u47 47),Z6354,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2907,(R Z7478 u64 64),Z2907,Z2907⟩,(R Z4184 u62 62)⟩,⟨⟨(R Z1124 u94 94),(R Z5733 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6662 u47 47),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3207 u94 94),(R (R Z7760 u47 47) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩,Z4600⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5140 u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1496 u94 94),(R Z5852 u62 62),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2576,Z7023,Z2576,Z2576⟩,Z3550⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5276 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u4 Z1831 4),Z6150,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7284 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3786⟩,⟨⟨Z882,(R Z5538 u103 103),Z882,Z882⟩,⟨(R u57 Z2089 57),Z6426,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2932 121),Z7534,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z1165,(R Z5761 u106 106),Z1165,Z1165⟩,⟨Z2345,(R Z6738 u94 94),Z2345,Z2345⟩,⟨Z3261,Z7787,Z3261,Z3261⟩,Z4651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4659,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1177,(R Z5767 u106 106),Z1177,Z1177⟩,⟨(R (R (R Z2372 u14 14) u38 38) u62 62),Z6798,(R (R (R Z2372 u14 14) u38 38) u62 62),(R (R (R Z2372 u14 14) u38 38) u62 62)⟩,⟨(R u96 Z3300 96),(R Z7793 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u65 Z206 65),(R Z5148 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z5859,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨Z2601,(R Z7030 u64 64),Z2601,Z2601⟩,Z3589⟩,⟨⟨(R u4 Z548 4),(R Z5290 u62 62),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1838 4),Z6174,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2780 117),(R (R Z7291 u47 47) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3803⟩,⟨⟨(R Z915 u90 90),(R Z5544 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2125 121),(R Z6453 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z7557,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4304 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1216 96),(R (R Z5784 u62 62) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6900 u64 64),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3355,(R Z7834 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z301 15),Z5174,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5962,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2661,(R Z7144 u64 64),Z2661,Z2661⟩,Z3642⟩,⟨⟨(R u78 Z679 78),(R (R Z5330 u90 90) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u53 Z1891 53),Z6242,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2818 53),Z7390,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3859⟩,⟨⟨(R u4 Z986 4),(R Z5569 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2220,(R Z6546 u94 94),Z2220,Z2220⟩,⟨Z2999,(R Z7624 u47 47),Z2999,Z2999⟩,(R Z4416 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4722 u62 62) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1279 121),(R Z5820 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2485,Z6937,Z2485,Z2485⟩,Z3422⟩,⟨⟨(R u4 Z353 4),(R Z5191 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1706,Z6034,Z1706,Z1706⟩,⟨Z2693,Z7193,Z2693,Z2693⟩,Z3719⟩,⟨⟨(R u15 Z707 15),(R (R Z5381 u90 90) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u102 Z1970 102),Z6314,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2880 u64 64),Z7456,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4126 u90 90)⟩,⟨⟨Z1076,(R Z5585 u124 124),Z1076,Z1076⟩,⟨Z2248,(R Z6618 u47 47),Z2248,Z2248⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7686 u47 47) u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩,(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5085 u90 90) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u91 Z1393 91),Z5838,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2504,Z7003,Z2504,Z2504⟩,Z3527⟩,⟨⟨(R u65 Z418 65),(R Z5263 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1805,Z6102,Z1805,Z1805⟩,⟨(R u117 Z2738 117),Z7261,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3759⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5407 u90 90),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z2050,Z6378,Z2050,Z2050⟩,⟨(R u57 Z2914 57),(R Z7486 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4230⟩,⟨⟨Z1129,(R (R Z5740 u103 103) u124 124),Z1129,Z1129⟩,⟨(R Z2316 u47 47),Z6682,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3233 u64 64),(R (R (R Z7767 u47 47) u64 64) u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4614 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4666 u62 62),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1181,(R (R Z5771 u106 106) u124 124),Z1181,Z1181⟩,⟨(R u102 Z2382 102),(R Z6843 u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3311 u124 124),Z7810,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u65 Z218 65),(R Z5153 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1568,(R Z5863 u124 124),Z1568,Z1568⟩,⟨Z2608,(R Z7036 u64 64),Z2608,Z2608⟩,Z3595⟩,⟨⟨(R u4 Z561 4),(R Z5295 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1854 68),(R Z6194 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),Z7302,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3826⟩,⟨⟨(R Z938 u27 27),(R (R Z5548 u106 106) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2145,Z6466,Z2145,Z2145⟩,⟨(R u121 Z2943 121),(R (R Z7565 u47 47) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4700 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1224,(R (R Z5788 u62 62) u106 106),Z1224,Z1224⟩,⟨(R (R Z2453 u79 79) u103 103),Z6908,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3373,(R (R Z7841 u47 47) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z5178,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1642 96),Z5978,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2666,Z7165,Z2666,Z2666⟩,Z3680⟩,⟨⟨(R u78 Z685 78),(R (R Z5338 u62 62) u90 90),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u117 Z1914 117),Z6262,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2822 53),Z7402,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3863⟩,⟨⟨(R u53 Z1032 53),Z5573,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2228,(R Z6561 u94 94),Z2228,Z2228⟩,⟨(R u57 Z3010 57),(R Z7647 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4528 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4727 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1296,(R Z5825 u124 124),Z1296,Z1296⟩,⟨Z2489,(R Z6943 u47 47),Z2489,Z2489⟩,Z3465⟩,⟨⟨(R u68 Z367 68),(R (R Z5205 u90 90) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1735 u38 38),Z6050,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z7199 u47 47),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,Z3726⟩,⟨⟨(R u15 Z713 15),(R (R Z5394 u90 90) u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u102 Z1974 102),Z6329,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2893,Z7462,Z2893,Z2893⟩,Z4167⟩,⟨⟨Z1091,(R (R (R Z5714 u103 103) u106 106) u124 124),Z1091,Z1091⟩,⟨Z2261,Z6634,Z2261,Z2261⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7736 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4578 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5105 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1459,Z5843,Z1459,Z1459⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3538⟩,⟨⟨(R u65 Z430 65),(R Z5268 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1816 u103 103),Z6118,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2742 117),(R Z7269 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3763⟩,⟨⟨(R u65 Z840 65),(R (R Z5413 u62 62) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z2067 102),Z6394,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z2921 57),Z7510,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4242 u124 124)⟩,⟨⟨Z1146,(R (R Z5747 u103 103) u124 124),Z1146,Z1146⟩,⟨(R Z2321 u47 47),Z6694,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3243,(R Z7779 u47 47),Z3243,Z3243⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4674,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1192,(R Z5775 u106 106),Z1192,Z1192⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z6855 u64 64),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨Z3325,(R (R Z7816 u47 47) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z5162 u124 124),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u96 Z1581 96),(R Z5867 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2613,(R Z7079 u47 47),Z2613,Z2613⟩,Z3603⟩,⟨⟨(R u15 Z613 15),Z5302,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u68 Z1862 68),Z6214,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),(R Z7342 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3830⟩,⟨⟨Z956,Z5560,Z956,Z956⟩,⟨Z2154,Z6486,Z2154,Z2154⟩,⟨(R u57 Z2948 57),(R (R Z7596 u64 64) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4398⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4710 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1242 57),Z5801,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2469,(R Z6914 u47 47),Z2469,Z2469⟩,⟨Z3380,(R (R Z7847 u47 47) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z339 4),Z5182,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1652 96),Z5998,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2671,(R (R Z7171 u47 47) u64 64),Z2671,Z2671⟩,Z3686⟩,⟨⟨(R u78 Z693 78),(R (R (R Z5371 u62 62) u90 90) u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u102 Z1961 102),Z6278,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2843 117),(R Z7431 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3880⟩,⟨⟨(R u117 Z1058 117),Z5577,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2237,Z6570,Z2237,Z2237⟩,⟨(R u121 Z3037 121),(R Z7657 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4544 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4731 u62 62),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u92 (R u91 Z1368 91) 92),(R Z5829 u124 124),(R u92 (R u91 Z1368 91) 92),(R u92 (R u91 Z1368 91) 92)⟩,⟨Z2495,(R Z6970 u64 64),Z2495,Z2495⟩,Z3472⟩,⟨⟨(R u68 Z377 68),(R Z5225 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1762 u106 106),Z6070,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2726 53),(R Z7235 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3735⟩,⟨⟨(R u15 Z722 15),(R Z5399 u90 90),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1998 u47 47),Z6342,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2904,(R Z7473 u64 64),Z2904,Z2904⟩,Z4175⟩,⟨⟨Z1101,(R (R Z5729 u103 103) u124 124),Z1101,Z1101⟩,⟨Z2268,(R Z6650 u64 64),Z2268,Z2268⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7747 u64 64) u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),(R Z5113 u62 62),(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨Z1472,Z5849,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7017,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3546⟩,⟨⟨Z456,(R Z5273 u106 106),Z456,Z456⟩,⟨(R u4 Z1825 4),Z6138,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z7279,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3780⟩,⟨⟨Z864,(R (R Z5417 u62 62) u90 90),Z864,Z864⟩,⟨(R Z2081 u103 103),Z6414,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2928 57),(R Z7526 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4250⟩,⟨⟨Z1158,(R (R Z5752 u62 62) u103 103),Z1158,Z1158⟩,⟨Z2336,(R Z6710 u64 64),Z2336,Z2336⟩,⟨Z3258,(R Z7784 u47 47),Z3258,Z3258⟩,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4682 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1207 u32 32),(R Z5779 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2430,(R (R Z6882 u47 47) u64 64),Z2430,Z2430⟩,⟨Z3341,(R Z7829 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z5169 u124 124),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u96 Z1588 96),(R Z5871 u62 62),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2639,(R Z7117 u64 64),Z2639,Z2639⟩,Z3633⟩,⟨⟨(R u78 Z633 78),Z5309,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1871,Z6226,Z1871,Z1871⟩,⟨(R u53 Z2808 53),(R Z7367 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3840⟩,⟨⟨(R u4 Z973 4),Z5565,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2210 u47 47),(R Z6492 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2955 57),(R Z7617 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4715 u62 62),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1254 57),(R (R Z5814 u62 62) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6927,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3415⟩,⟨⟨(R u4 Z346 4),(R Z5187 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u65 Z1689 65),(R Z6018 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,Z7183,Z2679,Z2679⟩,Z3696⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5376 u90 90) u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u102 Z1965 102),Z6298,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2865,(R (R Z7450 u47 47) u94 94),Z2865,Z2865⟩,Z3884⟩,⟨⟨(R u117 Z1065 117),(R Z5581 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2241,Z6594,Z2241,Z2241⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7677 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5071 u62 62),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z5834,(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨Z2499,(R (R Z6998 u47 47) u94 94),Z2499,Z2499⟩,Z3495⟩,⟨⟨Z387,Z5231,Z387,Z387⟩,⟨Z1787,Z6086,Z1787,Z1787⟩,⟨(R u53 Z2732 53),(R (R Z7254 u47 47) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3741⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5403 u90 90),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z2030,(R Z6362 u94 94),Z2030,Z2030⟩,⟨Z2908,(R Z7480 u47 47),Z2908,Z2908⟩,Z4186⟩,⟨⟨Z1125,(R Z5734 u103 103),Z1125,Z1125⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6666,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R Z3208 u94 94),(R Z7761 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩,Z4604⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5144 u103 103),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1497 u94 94),(R Z5855 u62 62),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2581,(R Z7024 u47 47),Z2581,Z2581⟩,Z3563⟩,⟨⟨Z493,(R Z5282 u124 124),Z493,Z493⟩,⟨(R u4 Z1833 4),Z6154,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),(R Z7286 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3787⟩,⟨⟨Z885,(R (R Z5539 u103 103) u124 124),Z885,Z885⟩,⟨(R u57 Z2095 57),Z6430,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),(R Z7536 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z1167,(R Z5762 u106 106),Z1167,Z1167⟩,⟨Z2346,(R Z6761 u47 47),Z2346,Z2346⟩,⟨Z3263,(R Z7788 u47 47),Z3263,Z3263⟩,Z4652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24365 ok24365)
