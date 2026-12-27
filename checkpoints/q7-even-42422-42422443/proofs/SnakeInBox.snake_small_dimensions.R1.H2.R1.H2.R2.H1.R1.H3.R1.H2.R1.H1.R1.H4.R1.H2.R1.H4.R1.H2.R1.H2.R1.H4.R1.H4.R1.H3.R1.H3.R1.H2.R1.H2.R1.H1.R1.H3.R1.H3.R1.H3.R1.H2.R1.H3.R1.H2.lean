import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s29092 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618266629) (lf 90117) (lf 90117)) (node (lf 3825606697) (lf 9371927874227233570870) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1022425980218163268) (lf 15638143177) (lf 15638143177)) (node (lf 1007735) (lf 7969930285327948841008) (lf 1007735) (lf 1007735))) (node (node (lf 1812062219) (lf 918836587625283642) (lf 1812062219) (lf 1812062219)) (node (lf 1369121227708629008) (lf 9371972923417646891086) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027448525) (lf 990910674673270796) (lf 14027448525) (lf 14027448525)) (node (lf 9445872513900345000124) (lf 8560181070686570725444) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10182836929063844724740) (lf 1135032459483644004) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 1022413882368851988) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 120958896750614) (lf 1827023) (lf 1827023)) (lf 3424547)) (node (node (lf 12819062935) (lf 9371981911925203976236) (lf 12819062935) (lf 12819062935)) (node (lf 17114325179) (lf 1022424878693253158) (lf 17114325179) (lf 17114325179)) (node (lf 13282128667113555558440) (lf 122060555403296) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473749))) (node (node (node (lf 1597587) (lf 1035922481355735084) (lf 1597587) (lf 1597587)) (node (lf 3959775267) (lf 9298077849736501100602) (lf 3959775267) (lf 3959775267)) (node (lf 14698504331) (lf 1044959922079203408) (lf 14698504331) (lf 14698504331)) (node (lf 1859795) (lf 990896383974686776) (lf 1859795) (lf 1859795))) (node (node (lf 11610988683) (lf 927853682350473292) (lf 11610988683) (lf 11610988683)) (node (lf 12148170899) (lf 1035953266674679908) (lf 12148170899) (lf 12148170899)) (node (lf 186922882859028) (lf 855787292823371790) (lf 186922882859028) (lf 186922882859028)) (node (lf 17249067261) (lf 1153049061915164752) (lf 17249067261) (lf 17249067261))) (node (node (lf 5972893717) (lf 138546787581959) (lf 5972893717) (lf 5972893717)) (node (lf 31339772813353) (lf 124807187447830) (lf 31339772813353) (lf 31339772813353)) (node (lf 122060556402896) (lf 1153018271965249562) (lf 122060556402896) (lf 122060556402896)) (lf 3244337)) (node (node (lf 1335331) (lf 837768494790950964) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1022435874480783408) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 8191237164420267802660) (lf 909355) (lf 909355)) (lf 3375461))) (node (node (node (lf 581639) (lf 981883680853491719) (lf 581639) (lf 581639)) (node (lf 11068532857727317475340) (lf 9371972912422530613306) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 792710503452639244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974951) (lf 882809993186279486) (lf 974951) (lf 974951))) (node (node (lf 3288473615) (lf 981897977390645326) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740181) (lf 1022407284762116108) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564262040) (lf 8191093040436098662420) (lf 14564262040) (lf 14564262040)) (lf 3293449)) (node (node (lf 1270064576834265106) (lf 7600878308063751618604) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638576115739) (lf 124809334964250) (lf 34638576115739) (lf 34638576115739)) (node (lf 59930430971941) (lf 103365233393696) (lf 59930430971941) (lf 59930430971941)) (lf 3473723)) (node (node (lf 88255274378863047984037892) (lf 981883682867068980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878448541828) (lf 120958628094008) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8389501029) (lf 120958896881702) (lf 8389501029) (lf 8389501029)) (lf 3539307))) (node (node (node (lf 1646727) (lf 927841587856785462) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488437388) (lf 1026932873280389196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945543) (lf 7969786150348663422988) (lf 122609573945543) (lf 122609573945543)) (node (lf 1007675) (lf 999917877149286488) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 119855693889626) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1022407284896333838) (lf 1499191) (lf 1499191)) (node (lf 139103053766861) (lf 990906277163565076) (lf 139103053766861) (lf 139103053766861)) (lf 3277077)) (node (node (lf 12684845205) (lf 9298077842039919706156) (lf 12684845205) (lf 12684845205)) (node (lf 139100906021037) (lf 127558583386144) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798918) (lf 107764756545568) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439)) (node (node (lf 10847144912192706764806) (lf 9297996782744185028662) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7047028807) (lf 14765490275) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 999902483181191216) (lf 8523735143) (lf 8523735143)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 9371972910223507357750) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 1022439174357893188) (lf 6107537483) (lf 6107537483)) (node (lf 1666398940256026674) (lf 8191327243009885143088) (lf 1666398940256026674) (lf 1666398940256026674))) (node (node (lf 10403029131) (lf 1026922978548154426) (lf 10403029131) (lf 10403029131)) (node (lf 1450129) (lf 1144027563506466894) (lf 1450129) (lf 1450129)) (node (lf 14027432137) (lf 1153003977508569102) (lf 14027432137) (lf 14027432137)) (node (lf 69826438225983) (lf 999920076709412932) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 1144039658738401380) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 124807187431444) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587343) (lf 1153030366324899862) (lf 17114587343) (lf 17114587343)) (lf 3309861)) (node (node (lf 14966841499) (lf 7527091336166825705524) (lf 14966841499) (lf 14966841499)) (node (lf 2089151) (lf 1044959919260631078) (lf 2089151) (lf 2089151)) (node (lf 15638257865) (lf 1153012775078117412) (lf 15638257865) (lf 15638257865)) (lf 3408215))) (node (node (node (lf 106501) (lf 1135001673023848492) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 8486430117691059191866) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 1044959922616074328) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980549861) (lf 1153029269094957112) (lf 16980549861) (lf 16980549861))) (node (node (lf 13758734477) (lf 1026932874152804428) (lf 13758734477) (lf 13758734477)) (node (lf 12550824099) (lf 9372081021903331885156) (lf 12550824099) (lf 12550824099)) (node (lf 6376071191) (lf 1153040261392826382) (lf 6376071191) (lf 6376071191)) (lf 3195139)) (node (node (lf 10268893333) (lf 139646433427463) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 124809334931478) (lf 8120639529) (lf 8120639529)) (node (lf 140752254075088) (lf 120958896783386) (lf 140752254075088) (lf 140752254075088)) (lf 3309875)) (node (node (lf 87650737709102135901454371) (lf 8412634130898297126964) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161633475) (lf 140749300326448) (lf 14161633475) (lf 14161633475)) (node (lf 614443) (lf 990906278237306916) (lf 614443) (lf 614443)) (lf 3506533))) (node (node (node (lf 1630343) (lf 1035926879268028468) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 1135009369001230394) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 120955674558476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783927) (lf 120959031279678) (lf 17114783927) (lf 17114783927))) (node (node (lf 5435957261) (lf 1035941172919189582) (lf 5435957261) (lf 5435957261)) (node (lf 134702859493557) (lf 828739303894351884) (lf 134702859493557) (lf 134702859493557)) (node (lf 12765696389844702937114) (lf 7969786154746709934100) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244301)) (node (node (lf 1532059) (lf 9371765739143089799212) (lf 1532059) (lf 1532059)) (node (lf 11585104751532957843482) (lf 124806381305888) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13134568224772871192612) (lf 936845484885409824) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375425)) (node (node (lf 125906229436579) (lf 9371972909123995729972) (lf 125906229436579) (lf 125906229436579)) (node (lf 6912860231) (lf 140749837393976) (lf 6912860231) (lf 6912860231)) (node (lf 8389500973) (lf 1153035864956862502) (lf 8389500973) (lf 8389500973)) (lf 3391859))) (node (node (node (lf 1646725) (lf 1026920779659116598) (lf 1646725) (lf 1646725)) (node (lf 12819243175) (lf 9371981929517390020684) (lf 12819243175) (lf 12819243175)) (node (lf 122609439662223) (lf 7010591487311040937996) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056379) (lf 140752388063326) (lf 2056379) (lf 2056379))) (node (node (lf 3422773267) (lf 1144034160575987717) (lf 3422773267) (lf 3422773267)) (node (lf 65425170178103) (lf 124807187382286) (lf 65425170178103) (lf 65425170178103)) (node (lf 1810637) (lf 103364159602710) (lf 1810637) (lf 1810637)) (lf 3211543)) (node (node (lf 14832607387) (lf 927836089292013612) (lf 14832607387) (lf 14832607387)) (node (lf 16980091061) (lf 103365099675684) (lf 16980091061) (lf 16980091061)) (node (lf 128108608413863) (lf 122058407919648) (lf 128108608413863) (lf 128108608413863)) (lf 3440973)) (node (node (lf 15503515811) (lf 918834387595395126) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 124809469460574) (lf 5973352521) (lf 5973352521)) (node (lf 17248919761) (lf 990896383437815856) (lf 17248919761) (lf 17248919761)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 918828890909671468) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 1135007169977974838) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 124809335324742) (lf 13893214411) (lf 13893214411)) (node (lf 2007251) (lf 855787295641944120) (lf 2007251) (lf 2007251))) (node (node (lf 13624270987) (lf 1135009369000722437) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 9298185953719744233562) (lf 3959873587) (lf 3959873587)) (node (lf 1712329) (lf 846773496498749454) (lf 1712329) (lf 1712329)) (node (lf 14093884496544365527102) (lf 999920076843630662) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 819738705199775878) (lf 1135033558256893957) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 1044959918052671508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967054545) (lf 1153049058022850582) (lf 14967054545) (lf 14967054545)) (lf 3260711)) (node (node (lf 14966841487) (lf 819754096281436212) (lf 14966841487) (lf 14966841487)) (node (lf 3825606689) (lf 103365904982064) (lf 3825606689) (lf 3825606689)) (node (lf 1049465172316979368) (lf 7969822192339821985828) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359067))) (node (node (node (lf 1155205) (lf 1144008871808172039) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 8412697184591615311930) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 127558584336488) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023543) (lf 990906279579484216) (lf 2023543) (lf 2023543))) (node (node (lf 9961593089371192508422) (lf 112158239719429) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339638464533) (lf 1144052852273938552) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986733079) (lf 103364025384980) (lf 7986733079) (lf 7986733079)) (lf 3416479)) (node (node (lf 14563877013) (lf 1144052852273938439) (lf 14563877013) (lf 14563877013)) (node (lf 101717107974297) (lf 124804904779802) (lf 101717107974297) (lf 101717107974297)) (node (lf 811075) (lf 1153030366593335322) (lf 811075) (lf 811075)) (lf 3506485)) (node (node (lf 11476983971) (lf 8043708256622689763380) (lf 11476983971) (lf 11476983971)) (node (lf 6778593349) (lf 124807187726392) (lf 6778593349) (lf 6778593349)) (node (lf 1941707) (lf 999920074561929252) (lf 1941707) (lf 1941707)) (lf 3424615))) (node (node (node (lf 335889) (lf 98965107179572) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 927853681478058060) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 7969732107153134878732) (lf 44535523106831) (lf 44535523106831)) (node (lf 66527500640313) (lf 120959433932868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956877) (lf 113258758340686) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 1022421578413490188) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029675210) (lf 7969822183543728963604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162383)) (node (node (lf 14698373275) (lf 8412553061706957799468) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 15235252256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074085041039229124) (lf 140749299908640) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 1144013269855305780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 107764756799556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941709) (lf 990893084902883376) (lf 1941709) (lf 1941709)) (lf 3252619))) (node (node (node (lf 1384601) (lf 100064618807350) (lf 1384601) (lf 1384601)) (node (lf 104465417191590) (lf 8412697195586731589710) (lf 104465417191590) (lf 104465417191590)) (node (lf 999913480378695822) (lf 855787292689154060) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 25502392442) (lf 990906279982137406) (lf 25502392442) (lf 25502392442))) (node (node (lf 14161191059) (lf 1035953265466703877) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 1022435872199081998) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087631) (lf 846773497035620374) (lf 6376087631) (lf 6376087631)) (lf 3162395)) (node (node (lf 14832607373) (lf 981879284820557868) (lf 14832607373) (lf 14832607373)) (node (lf 4228341815) (lf 1022425978070679588) (lf 4228341815) (lf 4228341815)) (node (lf 1044962122311188646) (lf 140750239547424) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3178833)) (node (node (lf 1384489) (lf 8412643139197063512118) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 17181728956) (lf 14027399367) (lf 14027399367)) (node (lf 17248886961) (lf 7969876242132420296752) (lf 17248886961) (lf 17248886961)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 981879285827190828) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 8043699252721969889338) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 140752723689542) (lf 13893198019) (lf 13893198019)) (node (lf 2023635) (lf 999902483718062136) (lf 2023635) (lf 2023635))) (node (node (lf 42334217707533) (lf 1144016568389681157) (lf 42334217707533) (lf 42334217707533)) (node (lf 92484965266054652776169490) (lf 9371981937213971415130) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119860928987282) (lf 8191147080333092323342) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445881521099733975230) (lf 1153040265822011472) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825410071) (lf 1144040758115811430) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 1022407285433204758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248788697) (lf 7305703371390492999706) (lf 17248788697) (lf 17248788697)) (lf 3440941)) (node (node (lf 122058542629006) (lf 7600896326860307644468) (lf 122058542629006) (lf 122058542629006)) (node (lf 175925618933792) (lf 1022424879364341808) (lf 175925618933792) (lf 175925618933792)) (node (lf 893003) (lf 120958896865316) (lf 893003) (lf 893003)) (lf 3490139))) (node (node (node (lf 1105927) (lf 918833288956182580) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 9371927876426256826426) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 6051198665889813790732) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 1153040264211398712) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695887) (lf 1144026463994478597) (lf 1695887) (lf 1695887)) (node (lf 11363446580124630417428) (lf 1022398488668962828) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777753) (lf 6789140490831622602772) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 50031738707987) (lf 810742498980167724) (lf 50031738707987) (lf 50031738707987)) (node (lf 833265998702641304) (lf 1022418280818081818) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1859779) (lf 1153049058291286042) (lf 1859779) (lf 1859779)) (lf 3178809)) (node (node (lf 29140078370853) (lf 9298086853637220974644) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 972878681226281016) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056363) (lf 7305703377987562766374) (lf 2056363) (lf 2056363)) (lf 3342697))) (node (node (node (lf 79791760605869320014184452) (lf 1144013269854748679) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 8486484170782192386124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465358) (lf 846773496364531724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1693419987324829752) (lf 140750777450566) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 14026940557) (lf 1026940570868416602) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 1022435872064864268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956382669815962) (lf 972880883537870868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293455)) (node (node (lf 14698111115) (lf 7600977387255553949740) (lf 14698111115) (lf 14698111115)) (node (lf 103916399665325) (lf 124808529051680) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 972878680487821344) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 1368103) (lf 8043618185729653817398) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 114361826566224) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 891816092124102704) (lf 15906676909) (lf 15906676909)) (lf 3449251))) (node (node (node (lf 1138699) (lf 1144014369836744758) (lf 1138699) (lf 1138699)) (node (lf 104465014505614) (lf 9371927887421373104206) (lf 104465014505614) (lf 104465014505614)) (node (lf 12396576851988690042896) (lf 990899679556829196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141304224719037) (lf 140752253861950) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7748434236364146507923) (lf 125353252028516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1022401787740766228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967070927) (lf 8191183113528157863958) (lf 14967070927) (lf 14967070927)) (lf 3244321)) (node (node (lf 120958896783500) (lf 1026915281094344748) (lf 120958896783500) (lf 120958896783500)) (node (lf 12819325111) (lf 1022418281623388198) (lf 12819325111) (lf 12819325111)) (node (lf 66527500755017) (lf 120960238354464) (lf 66527500755017) (lf 66527500755017)) (lf 3342673)) (node (node (lf 7046766631) (lf 9371873831031705026614) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 1022425979815510078) (lf 14564270277) (lf 14564270277)) (node (lf 140753327947952) (lf 7674737344151785357360) (lf 140753327947952) (lf 140753327947952)) (lf 3441023))))) (node (node (node (node (node (lf 155659) (lf 113258757996549) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 8486529194683838267446) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 1022431477776384068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974947) (lf 990906279042613296) (lf 974947) (lf 974947))) (node (node (lf 2885804043) (lf 927843786880041018) (lf 2885804043) (lf 2885804043)) (node (lf 11879686289) (lf 1035941172046774350) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 999920072951316492) (lf 14027448521) (lf 14027448521)) (node (lf 9445872513899808129212) (lf 990906280384790596) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12147925139) (lf 1144039658134208517) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 828743701940862996) (lf 135802102669479) (lf 135802102669479)) (node (lf 2089183) (lf 999902481436360726) (lf 2089183) (lf 2089183)) (lf 3178789)) (node (node (lf 14966546583) (lf 1135001672419835948) (lf 14966546583) (lf 14966546583)) (node (lf 1564855) (lf 1022425978204897318) (lf 1564855) (lf 1564855)) (node (lf 108807751456828358694338600) (lf 17181671456) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490133))) (node (node (node (lf 1597603) (lf 94566053412869) (lf 1597603) (lf 1597603)) (node (lf 1417387) (lf 9371864826031473524794) (lf 1417387) (lf 1417387)) (node (lf 8043708269824413548682) (lf 140752723771472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 8191210153817619808312) (lf 1859763) (lf 1859763))) (node (node (lf 13758472331) (lf 927853682484691020) (lf 13758472331) (lf 13758472331)) (node (lf 12550856883) (lf 9371981942711529554020) (lf 12550856883) (lf 12550856883)) (node (lf 22817570836) (lf 140750105985038) (lf 22817570836) (lf 22817570836)) (node (lf 2105599) (lf 999920078051590232) (lf 2105599) (lf 2105599))) (node (node (lf 3825475609) (lf 138547525812344) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136309) (lf 1022424877619511318) (lf 66524279136309) (lf 66524279136309)) (node (lf 140752388325592) (lf 990893083426488346) (lf 140752388325592) (lf 140752388325592)) (lf 3260721)) (node (node (lf 2617548835) (lf 9297996781644673400884) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 120958091026480) (lf 14161584323) (lf 14161584323)) (node (lf 811083) (lf 1153029267752779812) (lf 811083) (lf 811083)) (lf 3391845))) (node (node (node (lf 1171591) (lf 981883683873701940) (lf 1171591) (lf 1171591)) (node (lf 11068532859376786243596) (lf 1035930176930496570) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8117504253868195217548) (lf 103363488514060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798647) (lf 891817192441036862) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957263) (lf 981897977524863054) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 1022408384273760268) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 846773496901402644) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 1270064576834265098) (lf 8043600165833586163756) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 32439015923739) (lf 1044959918455324698) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731139018789) (lf 103365904564256) (lf 57731139018789) (lf 57731139018789)) (lf 3506491)) (node (node (lf 88255274414891845003001860) (lf 9298140896832749518900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878649892996) (lf 1044959920468590648) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693645) (lf 140750106181670) (lf 7315693645) (lf 7315693645)) (lf 3285391))) (node (node (node (lf 1187973) (lf 981884783251111990) (lf 1187973) (lf 1187973)) (node (lf 11879669927) (lf 9298185946023162839116) (lf 11879669927) (lf 11879669927)) (node (lf 114912858267791) (lf 990888684440387596) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072827) (lf 140751985410136) (lf 2072827) (lf 2072827))) (node (node (lf 1812111379) (lf 119855828107354) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 1022413881966198798) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853197) (lf 999920073488187412) (lf 14832853197) (lf 14832853197)) (lf 3293461)) (node (node (lf 14832328853) (lf 9371864818334892130348) (lf 14832328853) (lf 14832328853)) (node (lf 16980091067) (lf 17181728800) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798886) (lf 108864268189728) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975)) (node (node (lf 12282306727) (lf 9371783759039157452854) (lf 12282306727) (lf 12282306727)) (node (lf 5436416069) (lf 15235514556) (lf 5436416069) (lf 5436416069)) (node (lf 7449927759) (lf 140750106263600) (lf 7449927759) (lf 7449927759)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 810742499852582956) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 1035927977907241014) (lf 12416524455) (lf 12416524455)) (node (lf 5302214723) (lf 1044959921273897028) (lf 5302214723) (lf 5302214723)) (node (lf 2023669) (lf 1153040263674527792) (lf 2023669) (lf 2023669))) (node (node (lf 11476770955) (lf 102262634921989) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9372081009808703979598) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 103363622731790) (lf 14027432137) (lf 14027432137)) (node (lf 14093884496544902529118) (lf 140752253911108) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256632912558071889926) (lf 126451891093509) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642742935) (lf 1022424877485293588) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967087321) (lf 1153035863883120662) (lf 14967087321) (lf 14967087321)) (lf 3162407)) (node (node (lf 12819030159) (lf 7600878312461798129716) (lf 12819030159) (lf 12819030159)) (node (lf 4228325425) (lf 140752723427366) (lf 4228325425) (lf 4228325425)) (node (lf 15638257833) (lf 846777896021721124) (lf 15638257833) (lf 15638257833)) (lf 3424599))) (node (node (node (lf 172037) (lf 1135001672419213319) (lf 172037) (lf 172037)) (node (lf 1400995) (lf 927843785873408058) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 140752723837016) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980549813) (lf 7969885253729721565240) (lf 16980549813) (lf 16980549813))) (node (node (lf 7527046280383705464964) (lf 1035940071326973957) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 1135033558257041510) (lf 12550824083) (lf 12550824083)) (node (lf 5973270551) (lf 1153043559927758862) (lf 5973270551) (lf 5973270551)) (lf 3227907)) (node (node (lf 12416393367) (lf 139647037456504) (lf 12416393367) (lf 12416393367)) (node (lf 8120639513) (lf 1022439171270885398) (lf 8120639513) (lf 8120639513)) (node (lf 1859683) (lf 140750106083354) (lf 1859683) (lf 1859683)) (lf 3375413)) (node (node (lf 11208532131) (lf 8486421107193269551156) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 140752723509296) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 8191291207615796346916) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539301))) (node (node (node (lf 139271) (lf 1035926879402246196) (lf 139271) (lf 139271)) (node (lf 103915728511141) (lf 1144016568390189114) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 140746883858444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781943) (lf 999903583498125374) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 1035941173053407310) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 1022418279878557708) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547386998810) (lf 1153018271562596372) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3260685)) (node (node (lf 1794203) (lf 7527109346167288709164) (lf 1794203) (lf 1794203)) (node (lf 11585104749883086422042) (lf 101161713991712) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 130307766132933) (lf 972874282441244704) (lf 130307766132933) (lf 130307766132933)) (lf 3408193)) (node (node (lf 99517413531813) (lf 1035926878395613236) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 104466221916222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 846777896827027504) (lf 7315497005) (lf 7315497005)) (lf 3424627))) (node (node (node (lf 1253521) (lf 1035927978913873974) (lf 1253521) (lf 1253521)) (node (lf 11879637135) (lf 1135019264605880396) (lf 11879637135) (lf 11879637135)) (node (lf 999913480378728646) (lf 7231952416195958210572) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2072701) (lf 140753059151976) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 1144034161046044762) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 1022424877082640398) (lf 31339772698647) (lf 31339772698647)) (node (lf 2072797) (lf 972859988789952534) (lf 2072797) (lf 2072797)) (lf 3227927)) (node (node (lf 12684796045) (lf 9298086849239174463532) (lf 12684796045) (lf 12684796045)) (node (lf 16980091053) (lf 124807187562532) (lf 16980091053) (lf 16980091053)) (node (lf 135805189808295) (lf 17181409312) (lf 135805189808295) (lf 135805189808295)) (lf 3457357)) (node (node (lf 127005875298467) (lf 9298077847537477845046) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094345) (lf 127555966140515) (lf 7047094345) (lf 7047094345)) (node (lf 17248919729) (lf 8191210149419573297200) (lf 17248919729) (lf 17248919729)) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 927836090164428844) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 1144014369366933558) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1022439174492110918) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 882808893406216248) (lf 2007219) (lf 2007219))) (node (node (lf 13624369291) (lf 1135009369605242938) (lf 13624369291) (lf 13624369291)) (node (lf 3691405347) (lf 9371972930014716657754) (lf 3691405347) (lf 3691405347)) (node (lf 1712273) (lf 7231916388498450808846) (lf 1712273) (lf 1712273)) (node (lf 115457101795695841518534718) (lf 140752253927494) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1253401) (lf 1135033558861054054) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 140752723279892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248805081) (lf 792718200034033690) (lf 17248805081) (lf 17248805081)) (lf 3309863)) (node (node (lf 104463940632718) (lf 9297978767246163886132) (lf 104463940632718) (lf 104463940632718)) (node (lf 175926021652528) (lf 124807187660848) (lf 175926021652528) (lf 175926021652528)) (node (lf 909421) (lf 990893084097576996) (lf 909421) (lf 909421)) (lf 3391835))) (node (node (node (lf 1220741) (lf 1144008872412823596) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 8486484160886587736122) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 17181728988) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 1153035866164822072) (lf 8523817079) (lf 8523817079))) (node (node (lf 1216014781417381894) (lf 112159112495180) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 11363446580124630417428) (lf 16845865059) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1540295950055702598) (lf 972858889278324756) (lf 1540295950055702598) (lf 1540295950055702598)) (lf 3514795)) (node (node (lf 14564139161) (lf 1144052852877934716) (lf 14564139161) (lf 14564139161)) (node (lf 833265998702641304) (lf 1022407285701640218) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 811043) (lf 1153035864151556122) (lf 811043) (lf 811043)) (lf 3522869)) (node (node (lf 8338730055520019054755) (lf 8412643138097551884340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778626117) (lf 1022421581366280248) (lf 6778626117) (lf 6778626117)) (node (lf 1941675) (lf 1153049058962374692) (lf 1941675) (lf 1941675)) (lf 3457383))) (node (node (node (lf 598033) (lf 1135006071070359604) (lf 598033) (lf 598033)) (node (lf 130304007577741) (lf 9298086866831360507980) (lf 130304007577741) (lf 130304007577741)) (node (lf 61029271347279) (lf 990882087370522636) (lf 61029271347279) (lf 61029271347279)) (node (lf 1693419988264484952) (lf 140750643232836) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 11879456911) (lf 1135020364855738446) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 1022424876948422668) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675162) (lf 990893083023835156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211535)) (node (node (lf 12550627475) (lf 837764096744439852) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 124807320944672) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041039229092) (lf 103366441500704) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359043)) (node (node (lf 8412526037914533249156) (lf 9372080995515052818484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 124807724630084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941677) (lf 8560118009296671146032) (lf 1941677) (lf 1941677)) (lf 3375481))) (node (node (node (lf 1646745) (lf 1135007170581987382) (lf 1646745) (lf 1646745)) (node (lf 96768433111182) (lf 8486484171881704013902) (lf 96768433111182) (lf 96768433111182)) (node (lf 999912930287337614) (lf 140750105968652) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 208915598884972) (lf 1153035866567475262) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10403111059) (lf 1035953267547095140) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 124809334865934) (lf 65425170161703) (lf 65425170161703)) (node (lf 8523604059) (lf 1153018271696814102) (lf 8523604059) (lf 8523604059)) (lf 3277083)) (node (node (lf 103364428988556) (lf 9298140892434703007788) (lf 103364428988556) (lf 103364428988556)) (node (lf 8523341883) (lf 124809335046180) (lf 8523341883) (lf 8523341883)) (node (lf 1108012517094375590) (lf 120959432949792) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3211601)) (node (node (lf 2751782949) (lf 8486430115492035936310) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 17181409403) (lf 14564270279) (lf 14564270279)) (node (lf 15638077617) (lf 990899681972748336) (lf 15638077617) (lf 15638077617)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 1026915281966759980) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8412634134196832010298) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 140754334302278) (lf 14698537163) (lf 14698537163)) (node (lf 2023603) (lf 140750106329144) (lf 2023603) (lf 2023603))) (node (node (lf 9887652990688889487364) (lf 1144016568860000314) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282405043) (lf 1135026961187274842) (lf 12282405043) (lf 12282405043)) (node (lf 5973254165) (lf 1153018271159943182) (lf 5973254165) (lf 5973254165)) (node (lf 1153061709118423230) (lf 999920077514719312) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 5972893719) (lf 1144040758250029158) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 1022408384944848918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248788689) (lf 7674638252865355120666) (lf 17248788689) (lf 17248788689)) (lf 3457325)) (node (node (lf 122058542596238) (lf 8043618184630142189620) (lf 122058542596238) (lf 122058542596238)) (node (lf 4765294659) (lf 1130511270421233712) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 140750106165284) (lf 892971) (lf 892971)) (lf 3539291))) (node (node (node (lf 122887) (lf 927840488345157684) (lf 122887) (lf 122887)) (node (lf 11068262641749675245580) (lf 8486529196882861523002) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 6789068428839538032652) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800679) (lf 999920075904106552) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 1144026464464650316) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 1022399588180606988) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 991321) (lf 7231862348601457147924) (lf 991321) (lf 991321)) (lf 3211529)) (node (node (lf 50031738707979) (lf 9371756731943835041836) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717040758936) (lf 103364428587034) (lf 101717040758936) (lf 101717040758936)) (node (lf 1859747) (lf 103365099159584) (lf 1859747) (lf 1859747)) (lf 3359035)) (node (node (lf 55528894308389) (lf 9371873829932193398836) (lf 55528894308389) (lf 55528894308389)) (node (lf 918844288368394372) (lf 1022435875017654328) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1663147) (lf 8560081975002093977638) (lf 1663147) (lf 1663147)) (lf 3359083))) (node (node (node (lf 1106053) (lf 1144013270459334708) (lf 1106053) (lf 1106053)) (node (lf 8707655931444491223180) (lf 981896877006602316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644899552838074382) (lf 7010555458514021908492) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1024123) (lf 120960239239248) (lf 1024123) (lf 1024123))) (node (node (lf 14027202705) (lf 1035947767908483077) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1022439170599796748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853197) (lf 120958896734228) (lf 14832853197) (lf 14832853197)) (lf 3178773)) (node (node (lf 14698373275) (lf 8043699245025388494892) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 124809065988128) (lf 12685107381) (lf 12685107381)) (node (lf 61029942616135) (lf 120958627545120) (lf 61029942616135) (lf 61029942616135)) (lf 3227973)) (node (node (lf 10846928731713944436742) (lf 8412553067204515938358) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4899528773) (lf 124808529936464) (lf 4899528773) (lf 4899528773)) (node (lf 16980484301) (lf 936852088397889584) (lf 16980484301) (lf 16980484301)) (lf 3473785))) (node (node (node (lf 1006739467) (lf 1144014369366392839) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 8486529207877977800782) (lf 1450033) (lf 1450033)) (node (lf 1513254010252492816) (lf 8560172032700990390284) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 141304224522429) (lf 1153043563148984382) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1220629) (lf 125352379449351) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 124804502126612) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114587355) (lf 855787293360242710) (lf 17114587355) (lf 17114587355)) (lf 3277089)) (node (node (lf 990895282450497676) (lf 9298185928430976794668) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12819325111) (lf 103365233893414) (lf 12819325111) (lf 12819325111)) (node (lf 66527500754985) (lf 140751447654432) (lf 66527500754985) (lf 66527500754985)) (lf 3375445)) (node (node (lf 3288670245) (lf 8412697182392592056374) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1022435875420307518) (lf 15638012101) (lf 15638012101)) (node (lf 129757943038128) (lf 7969885249331675054128) (lf 129757943038128) (lf 129757943038128)) (lf 3473791))))) (node (node (node (node (node (lf 286731) (lf 125353386082309) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 1026920778652483638) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 1022435875822960708) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 8191291214212866113584) (lf 974899) (lf 974899))) (node (node (lf 5033385995) (lf 981886982274367546) (lf 5033385995) (lf 5033385995)) (node (lf 1450157) (lf 9371981930616901648462) (lf 1450157) (lf 1450157)) (node (lf 1712335) (lf 140752253452300) (lf 1712335) (lf 1712335)) (node (lf 9335178535360133824700) (lf 990910678431367236) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12147957909) (lf 1144039658604183652) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669463) (lf 1022418280415428628) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967070927) (lf 140750106050582) (lf 14967070927) (lf 14967070927)) (lf 3195173)) (node (node (lf 12819062927) (lf 1144008871808794668) (lf 12819062927) (lf 12819062927)) (node (lf 17114325175) (lf 1022435873809694758) (lf 17114325175) (lf 17114325175)) (node (lf 13282196222757367775272) (lf 140752387293216) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539285))) (node (node (node (lf 7158066364012550996100) (lf 94566926450732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 8043708259921224646714) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 124809335472216) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1153025970560024632) (lf 1728691) (lf 1728691))) (node (node (lf 11611021453) (lf 981896877879017548) (lf 11611021453) (lf 11611021453)) (node (lf 12282388643) (lf 1135032458745413732) (lf 12282388643) (lf 12282388643)) (node (lf 6376071239) (lf 1153030365788028942) (lf 6376071239) (lf 6376071239)) (node (lf 2105597) (lf 140752254074968) (lf 2105597) (lf 2105597))) (node (node (lf 5972959257) (lf 139646433427461) (lf 5972959257) (lf 5972959257)) (node (lf 8120639543) (lf 1022425977131155478) (lf 8120639543) (lf 8120639543)) (node (lf 140752388325584) (lf 1153022670011826202) (lf 140752388325584) (lf 140752388325584)) (lf 3309873)) (node (node (lf 2885984291) (lf 9371783757939645825076) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 124809335144496) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 1153030367264423972) (lf 811051) (lf 811051)) (lf 3424613))) (node (node (node (lf 1237127) (lf 1026919680013271092) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 9298194943326812946490) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 882782497342226444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974903) (lf 936853188714823742) (lf 974903) (lf 974903))) (node (node (lf 2214731789) (lf 1026933973664432206) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 1022413881831981068) (lf 103916265447589) (lf 103916265447589)) (node (lf 1558312547588464714) (lf 7305703368091958116372) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 3178765)) (node (node (lf 1269907) (lf 8412535047308448284716) (lf 1269907) (lf 1269907)) (node (lf 11585104751532957909034) (lf 124805575901216) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13134568226422340206660) (lf 882802288551657504) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3522875)) (node (node (lf 99517413499043) (lf 9371927873127721943092) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 140749837197368) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 1153025969352065062) (lf 7315693613) (lf 7315693613)) (lf 3482023))) (node (node (node (lf 1253509) (lf 981884783385329718) (lf 1253509) (lf 1253509)) (node (lf 12819243179) (lf 9371972922318135263308) (lf 12819243179) (lf 12819243179)) (node (lf 122609439695047) (lf 1153018271025725452) (lf 122609439695047) (lf 122609439695047)) (node (lf 2089211) (lf 122060556173406) (lf 2089211) (lf 2089211))) (node (node (lf 3422724115) (lf 1135026961791287386) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930791) (lf 1022418280012775438) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980353243) (lf 140752253517844) (lf 16980353243) (lf 16980353243)) (lf 3326229)) (node (node (lf 12684845197) (lf 8043708252224643252268) (lf 12684845197) (lf 12684845197)) (node (lf 12685058221) (lf 1022408385884373028) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563297027211302) (lf 118759872987168) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342663)) (node (node (lf 127005875314855) (lf 8043699250522946633782) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286981) (lf 16846127292) (lf 5973286981) (lf 5973286981)) (node (lf 8523735119) (lf 7305766433879904206896) (lf 8523735119) (lf 8523735119)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 819749699107340332) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 9298194941127789690934) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 140752723673156) (lf 6107553867) (lf 6107553867)) (node (lf 2056437) (lf 140752253747248) (lf 2056437) (lf 2056437))) (node (node (lf 13624254603) (lf 102263507845178) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 8486529214475047567450) (lf 3691421747) (lf 3691421747)) (node (lf 1712333) (lf 140747018076174) (lf 1712333) (lf 1712333)) (node (lf 14093884496544902529086) (lf 1153043563551637572) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12282175639) (lf 126452763656294) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322647) (lf 1022435872601735188) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967087313) (lf 999920073622405142) (lf 14967087313) (lf 14967087313)) (lf 3211559)) (node (node (lf 14966513807) (lf 8043600170231632674868) (lf 14966513807) (lf 14966513807)) (node (lf 4228325409) (lf 140754334040102) (lf 4228325409) (lf 4228325409)) (node (lf 15638241481) (lf 7231952429390097743908) (lf 15638241481) (lf 15638241481)) (lf 3473751))) (node (node (node (lf 303109) (lf 1144008871808172037) (lf 303109) (lf 303109)) (node (lf 1532075) (lf 9298086856935755857978) (lf 1532075) (lf 1532075)) (node (lf 12249124497688531386436) (lf 124809469722718) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16443547829) (lf 8191246182614638837816) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171471) (lf 1035940073407561804) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1144040757646000230) (lf 1482805) (lf 1482805)) (node (lf 7986733127) (lf 792714901499150356) (lf 7986733127) (lf 7986733127)) (lf 3260675)) (node (node (lf 14563877015) (lf 1144052852273938437) (lf 14563877015) (lf 14563877015)) (node (lf 94300641405253634983526424) (lf 1044959918186889238) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 827491) (lf 1153025968546758682) (lf 827491) (lf 827491)) (lf 3424565)) (node (node (lf 11476967587) (lf 918833288083767348) (lf 11476967587) (lf 11476967587)) (node (lf 6778560579) (lf 140749300523056) (lf 6778560579) (lf 6778560579)) (node (lf 1941731) (lf 990910676283883556) (lf 1941731) (lf 1941731)) (lf 3359079))) (node (node (node (lf 335879) (lf 98964099989509) (lf 335879) (lf 335879)) (node (lf 97318390243469) (lf 9372080998813587701818) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 6789140486433576091660) (lf 1695823) (lf 1695823)) (node (lf 66528440295513) (lf 1044939579771912254) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5436088337) (lf 113257751363589) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 103363489062924) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844702937114) (lf 846777894947979284) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293453)) (node (node (lf 12550627475) (lf 7600896322462261133356) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 124806918242336) (lf 103916399648939) (lf 103916399648939)) (node (lf 134705812644005) (lf 120958090608672) (lf 134705812644005) (lf 134705812644005)) (lf 3440961)) (node (node (lf 125906229502117) (lf 9371981916323250487348) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173379) (lf 124807321976894) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941733) (lf 7305739412282139934768) (lf 1941733) (lf 1941733)) (lf 3473779))) (node (node (node (lf 1384593) (lf 100063611633669) (lf 1384593) (lf 1384593)) (node (lf 12819243151) (lf 1144026463994839116) (lf 12819243151) (lf 12819243151)) (node (lf 936862535504150670) (lf 990893082486964236) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 208915598884972) (lf 1153029269497610302) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10403094675) (lf 1144034160575987719) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508519) (lf 1022425976594284558) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353229) (lf 140747554947094) (lf 16980353229) (lf 16980353229)) (lf 3277079)) (node (node (lf 14832279693) (lf 9371873825534146887724) (lf 14832279693) (lf 14832279693)) (node (lf 1135011022429913260) (lf 1022421580024102948) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1108013067185963206) (lf 936853181466918944) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3490125)) (node (node (lf 15503646887) (lf 9371864823832450269238) (lf 15503646887) (lf 15503646887)) (node (lf 7047159881) (lf 127558584074344) (lf 7047159881) (lf 7047159881)) (node (lf 15906513073) (lf 1153025970023153712) (lf 15906513073) (lf 15906513073)) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 927836090298646572) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 9372080996614564446262) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 1044959921408114758) (lf 14698520779) (lf 14698520779)) (node (lf 2056439) (lf 972880885953790008) (lf 2056439) (lf 2056439))) (node (node (lf 7453250302387237781643) (lf 1135009369000722439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840803) (lf 1035947769116541018) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 7305703364793423233038) (lf 14698569923) (lf 14698569923)) (node (lf 1153061709118619870) (lf 1153043563685855302) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1677910037) (lf 1135033558995271782) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 1022401787874983958) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248805073) (lf 103364428038170) (lf 17248805073) (lf 17248805073)) (lf 3326247)) (node (node (lf 122056126677134) (lf 9371765743541136310324) (lf 122056126677134) (lf 122056126677134)) (node (lf 175926021652512) (lf 138001327194160) (lf 175926021652512) (lf 175926021652512)) (node (lf 893027) (lf 1153022670682914852) (lf 893027) (lf 893027)) (lf 3440987))) (node (node (node (lf 1351813) (lf 819754097153851444) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 981886981401952314) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 140753059471464) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 990910677626060856) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187983) (lf 112159246712908) (lf 1187983) (lf 1187983)) (node (lf 1387139475112869924) (lf 124807724097604) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1540295950055702550) (lf 120956211429396) (lf 1540295950055702550) (lf 1540295950055702550)) (lf 3547567)) (node (node (lf 972878684850667668) (lf 8043591158634331406380) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717040857256) (lf 1022408385213284378) (lf 101717040857256) (lf 101717040857256)) (node (lf 1876195) (lf 1153040262198132762) (lf 1876195) (lf 1876195)) (lf 3359031)) (node (node (lf 1351717) (lf 8486430114392524308532) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 882806688678707256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859787) (lf 6789194543922755797030) (lf 1859787) (lf 1859787)) (lf 3228009))) (node (node (node (lf 335897) (lf 1144013269854748677) (lf 335897) (lf 335897)) (node (lf 103915460010125) (lf 9371873843126332932172) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 8191093036038052151308) (lf 52232238784527) (lf 52232238784527)) (node (lf 1693419988264484920) (lf 972886383780364358) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 14026940559) (lf 1144027563976278094) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 1022425976460066828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956933029609626) (lf 1153022669609173012) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244303)) (node (node (lf 14698111123) (lf 9297996777246626889772) (lf 14698111123) (lf 14698111123)) (node (lf 9224218816401005428890) (lf 124807723647008) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8707908163813707907236) (lf 855785088431357984) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490115)) (node (node (lf 8412526040113556504708) (lf 7527109351664846848054) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035941177416278150) (lf 108864268427334) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16980484325) (lf 1153022671488221232) (lf 16980484325) (lf 16980484325)) (lf 3408249))) (node (node (node (lf 1646761) (lf 1135007170716205110) (lf 1646761) (lf 1646761)) (node (lf 104465417191566) (lf 981897976518230094) (lf 104465417191566) (lf 104465417191566)) (node (lf 1712209) (lf 1153025967607234572) (lf 1712209) (lf 1712209)) (node (lf 208915598884972) (lf 1153040264614051902) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12013723795) (lf 1035953267681312868) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1044959917650018318) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364451407) (lf 7305739397988488773654) (lf 69825364451407) (lf 69825364451407)) (lf 3178785)) (node (node (lf 120956615032972) (lf 9371927868729675431980) (lf 120956615032972) (lf 120956615032972)) (node (lf 8523341879) (lf 1044959919126413348) (lf 8523341879) (lf 8523341879)) (node (lf 1908841) (lf 140750642249760) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 3288670247) (lf 927841586850152502) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 17181925564) (lf 15638012103) (lf 15638012103)) (node (lf 17248690353) (lf 8191237171017337569328) (lf 17248690353) (lf 17248690353)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 1035922479140667397) (lf 1597579) (lf 1597579)) (node (lf 3020251171) (lf 8486421110491804434490) (lf 3020251171) (lf 3020251171)) (node (lf 13893197963) (lf 1022435876628267088) (lf 13893197963) (lf 13893197963)) (node (lf 2056419) (lf 7674701319752812838968) (lf 2056419) (lf 2056419))) (node (node (lf 9887797105876965343236) (lf 1144016568389681159) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 1144034160576233562) (lf 12550840499) (lf 12550840499)) (node (lf 22817734724) (lf 990893082621181966) (lf 22817734724) (lf 22817734724)) (node (lf 1148555360443547838) (lf 140752254009424) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214797333) (lf 138546787581957) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 1022413882503069718) (lf 1515577) (lf 1515577)) (node (lf 17248755921) (lf 7969786158045244817434) (lf 17248755921) (lf 17248755921)) (lf 3522861)) (node (node (lf 999903581216882830) (lf 8412553066105004310580) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 11880144576919061954627) (lf 1022431476434206768) (lf 11880144576919061954627) (lf 11880144576919061954627)) (node (lf 909411) (lf 1153025969217847332) (lf 909411) (lf 909411)) (lf 3318163))) (node (node (node (lf 188423) (lf 981883680853491717) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 1026922977675739194) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 990873291277369356) (lf 130306155323533) (lf 130306155323533)) (node (lf 1040503) (lf 140752253812792) (lf 1040503) (lf 1040503))) (node (node (lf 1140973581) (lf 1144026463994478599) (lf 1140973581) (lf 1140973581)) (node (lf 1387139475112755220) (lf 1022401787203895308) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8120901705) (lf 7674584206371291693076) (lf 8120901705) (lf 8120901705)) (lf 3227913)) (node (node (lf 1270046982567772170) (lf 6863008545114027376684) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 101716906541208) (lf 124807187480602) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876069) (lf 882795691481792544) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 55528894341157) (lf 8412697181293080428596) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 120958627897400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1126029664382959786) (lf 8560118003799113007142) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3391851))) (node (node (node (lf 1253511) (lf 918834388467810358) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486540) (lf 9298140910026889052236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300615) (lf 7305703363693911605260) (lf 114912858300615) (lf 114912858300615)) (node (lf 1040507) (lf 140751448539216) (lf 1040507) (lf 1040507))) (node (node (lf 936845489248256140) (lf 1035947770123173978) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857884217955877012) (lf 1044959917515800588) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353243) (lf 140750106034196) (lf 16980353243) (lf 16980353243)) (lf 3195157)) (node (node (lf 120409073868947) (lf 8486421102795223040044) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100906021045) (lf 14764761120) (lf 139100906021045) (lf 139100906021045)) (node (lf 65427989127207) (lf 140749836845088) (lf 65427989127207) (lf 65427989127207)) (lf 3293509)) (node (node (lf 10847144904496058220550) (lf 8486340043499488362550) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 118759873077336) (lf 5436416071) (lf 5436416071)) (node (lf 16980484269) (lf 972880885416919088) (lf 16980484269) (lf 16980484269)) (lf 3506553))) (node (node (node (lf 1812045835) (lf 1144014369970962486) (lf 1812045835) (lf 1812045835)) (node (lf 3288703017) (lf 1026933972792016974) (lf 3288703017) (lf 3288703017)) (node (lf 1513254010118275088) (lf 1153030365653811212) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 9445872513900345131228) (lf 1153049060707205182) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3556941843) (lf 125353386246244) (lf 3556941843) (lf 3556941843)) (node (lf 105015777091751) (lf 1022407285298987028) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827035) (lf 891816090379272214) (lf 1827035) (lf 1827035)) (lf 3326241)) (node (node (lf 120958896734348) (lf 9371972904725949218860) (lf 120958896734348) (lf 120958896734348)) (node (lf 1564859) (lf 124807187578918) (lf 1564859) (lf 1564859)) (node (lf 66527500738633) (lf 120960775290912) (lf 66527500738633) (lf 66527500738633)) (lf 3391829)) (node (node (lf 3825541157) (lf 981884782378696758) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1044959920871243838) (lf 14564335817) (lf 14564335817)) (node (lf 140753327751344) (lf 8191246178216592326704) (lf 140753327751344) (lf 140753327751344)) (lf 3506559))))) (node (node (node (node (node (lf 286739) (lf 126452897726469) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 9298185933928534933558) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 124809335308356) (lf 5302231115) (lf 5302231115)) (node (lf 811059) (lf 1153035865627951152) (lf 811059) (lf 811059))) (node (node (lf 9597722763) (lf 981886982408585274) (lf 9597722763) (lf 9597722763)) (node (lf 1450153) (lf 1135020364117508174) (lf 1450153) (lf 1450153)) (node (lf 14027448465) (lf 1153043559793541132) (lf 14027448465) (lf 14027448465)) (node (lf 2089087) (lf 8560262135479863541828) (lf 2089087) (lf 2089087))) (node (node (lf 810731505810817156) (lf 1144039658134208519) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841239) (lf 103364025933844) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587355) (lf 1153025968278323222) (lf 17114587355) (lf 17114587355)) (lf 3227941)) (node (node (lf 14966546575) (lf 9372080991117006307372) (lf 14966546575) (lf 14966546575)) (node (lf 17114325175) (lf 124809335062566) (lf 17114325175) (lf 17114325175)) (node (lf 15638257893) (lf 140753058463776) (lf 15638257893) (lf 15638257893)) (lf 3359063))) (node (node (node (lf 1089541) (lf 94567060668460) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 8412643141396086767674) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921925) (lf 1022439175700070488) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056518695862450) (lf 990899682509619256) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13758505101) (lf 981896878013235276) (lf 13758505101) (lf 13758505101)) (node (lf 12282388627) (lf 1144039658134372452) (lf 12282388627) (lf 12282388627)) (node (lf 7986733145) (lf 1153035863346249742) (lf 7986733145) (lf 7986733145)) (node (lf 3162371) (lf 140752388325470) (lf 3162371) (lf 3162371))) (node (node (lf 5973155865) (lf 139646903238776) (lf 5973155865) (lf 5973155865)) (node (lf 8120639541) (lf 1022435872735952918) (lf 8120639541) (lf 8120639541)) (node (lf 140752388292816) (lf 855787293628678170) (lf 140752388292816) (lf 140752388292816)) (lf 3277107)) (node (node (lf 3422871587) (lf 8043699249423435006004) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1044959919931719728) (lf 14161600707) (lf 14161600707)) (node (lf 1007659) (lf 7969930278730879074340) (lf 1007659) (lf 1007659)) (lf 3457381))) (node (node (node (lf 1368199) (lf 1035926877187244037) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 9371981919621785370682) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 936825693675978764) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783975) (lf 972881985733853246) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 1026933973798649934) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 1130500272888872972) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558312547588464666) (lf 7674638249566820237332) (lf 1558312547588464666) (lf 1558312547588464666)) (lf 3195149)) (node (node (lf 1269899) (lf 9297978762848117375020) (lf 1269899) (lf 1269899)) (node (lf 11585104751532957909018) (lf 124805710135328) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13134568226422340206628) (lf 891809487940616224) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3350935)) (node (node (lf 125905692565667) (lf 1026919679140855860) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 140752723574840) (lf 56630151028807) (lf 56630151028807)) (node (lf 8389501005) (lf 1153030367398641702) (lf 8389501005) (lf 8389501005)) (lf 3359091))) (node (node (node (lf 1384581) (lf 1026920779524898870) (lf 1384581) (lf 1384581)) (node (lf 11879669903) (lf 9298194953222417596492) (lf 11879669903) (lf 11879669903)) (node (lf 113813078204559) (lf 846777894411108364) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056411) (lf 17181671612) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 1135026961925505114) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 103363623280654) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980353229) (lf 828744798566613014) (lf 16980353229) (lf 16980353229)) (lf 3162391)) (node (node (lf 14832328845) (lf 8412643133699505373228) (lf 14832328845) (lf 14832328845)) (node (lf 139100905971885) (lf 1022418281489170468) (lf 139100905971885) (lf 139100905971885)) (node (lf 135805324288167) (lf 14765490208) (lf 135805324288167) (lf 135805324288167)) (lf 3375437)) (node (node (lf 12282290339) (lf 8412634131997808754742) (lf 12282290339) (lf 12282290339)) (node (lf 7047028805) (lf 122058407960670) (lf 7047028805) (lf 7047028805)) (node (lf 17248919785) (lf 7674701315354766327856) (lf 17248919785) (lf 17248919785)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 837764097616855084) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 9371981917422762115126) (lf 11879653541) (lf 11879653541)) (node (lf 6107521035) (lf 1022435875957178438) (lf 6107521035) (lf 6107521035)) (node (lf 2007267) (lf 1153043562209460272) (lf 2007267) (lf 2007267))) (node (node (lf 10403045515) (lf 102263642062906) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 1026940569861783642) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 6494001589552452780046) (lf 14027432081) (lf 14027432081)) (node (lf 14093884496544902398014) (lf 1153035867104346182) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12282159251) (lf 126452897874022) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 124809334915092) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248805085) (lf 140752253534230) (lf 17248805085) (lf 17248805085)) (lf 3227943)) (node (node (lf 14966841495) (lf 8412535051706494795828) (lf 14966841495) (lf 14966841495)) (node (lf 4228259873) (lf 1022418282294476848) (lf 4228259873) (lf 4228259873)) (node (lf 15638241449) (lf 7674674287159932289060) (lf 15638241449) (lf 15638241449)) (lf 3490135))) (node (node (node (lf 565253) (lf 1144008872278605868) (lf 565253) (lf 565253)) (node (lf 1400971) (lf 9371873833230728282170) (lf 1400971) (lf 1400971)) (node (lf 12249124497688531386380) (lf 138003609256030) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 138554908639412) (lf 1153030368606601272) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1215980696489771014) (lf 1035940073541779532) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 29140480991253) (lf 9372081023002843512934) (lf 29140480991253) (lf 29140480991253)) (node (lf 6375923735) (lf 828743699054985236) (lf 6375923735) (lf 6375923735)) (lf 3326211)) (node (node (lf 12416393365) (lf 1144052852743716988) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974313) (lf 140752723296278) (lf 101717107974313) (lf 101717107974313)) (node (lf 843875) (lf 990900780007997466) (lf 843875) (lf 843875)) (lf 3473717)) (node (node (lf 12013838499) (lf 9371864822732938641460) (lf 12013838499) (lf 12013838499)) (node (lf 5167980613) (lf 103366441852984) (lf 5167980613) (lf 5167980613)) (node (lf 2056429) (lf 8191327236412815376420) (lf 2056429) (lf 2056429)) (lf 3408231))) (node (node (node (lf 204817) (lf 98964972961844) (lf 204817) (lf 204817)) (node (lf 130304007577765) (lf 8043708269816829296716) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232238784583) (lf 7231862344203410636812) (lf 52232238784583) (lf 52232238784583)) (node (lf 66528440295481) (lf 140750240579646) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5436219409) (lf 113258624122958) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 124807187365900) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350171) (lf 7674674278363839266836) (lf 122610379350171) (lf 122610379350171)) (lf 3326221)) (node (node (lf 12550627467) (lf 8043618180232095678508) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 12617277472) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 128108474179749) (lf 999895880608120864) (lf 128108474179749) (lf 128108474179749)) (lf 3522881)) (node (node (lf 6641602578041397330052) (lf 1135006070466347060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 927851487757353094) (lf 138001461510206) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2072813) (lf 7674674293757002055728) (lf 2072813) (lf 2072813)) (lf 3539315))) (node (node (node (lf 1646737) (lf 100064484589622) (lf 1646737) (lf 1646737)) (node (lf 12819161231) (lf 9372081008709192351820) (lf 12819161231) (lf 12819161231)) (node (lf 999913480378728590) (lf 1153022669072302092) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 208915598884972) (lf 1153030369009254462) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12013707411) (lf 1144034161180262490) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 1022431474152505358) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 1153012774138593302) (lf 1826911) (lf 1826911)) (lf 3293463)) (node (node (lf 14832607381) (lf 8412697176895033917484) (lf 14832607381) (lf 14832607381)) (node (lf 1564735) (lf 1022424878559035428) (lf 1564735) (lf 1564735)) (node (lf 1108013067185963174) (lf 120959030247456) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3457359)) (node (node (lf 8486322021408760414342) (lf 8043708257722201391158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512069) (lf 17181409379) (lf 13490512069) (lf 13490512069)) (node (lf 17248886993) (lf 7674728336952530599984) (lf 17248886993) (lf 17248886993)) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 981879285692973100) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 7600977394952135344186) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 140750776721478) (lf 13758980235) (lf 13758980235)) (node (lf 2023651) (lf 120958897029176) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 1135009369739460666) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 9298194960918998990938) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 7674638246268285353998) (lf 14698569875) (lf 14698569875)) (node (lf 1153061709118619838) (lf 990910679236673616) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2214797335) (lf 1144040757645852677) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 124804636344342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832836817) (lf 7231916395095520575514) (lf 14832836817) (lf 14832836817)) (lf 3375405)) (node (node (lf 122058542629014) (lf 7527109350565335220276) (lf 122058542629014) (lf 122058542629014)) (node (lf 175926021586976) (lf 1022421580829409328) (lf 175926021586976) (lf 175926021586976)) (node (lf 1007725) (lf 855787294299766820) (lf 1007725) (lf 1007725)) (lf 3473755))) (node (node (node (lf 1613957) (lf 837768495663366196) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 9298140900131284402234) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 140754334580840) (lf 130306155323589) (lf 130306155323589)) (node (lf 991351) (lf 8191327247407931654200) (lf 991351) (lf 991351))) (node (node (lf 1171595) (lf 1135019265209892940) (lf 1171595) (lf 1171595)) (node (lf 1387139475112869908) (lf 1022395190134030348) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1540295949652901910) (lf 140747420729364) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 3383707)) (node (node (lf 1269787) (lf 8412526040109193527340) (lf 1269787) (lf 1269787)) (node (lf 101717040857240) (lf 1022413882771505178) (lf 101717040857240) (lf 101717040857240)) (node (lf 1892579) (lf 999920073890840602) (lf 1892579) (lf 1892579)) (lf 3424567)) (node (node (lf 55528894275619) (lf 927840487338524724) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 1022424879901212728) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859755) (lf 7231916401692590342182) (lf 1859755) (lf 1859755)) (lf 3309929))) (node (node (node (lf 598057) (lf 1144013270325116980) (lf 598057) (lf 598057)) (node (lf 6936768500368374268044) (lf 8412697194487219961932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104501263) (lf 6789194529629104635916) (lf 52232104501263) (lf 52232104501263)) (node (lf 1693419988264353848) (lf 999907981544636486) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 11879456909) (lf 1144027564110495822) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 1022431474018287628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224362949183415074970) (lf 855787293226024980) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260687)) (node (node (lf 12550627467) (lf 9371783753541599313964) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 124807857881120) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074083391570215076) (lf 936849882931986464) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178821)) (node (node (lf 8412526040113757855876) (lf 7600896327959819272246) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035941177349128326) (lf 124807858847814) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 855787295105073200) (lf 15906676941) (lf 15906676941)) (lf 3424633))) (node (node (node (lf 7379454317793767374980) (lf 1144014369366392837) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 104465417158798) (lf 9298140911126400680014) (lf 104465417158798) (lf 104465417158798)) (node (lf 12396576851988690042896) (lf 7969876222341210996748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25502392428) (lf 999920076306759742) (lf 25502392428) (lf 25502392428))) (node (node (lf 14161207443) (lf 125352379449349) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 140752723230734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604047) (lf 7969822184643240591382) (lf 8523604047) (lf 8523604047)) (lf 3211553)) (node (node (lf 120958896783508) (lf 8486529189186280128556) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216705591) (lf 140752723410980) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755045) (lf 140750776483872) (lf 66527500755045) (lf 66527500755045)) (lf 3260753)) (node (node (lf 3825541159) (lf 9298086854736732602422) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 1022424880303865918) (lf 14027399365) (lf 14027399365)) (node (lf 140753327947984) (lf 1153029268558086192) (lf 140753327947984) (lf 140753327947984)) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 1035922481221517356) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 918836586618650682) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 124809335406672) (lf 14698504387) (lf 14698504387)) (node (lf 2056371) (lf 7969849224932702535736) (lf 2056371) (lf 2056371))) (node (node (lf 9887797121270329483268) (lf 1144016568994218042) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170915) (lf 9372081016405773746266) (lf 12148170915) (lf 12148170915)) (node (lf 22817734676) (lf 1153022669206519822) (lf 22817734676) (lf 22817734676)) (node (lf 17249067261) (lf 1153043564356943952) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825410069) (lf 138547391594616) (lf 3825410069) (lf 3825410069)) (node (lf 3825655861) (lf 103364160151574) (lf 3825655861) (lf 3825655861)) (node (lf 1153043565163249872) (lf 8191147086930162090010) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3211569)) (node (node (lf 158331889188880) (lf 8486340042399976734772) (lf 158331889188880) (lf 158331889188880)) (node (lf 13356277955) (lf 1130517867491098672) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 990899681167441956) (lf 909387) (lf 909387)) (lf 3514795))) (node (node (node (lf 319495) (lf 981883683739484212) (lf 319495) (lf 319495)) (node (lf 11068532859376786292748) (lf 9298185936127558189114) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793800333) (lf 6493947545257412608012) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800631) (lf 1153043562746331192) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731791) (lf 1144026464598868044) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740197) (lf 124803965255692) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901657) (lf 990882087907393556) (lf 8120901657) (lf 8120901657)) (lf 3260681)) (node (node (lf 1270064574753816586) (lf 7527091331768779194412) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1531963) (lf 1022424877887946778) (lf 1531963) (lf 1531963)) (node (lf 59930430971973) (lf 140748494503968) (lf 59930430971973) (lf 59930430971973)) (lf 3440955)) (node (node (lf 88253503491431971867082756) (lf 8486484157588052852788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 124809335210040) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 855787294433984550) (lf 1941613) (lf 1941613)) (lf 3457387))) (node (node (node (lf 1384583) (lf 927841587722567734) (lf 1384583) (lf 1384583)) (node (lf 8707709974640019669132) (lf 9371927886321861476428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945547) (lf 7674638245168773726220) (lf 122609573945547) (lf 122609573945547)) (node (lf 1007707) (lf 120960776110168) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 119854821228549) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 124804099473422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810651) (lf 1153025968144105492) (lf 1810651) (lf 1810651)) (lf 3227925)) (node (node (lf 10403094669) (lf 918828890037256236) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 15235514400) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 104466221613088) (lf 57731273252903) (lf 57731273252903)) (lf 3342661)) (node (node (lf 88859811120682653817520134) (lf 837769594302578742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 124809066807384) (lf 5973286983) (lf 5973286983)) (node (lf 15906480301) (lf 120958896963632) (lf 15906480301) (lf 15906480301)) (lf 3539321))) (node (node (node (lf 2885787659) (lf 918836587491065914) (lf 2885787659) (lf 2885787659)) (node (lf 3288702993) (lf 9298185947122674466894) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 1153035863212032012) (lf 14027448525) (lf 14027448525)) (node (lf 9445872513900345131196) (lf 7674737355146901635140) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3556974613) (lf 1135032459349426276) (lf 3556974613) (lf 3556974613)) (node (lf 105015777091735) (lf 1022408384810631188) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587343) (lf 972880883672088598) (lf 17114587343) (lf 17114587343)) (lf 3359011)) (node (node (lf 10403111055) (lf 1035922480349102124) (lf 10403111055) (lf 10403111055)) (node (lf 17114325179) (lf 1022421580158320678) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 140751984590880) (lf 66527500738601) (lf 66527500738601)) (lf 3424597)) (node (node (lf 7046766629) (lf 9298140897932261146678) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 140752723623998) (lf 15638077641) (lf 15638077641)) (node (lf 140753059315888) (lf 1153030368069730352) (lf 140753059315888) (lf 140753059315888)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p29092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24e26287930d621fdc3c886b70fca3e2c4e7822d01263dbc764836f06ea264405c8f84898b197404989cb1ede167c79984c513813cce4e58f6f0bca26dc28284c89397272c2df8f8b1e66273a7c6c63b0bc21a2a4e5cf8b139e08b43348f8f1f1a14d429b8623138e272c1ab85c106de3d6a7c6c65d1f2627040498669045a3e342624f939f16273c116865d0cd23e4c7b787f30d6e1f943384f958b6a188426b4f938bca16f420d89b69f230f242b04f8f845a024c3348851109e05340a8814f13823cfc75d8f8d880a16f27c5c3631f130524116866906fa0d4a7c3c21506793e162f08f8384f207b44e54f81876610c27bfc4f9136d3df6240846c9ef310442204f6387f601da0aec6690ce60d5475982a905560572758c19f027a1bd4378c7e10de11afe35f80588ce719a42dd823104663ac2264c67309913cc608680769ddf17442fb46739e62273c33989c10cbe024c7bc84e90f2226b435b85c71ddd3cc627584c88f7f1efc2d544c98992024c753467382a219a433984210ceb137c26a46738ce6273c33a8415135a171c79886b71e7b1f9433b4f318fe6213c4288f2f0cd23cc41ab836f0ce6273c26480931e8e274434a86191e7919d642788511e5e19a4798835706de19cc4e7865b0992024c26a84d909b618644d685c70cea1f9435b87f31e8e1a544e84f478cb618f43474f318cd216ec1188eae9e5f19a431282a905563d1c26c44c9899227041be8ed18cd2137c0a884d509a616ec31283568fcf1ac43f346738cd2137426a84d30b62184479844c99ec6274426481370cbe024c3348673044e0d7c1aa83530c260aa415182ab06de26447b38f2f09d63b42797c7f70d621e4c428884f139e3de476c89ad01523d142e9848d088d3b6632f85c71e5d19ce32f809312723b644d684090b961a944e786730fca1adc3c88eba9db3197c26481371ec6274449c8f7d0ba23b627bec0930cd214d429b85b70c46271c4e583550b8a18ec2f083630d163cbc4e74ed992723d8c4e884c9026e197c7be8ed9139e17247978f6e9db313a433483630d0a184c76c4f7d8cd217944db84111ef708b42de4f63899204dc334822d1ec53de627489ad1eef102475d4f17845a3c5a7bac0b908dd3d860a48f609ee7177c054825c89931a8c2644ecf8fea1e42264c0930d4a273c264865f13a23dc43c886b70fca3b3c7b74f718cbe131a7b7c0931edb18f434546918cba1a427b5c5e50d213da63f387e90e953d9e31f868e8993196c3f987f70d6e1ac43f2879309923d962cc866c9ec70e041ab861b1eb93d8633482a306f60d427afc66906fa0d5a049c22d012627442778f178cd20e0434e861b1e2d3d7633483810d39024e334837d1e2e214442782a905563d74049841d138213d44db4f5d8c4a13bc33484f31eba13644e0441d883a10640124f5d89e6056c4e04f5b8cba19b47928f598cba18ec2f0868c9eaf085c2c845658a5e15927aac5c70ced024e20f842109de19a4428884f0126009424b8f3c9ea70dfc34b4f51870a1a5a7a7c20d040e154a3ccc6b70f7616aa359c6b30f313d362e38f4b89ea197433687e50d6e1e4476a4f498fd21e4a0aec4211e8d024e049815d1e8f107c0124f45882e104c0124f438d163b8677087929e831ec43fc4f3f8a7214ec0124f3d89be134a79dc63d09ee1a2a79cc7c50ed53cde1d9842c9e6b139c2ed86829e6719747974f3186c61a12797cef10fe53cb632e868c9e5719a41be822d1e2d3ca605c822d06fa09d2793c5350bb23bfa792cf130fe51ec63ec87b0866f0cdc2d54f23879215923c6c7b30f8a1e32790c5ab0f2e1f143df4f1f8152097a78ec29106891a2e32e868a9e371e443fa87669e3304cc19e4f1782920d5a78ac7911e271fd43f24f1181d6041a35fc7c30d7d3c3e1cf83d09e1b00dc046843501550b7e01a82070356074a16ac2d50c260b7a0a1c6dd02831f8c37b40f18286000c0a040ef81e203bc3134f0b853a0d3a784c29b06293ab63258eac9e0f00cc09780769def15a41fa8ef69e0b06ac0e84f0380920e9420883ce9e030824103825888cb11941d283ce9dff19a411385bc9def011c77b4efd808e082c03b4efb8446177c77cc4150b793bde0f7802307a53bd602483f500ed1c163f187049de7081c02381ab03dd1d863f087609de31adc777c7e50ce93bb6113825f02ce0d52775c6630baa18a433f4ee987fe01da773cee50cea1f9435b873b0f8e0d142d286089dcb16542cd8609068a05663e587d90e7d05560aa815900493b8e3fa873a9dc31ac43fb4eaf9d5e136276fce4118e210ac7224ec78a5a17147634edd853a0b7276dc19704da06522a8c5350aa13b661be83509daf06d413d823c8e9f19743a74ed58cba10342624ed38cc6176c20a86850c22135a3a7c68b0b3e131235ac6b50e9d3b462ee86849d931974768473d8cba3b2435b87e51d8a1cf435887f71da31a44767c5930cdd3b363fb8ecb8fd21cf2764c65d0e761fcc1a386050d1d3b1e0de85489d8b0d242cd866e9d8719743c887930d6e1ac43f287f70cda164c3454ec1844e0d4a3dec5ab0fee0cde3f487bc866b0cdc03883349d7f0a441a54ebd864e195a75dc65f09893ae63a48eb78fea1fca75ac5c90ce53ace26b862506a93ac626b8eaf892a125c0124ead8a6e07b42b94eab874a0f5a754c6490d39) (ReplayFast.packedGroup 6 0x1d6e3e8875a8e1f1f4438746eb8fa21baa36fc7d10dbd1d463e887628e671d44399471d8ea21c721cec79f07391e3e3cf878e8f071e7c3c1476d8f3e1db23cec7c50f7d06a63ec81a88eff1f643eb472d8fb21cb23bcc7d90efd1d7e3ec87a48e8f1d1c3af47658e8e1ee23acc7470ef11d563a387648d871e7436147538f3a1eda392c79d0e491c4e3ce87128e131e7438446a98fc61aa2394c7e30eb11a9e3f086a68e171f8438546098f9e1822393c7cd0c111c063e386088b571f042d5439d8eaa0e7237fc75307390a6639382988d871ca414c41a98e0206a2360c6ff0351016636180588d771b0402c46b98d760162357c6b900b1002635780088d5b1ab400446ab8d560022354c6a900113ffe1d985c30862025c12f8ffd836a15223c9c7f70fd21e4c2664f6b8cba3daa1a2c66106890d1e3308346869719841a546938cba1a4a266c65f0999132e32f84ca8a8f14b42a345498a5a152222ec04908b93fa62408fe89fc717447f14fd78ba23f5a799c0491e651fce33487f29d7f19a475f4f6584463d927a7c5351e9d3c460198f109e1f01247874f358cc63cd279dc5e51e753c2e3348f0a88cb01242324f05840e3c1277bc20d1ded07be02381ee87a701241e943d780920f5a1e8c04907a10f3e02483ce87ab01241ea4eab80923aaa34cc6650d311a5e33286968d37199434d46958cca1a5234ec6650d393aa63328ea883a300d40e844d58cce1352269c66709a50d5e334835689b3199c26c44d18cce134226bc66709ad3b4e2708ed28d03198c34041b38a7606ca2b9c5370ae504460228110815700c405541078066041a2a9c5350aa515c629b85708adf14dc2b7456d8a6e15b20e7c035039d075e01a81d683a700d40e941d5806a07521dec03707790eee01b83ba878300dc1e043bf806e0efa1e1c03707850d3e334834e86a319a41a843538cd20d4a1aac66906a93ad632d8eb48aab14d42aa45578a6a155a342c6630d091a0e33186828cff198c33f467d8cc619f27f5c65b1fd53f9e01a8fe69f8b174c7e24f958cce3e52353c6a700113fee02c81010dba1aea7fcc3d30a720e9c3134ff78c4e03e47fac5b70b6a025479f4ff39ad6386c1c88de28033006424c4ff182fa05dc04480aa9fdf17842b1445d88ba0e941e84fed8b8a06f411e4feb8cbe197454f4d859c7e0e446c2433382660cca7f4c41108dd3f9e02f801503a53f96022804706353f8e24085fc8e77196c39d4fe19d6e1e82358c65b0d613f7e2e08f3c9fbb1704337c65b0cdd3f6e397871b8f8a1c6a7eccd9b19ba0ac470d4fd7806200dc246844a9fab103475d4fd3806600d47e8cb0916d60ac45d84fcf890a11c2789c6f1027919c632d86709de312142fe44c789e6131a358c66f1e261ac23b7c7c50edd1cee778873a9f9b07641384fcb851e0ad27e4c2b50f4f1e9c3e2872e9f8f087c35b4fc5806200d4142822304b53f0e3d287d90e313f06146831f05e905660ac86089f7f06f45b54fbd83e62e227ddc26704da0d5a363c0590d8e027a7dcc4850bed3ede77187489f6b1f143d34fb38a02149a059c03b016515862f085608d7b1f4435e80589f631de40cf87470df93ebe23d8f939f2601627cbc0591f2e06fa7d6c5c10a5a0b6c0da85470cde3eae3d287d90fd53ea609580768dcf1f8437342ef85de1f263f487c90c113e760cf8f9d0dd51b763f186dc9f4f016404d86c798361aea0a0c1410d8d3e9624980769f47010c02382729f430bdc3fc87378fb21cda3e5c7d90f9618227cfc6f50da31f843684f9d8fa21be27cdc4f309ee29da7ccc37306ea27823c6c64109661e342b04c378ee6306e3f186c6971b30dc5c6855f18353e5e38286ba9f271af43e887749f1f010c13c47078fa21c1a7c2c905121201da7c1c0d500ed3ae675c83929eff04cc03b4f6d843e0d227b2c28504e93d4e7b28eba9e670e9c1e74f1d83f606fa4e5c6671396134a760cf9509ae16f424b8495045208940124ebf82921fce1af8ec08f770aac1548f448f6b19947a947458e8a1d443cd4093812613244d0478b8fb21e2a049c0930b9e273a3d9c0db00ed1e463a887448ed713cc7b640938126174c49c46758f8a1eca336c6611dcd024e33085bf1de21cec04989c10ed627443f986750a0a19b479d89b68ceb024c4e085b10b5e052c33a476b843e141c75f87911321024e39d821f0cc2024c2d7876b13a2140c34d879106de3c744c8476b843e19842d9876b06de0ddc4c887b50bca3e1405c89b68f6b1eec1b787b50ba226b23dac5bf0b6610247a685ab136e14bc05c8f828ed7087c39d8661068a18143f984f30d1d024e2e78093139d1ac63f9873b0d1b19743468605068919b62f28f7e81271ac44e88093134219b43f687c50ed61e9c2df8f330b3e16742f085e50ba217344d689c7076610b42a28549086203241f581ff0b0a1ed43e88f6f8eea11ea799c7e50fea1fcc35889d10126268432e863d06e61a32791cee30fc93afe14886610b6216bc75f8345026e0dbc26c89cb8c321a723c8c5af0f211ac626489a10b5e1a844e7866d0fd61f943ec87f50f961cec28186b10d6e26443c8c3871d511ade33083711e391ac62d283890cc216bc34e8ea90c62264414886088cdb19842df866c8993024c4e88503099113162978f228127024c4db85e5098a1e4c35887f71edd)) (q (ReplayFast.packedGroup 6 0xd0c3e451578b0e17da8aac6510939454e3ce8726a2a342d479644ff89fe40f28a7c49b1c71416e872828d20b545367da8796a297151421691498eda1ea234ac4fb0d29451e10981d6a28b0fec1e15143851a1c028a0c6a51f5944fe78e8fd4a27b0f243c6513b864a0dc47e38fb79f6e0e4a89cc29b0c4d44de10f8344a26b086419d4f7988fe3de2899c1cd0bb20962898c547225f1954896c79f0fa9419e75b868a9ffb0eac7fe454b8bb2419a07ac11101ee03d4313444b8a961aba221c44b0b62110a895c0cd1f6211da894c2a904620d52893c55f03b9449637c819e8a971b9c08544378a9610dc1de51238b6616ec22351218596041a88fc4010b22155c88ec5cd0b21446e28c85170bf944663168556a20f1aec39282808e07441c381511780ea42da829c10b000e076a271c4e320a544561fa83d4a0ff177c83f511387121a6a888c7490729443e1f086bca21b192c0f6856ea21716c42dd8258a213177418cc62b0d090c4618c861b0621441e38581dca1bf034486f41af835e074a882c1010006026a17dc30505f6189a881c7070d92026a880c54f077d43fe23183cea1fb0eec23f83cea1f7070c87cc1df21ef1c2c38146e38e121b8a87ac07b21e91b4e60d86d2a1eb02c43698c1b01391a3675b8ee30d1943ce3118617062d43c633090ef0f3a1d043fd868ca1df180c30390ed9e5a3b341a250eb8836141426c50e9841e074a873c21103a14396146831f05693d8e01b8f62a1c70fa40668faea1c3153c1e150df810e02aa86ec41121b713a481c50d98efe19523c7c78f0fb9435e31986550fb61f4c7da8eb70a8a43562c98f2ca1a71c043e950d18c8a433e148866ca19b3eac2a250cb8c0a0d12864c0e70215431e09782c70679431604080b0a1870fa41f18df0997700ac017802d197543061f48c20a17f04bc16e50bd85c20cea85dc63b1eb23d042b050b981f2009285bc07306751fa61f787e8a16b1dfc3fc50b3834606fa858c24d03a142be29c83d2a1470a8c85150ad82021b7437450ab8e5a0ada854c22d1e15429e1bf822d0f6a186c1ab50a58b8641ea1a3c28f068d428e1bc822d06ad428629687caa13f0e9c24c509d881210c284dc6330d1d426609b8354a12f0a8c1bc906ea12b07b418d5093863e0a3417b506f845a41ba1a7c22706be0d3a848c7fd0fde3b22847c1b5057942363199072a11706d42a35089837a151a843c28d0f9519963248664a10b18d43e5508384460972840c22304e941fe11185bca0fb06f415a507b8766152283cc1cd05b9412e1ad829d20951f460e687d09e170d6c785435186b60d4283bc3250cad41d620e85bca00f18b480350738cde3c9434750718c5a1542837c35702d20d3a836c4bb096941ae25d849ca0d3171c78e5067839a154a832c52f0c861f2a1a8c29d06a1418e3bf8656a0c31c043f2505f8d7a1b5282ec291068d416e3998608a0b30a7416c501986be406282bc1cd0bb2155a82ac5990cdd05760a8815ca0a7105481c50518efe1cfa827c41509c6135a826c29d0c4d412e11683549f273e4c23c50498d661ff434750478c663b0a822c7e70cdd410e1138f0aa083071412c4ed5882a3b5281fc3a3077540f63238694a073177c05484469d871f3c7618ebb0fee40e23a8c7510ee940ee33785930d151d3e75b874ea073167c34550378766170c24e87810ef63ed43bb8545096640d62ba83c50ad940ce0a88354a0633c94337502f873e0f3a816c66f1e460d1a815c3b3093a10b479c8780a05312ec7604fad89ce3eb2813c4010ad93d2e2e08f4a9aef13ac33e4c8d9af635dc2288c8ca04b3d2475d451f89d6147a811c4bb096540862ea86290cf91e1e32987870fa533b66bf8d77095633b21dcc5d70772154280fc7c90fed3b061d98ec0a03b1f9c3ea501b8aee195280cc22706a9405e3bf8794a02b0d6c1aa50138d76404638981daa01f12cc3c58794a01b07e435e4d859b0a383a805c5771d5f170c7574ec19d823dda804c47f09ce1492803c1cd05ad40163fb8f491eed39d62558e74a00713a42945001840a07dc3df4fef87663a2a3e7cf490fce1f3a7ddc6a90da53eb62ed867c9f2316c433e4f6d88fe10442354f678a8a3d4e24e8f518f061ea2762c41b1d893c7e2e38f771e3b3c543374eed8ede1e5a772c3b31d193b5626d84d09d8b137c2684ec1893a1de43ca4eb38b8e3d6a757c3b30a891fd63c584b28fd30e7c1e947e38aee194a3f0c4bb0ca51b1e01486c68fb3196c7d647d78cce3b023e8c6691dd91e36297878c8f9f196c7a947cd8cce3aba2cbc5971dc91f1e32d8ec48f8b19047c847c38cd23aca3e0c4f51da91efe2978fee8ccb19947a847b98cd23eea2b0c52f0ac1131e32e84c68f6f19847b647ad805a3c723d2c5df1e3d1e8e32e8f66869319841a445458a5a1512080c02b0201070601681c0838700b40e141bf805a06fa1dac02f0769026e014809a813b00a404e409f8052027a085c03d021502be01d80ae816300ec05841dd807e07720efc03f03bd076e01f81da83c300fc0f043cb80820f2a347c65d0d1d158e29785628efb1fa43be479f8fd21e8a380c7f50e011bfe3fa86fe8d831fd436047878fea1eb23bbc7f50f0d1cd63fa87348d5b1f0c35647118f861c42365c7c30d951c8e3e187228daf1f0c36b47638f861dda355c7d10d55) (ReplayFast.packedGroup 6 0x972947c71d0fe140c68188f2c9f4b12447d25137851e44da946c6ad0de604fa945c53720e9498e32e9262a0c718cc83150fd87e243f2871c12521c53fe60248ff884530d94114526787da499a941c63322e5481625d9204a2b3045c0cf45a78b4e456288fc219223d43be2ce90eea5030a44941527f8b9e49fa121c11f048548260619208a313030c8c4520787ce481a893c1f9224d406e31a901a8dff14c437f41a98a6606a2360c5330d810e76298839c8f8b178c3e245d78bae4a02914c2132451074e10981d2886f0ffc21b525b86d2496a199c2190665482e1fd920aa44f083491350b383e642ca8d0c5d523414a260979120a2db178c8b651578b9a455a858c20f2161400631d90008f7f18ec3df45618c7615828cbc3ef232d46761c3919ca50f0fe48d550578c5a415a817c3ef205d11761f8845c9e1f0fbc7874f05806a3c12942c0b904f14a0e10f83770689498e29787bd1eb10a861509262829b3d143dd814d06a941fe1928654886b41fc21a825aa50313b48d05083850a420a93fc36b0d3e1a0a93ec36b0d05460e7718344877316341dc42298c5a07343d291830452089401282a102060b7293dd21b0ad949e627a84cc8e8b1d141a550ed8b26166c87652778c9615ca7bfc2151efd49d610781cea4e70c04088527187fa1302937c5db0d0948a61fd9228a4db01d4037824d2162006c055526b83460702934c5b108dd43861fd90e083a7153c0e95267840a049c35e52658ba617ea391c7230df510e606c84389dd3085c7745263853e0092930c02303a1497e2e3840908594136334904ca4bb0e2434b525b89da0c6277fd0191dfe053e0a79259829a3cfa301c407085918061f883d08b57180c30085aaa4af284c7568aaca4ab278c7568a46a4a708b41a9519f8baa467a928c7ff0d21493e3f68fb50a91493675b8f3aa4970eec90d83a108d5492660d9216a48f17342a94439887202aa922c6bd0daa02ba921c07b017a0272808d0110ddd49060d181daa47f00bc1f186bea47b1134862523b80260034098923987fa01da91bc3f300ed48260409208a46300a408b92308283050404e50ff87e243fa91ac3f708720eea919c425013948c6066803d245f1afc130c6fb033d095e12b85b304c148b601083cea457192c2c852298a9e1642913c56903dd463e8c7819ea44b04cc907522387f60efa8cdc1cf2336074a910c3f90981487e09984010981487603d80aea4370e7c1f783baa4330324215809ca42f01f404e5215843201da909c07b017a02c2908c13306751a663248698a41f086419e510f8082443a008c00b002201da166c2cd057e189a882cc1b220948361d083bc811b08642c8408b811602342de520b8a9e0ef28c4c455016144061fd9100840f081c8c4520988a202c2903c39b0abe0f2a902c6370cae1f4c3bb84b6a4070dcc10f868ca40318fc1ba831f1d723cb2884c36722113ee62e68fb884cf099c2de51ff81b210cc04680aa8487038c1588100847708ec2cd82428a9b153416f51fd8046007c1df8073020d3e7608b80e71f3a042a8fdc1f30346070a8fcc2190422154a8fbc5d1089111a61f78469205d3ba606d8ee8a3eb020405751f3871a2f323cfc79f0f5d47c65c98391176147be0478f3ea3db011402390f2a3d702fc57751e995f604845ad51e784da3fd28f2c7610795478e2ee860f06d613ac34251e1822a038408551d384da2baa8e7d1cf18160f8c6104fbda3a63ef45ba4b0d824a047458651df89362eea8eec0350062097a8edc0c523b301f404d51d78a6a14ec87451d596120ac45b550bf866a42fc19d51d383fe07e45b251d1805e00b45b751cf87d60f9c6014f9783463e5a8e6d0b51eb12b5e06280cd15ad472e35e86b90d92441636e9104a39310fc1e051c7805600bc58551ada35a2bea8e2c2cb1825470e79c842ea38301b4035833ca37f01cc03a833ca37b031403e809b028305040cf51bb8a6a14dc10c859100e60cf2609c5350a76304a8dccee30e552be659c8b3305622be28dbc041007a2c928dacc35185730ac3288bc6a36710042c851b18a6a14ec10981d29ecf170c1d98f66a35f303424d8c2aa35b2d5424d8b5aa35714d429c83bea3531d4c35d50af8a6e42ba8d3cb7516220ac45e14ba797860e445d351a596be2efc1c88ba4984f1c2c3574c138422074a5d5cb63178e0e445d54b2b9826309c2558b2aa3470a142fc51a186d6467e3148684a33b1424754454b8c5a152a8cdc5d90aa14666096811091f719442a188faa32f0e7c1df5195825a464e1f984c0a323326c1c88c9ea31f1bdc8c6c6dd0201462e10581ee9e2304a478851898356073a8c3c61b0c2615441cf856ca30b155c1098550a307175c1db8556a303177c12f517f8bda16f20cec045008606728bec15b04671f341194f2f882a136c26a423382b608cc1ab47cd8c4a3cba119c5bb046208cc3e6517b826e1332831c3750f460c9483187f8a2f30ecc8a5517789ea3b0a833d0670fa545d63e98656a2e740c43455171837a416a8b7c5d1091a17da8b6c52f0f8945ae7ca85bca2d319bc8b3d01d0ca535b614686450e01355e6a48d6d0716355a8b2d01d0cad3cbe26c84211e5d458e75b8f8ca263171419381bd226145868968546a2bf0dd4796471f81360a0460d871ea2bb3cb42d08344a2b70c9c7e551598b4a))) (q (q (ReplayFast.packedGroup 6 0xe849a58735269e0cd450a8371064e4c5c1ca80cb0c7224b4498828f046a1eba952ca8b083e334c2ba85872602434e55787db0cea45b2669c5d324ca145424892a50776071c2aa47af97824b6470b93070fa6080c669865701fe12f4883477da1a64b7a39ac6a50e6a09ec1d086a326961984497893314de47e44c3821f0b961df454f866726ae2aa42e68e371516101c9ac85750b0e2abc29785e3066e1ebc8b653598c5a17342a985fb03921454952535787664d3671885451f6a4d1a3bec6a304f647e44c385cb04fa0e849a5821f0cc210249a68aa90b9a18b49a985750bde161c557852f0c6a1df49aac38b0caa39c63ea8f4925920d0497a477d8c6a14bc9a68aa9081224b44988661070639246b78e710722195471087db0efa1e742f190e2a6a7173488685fb0aa22abc23a8485075614bc2168a8b0ece4d462f18798a69b10241d98e310a8a1e843d48ecf0eda1e0c7bb842d093a13bc23a92dd89721482718c5750aee38c28fcc9330536174c1b282231f02097412c8aa9012e06d41d985c30a921ea47da876d0fb6427454f934d265d415e7da87db25bd3e061b2862d20ae152c0e685bf200e47e41fd8257014a3c1a39ac6a504f60e84351934b14de28541928f81153e4b741b887349f030dc41488639064a09ec33084090b2e3e0496ed2dd130d3e062e9836504462f84899825d0e022aa404b87671f014d3e35289d28e6b0a4431c8325126624bc9a6907f0fa61cd417a81d9053e4aaa9a6c365126624bc820c57520814d2e3528a4ca6931dfc96f42a7854e00929a3c7db265d4d1609b834aa64b3edc1b793249c6f106c27c92a5045638da9a1d10d15314d067a48ecb267f132c2d48348a67b0eac835533b883616f296cd2d90ca94ce61df8442a66f07b418953358c9607b418b525b8bb6496a640ce9708563202999d11905b64cc61d580fb09454cbe31b87e0a65b052c0ba477d863a0b1432b91190faa0eac3be849ca657088c7b9532987064afa993c4fd1e5f052c79747458e8a4bd2992c4fd02964c927dbcfb7226d4c269848446a64b065c0cc8f112647437c0ba5321864a4b7631c8fc70e7e1dfc96e531f8c821f2a98ec1d9063a0c4a4e5c14b13954c6e297863525914a7e2ba854a853f0a7c94f53198976127a98bc639051e19843a6874b0f963b2c2d286b6a62b0fe41dd531386ca4ace27492b2a5db1034265529f844a4a7a4e5c4fb09be272a21ac22325da177c111853520ae073421a52ed8a6a176482b92ed26213aa611581e903650e161c28ea8a61f44649878552a0db18dc836448989120efa988d0570a964c3e1fd83baa0f3104422349619e923b2c97a8a210f6e25822dfc62d20f10e8635286a3125e24cc558837d04663fac98689d307420a142f585f1130e4c2c0a490a31ebe285430982a924ea154c98743a195622a7c7f5837d045a24cc497827504e202dc0a490a31ebe0d4c50a86130c460aa41558639004a0d7c4e9822d0cd2261c10385bf0b7a0e842ab930f955214b48b8530d86fa42a2985c6390c6a2854718d10d155d31b6718842b18d93be62e88ef8a6131014265530781f605bc15b8bc10e5516fe2df85d10b9a29bc55481bd07664c1c2a481370f56428c39990e514294c1e2e885cd14de4bc455453058c72421a980c5750b0e4c02981c0d701554c0632a8635155d4bfe2e5879ca5fb057c165825688470e8421152fb89d202a40be504386b2410a036c06d00d60cea962d2c5139e0c7c50852c5864a4b1297cc4d309aa18942dd8354a5e30ecc97892f4a5ef3ed479c8ffea5eb1024265521380f6026c36992129c2b333470a849b1c254bce38087a0a5e345342a452ef88223dd2976c3a10b794bae1d083c0a5d3085419d47df8d6a1f7a973c1c900494b2e95e92cb07754b961d083baa5c729b419389aea5c327141938a9ca5bf18dc96ec4bb0cad4b5e96b89d1063e284a96dc131020d4b665e087d2a04f13048c99026a53b07b413850958c96425271bd29d09a12f065e08bbd0e0138ae71b8cf7095e38aa71ace3519a6126c71352d7864e0c944ca52d5808a010c0cd44998c6e12ec24e87830fba195c1c58ddc87530ea424c52d3953a13c454452d1953213c4542478f897612d43c78652a59f13ac8cf4f4f9e9e07ba966c0471f1d4b2e95e807507f6073c2a952c98cbe1f22963d07f0caa4b1619389929e2f140c78b52c386760b6a960c149257108ce0ad84fd04654afe28080b903314af62ab9185039d4aee0a490a2a5730a8c1bd83569ebf08b47af50258ed613cc81287f6a4df139c93752b78ba617f2820c5d30bf61454952822520814ad60f6864b221a0c4c2ba831d0ca94ace0548178a56315d40da92aca55f18fc75b8ee31e5a168435b4f338456079c0d94465a21a3ab41fa8f3308ca135a816cfdd0fca3b8c75b85c1205a0d2430285a11e594ab62e08546a55713f4954c4df25494a9e32282f4a54b4a8c0aa84d309aa125c2108024a547125420f84d0a0ff18e483f52a1806a019c019806506760b5285fd0bf05ad4a7e0e281b2a53b18842de529b82924a6614e90189ffb1234054912308863ff43d25297837a44dc8dc915aa52b19bc3f28ee306e618fc35b85a12061460e3f285a123054a4e11185d30b794a46756910d23030fd41e750dd88fe43720aec4df02b943a62ef918121d2) (ReplayFast.packedGroup 6 0xc9c9a0c7110ce14c963f58670a5f30d7c97c5321881210ba98fc13721451cd639a8de885f330dc23b42f786be0572149c2f705f20a4c01f8c2703b94be626f815125f14c6e05893179f3e067a985c6f5033d050603e80c5028135be1c583911add42b6856810aa60f19bc3f593018efe4cba96ec0e30201463e071811d231d050e0a1819ea5b300ac01784a28e234d243f5429983b61c4414c52c7864e4b7a952c7eb0efe4a5e19292dea3f30e2434e43a18d460e843528ab0a2c3071c1df51498a5e4c7a89dc0fb026e05da869c2a51e6541ae20d84f909a9417623a842c8e631e0c3984f5188363dd2718cf510a911df6251909d01f6025c0b941c982964aac27e81c909aa16c498741c58842107c1508025038a0b5a24cc1e725550ee61c1909487431a9424c84e90d460e849a583b9269e38c49838a15064e0a3c24c848d0cc241742f8930b221a2abc297877ca0bb17442fd8d4d06da377a718c6a307724d3c24c83a1269613a424685d104f617ec6a6898706da38c41c78d669c630c9c94b913715521cfc3bf93009a9b02a481c91230886096c20991008773126427483b88e6b0e346a643b98d461cd41d0934b20ba0a144c3913b142a087c24c848d07722aa4718874d268d0ee6351905d0e6a0e849a58285130e44ec50a8289050e1264499892f0c5a0ee403b8331020a0e0c08681350622144c135819aa0bb1a8c39a8499091a0e849a585a7130e087c24685d10bf615d499787db0cea1d345548587155e45b454584110a023dd23c7c10d02691d362e28fb50e36258411f83ab012e110a39ac4990d460e849a58735130e12342e8827b0bf615d43a68a15126624bc3c78667082a38dc2208a8b205e4cbc75690d28f1f12342e8827b0bf615d43a68a15126624bc3c7838f071641746ad8d67065e0cc416380771ec632d42008d731afb126c6be505d814e02d406e478f953e12342e8827b0bf615d43a68a1504fe417409b83831ade4afc7ce8a8b0c6e13c43c7505da6821f5499749618b8a15123a6cfc720a241fa39ac27b091a169e1b280a922463dca24cc73509d612622cbc37120b9126639a851b0a1e0e84351934b0cc229bc24c934f051e165c9838a150b4e17c4142910d2616261c1b68aaf043e172c29787cb0e321cfc11f834b012e04dc0b98f111db5169e9838a15064e0a3c2d384df153e452498d8aa88b2f1a8c39a859709be2a7a2cbc6a309324d3c1d0934b14de1cd428d91f90b2d169e2fd92650b9a261c9528aa88b2f09ec50a92d90c720dc42e985fb0aea4b1c3ea8ecb0d6e169c82e44998d4629bc39a851b0a32143c1d0934b09be2a7c2cb874d22922aa42e6862d093217c414285530aa2261c0da83ab043e172c11e87190ef241aa24cca6f09be2a7c8a48aa90b9a0a6c2cb8933125e3e042fd858d0b1e25841b78f3102c605a46618ddd09361262798c199032e02d479851498766170c9a6474d8cc22854192863905220dc489d8393130e1d341b287cb050a2e4282bc3b30b8615145d1d1492139165e53784090cc209ec2cb8987043e172c9908a1526ae2aa431693530aea161c557852f0c6a4d544b0c587155e15d44c3821f0cc20e0c997852f14de261c2e584090fb61f543ce89610bc604dc95f8a8a8b2f09ec53789330ba60d942cb829b1f022aa41d985c31c62088c2a2825d0f52025c3b6909c8b2f174c13d8a150c720a441b885970446499412c91330aea06d4554916120fd1cd635286a307424d2c5d1934f064e1cd496e8a9f262e0a1482b5317a64a261a82bc6a325ba2a7c33383a126961cd45d1934f260e28541938a6f126624bc2e982231c6e415c5458aa90a6a4a4c20f8cd30aea161c9b09301155e0dbc3ed86350bc609c433a81d90ac54c1e1938371262e0e4a96ec6a307422e8c9a78327126624bc96e8285050e0a241b68e17237e4d7296ec6a314de2e8c9a783270e6a374419a91f9a60e415c5544ba38e6a1a8c537935b126624bc1d0934b0cc247e44c3821f0b964d5c55485cd0c5a2e8c2f885f5221a154c2a88aaf036a0eac297823d0e321c5c3bc8ecf25ba2a7c3338e371516101c9a852dd9eee39c624e84ef25b92e8e35183a126964d6c9ab8aa90c5a1734499892f0cc22e8c54f86671c6e4d6454585750b0e101c557852f0bc61e749a34ba3a6ae2aa4330840917464d4c2c38aaf0c6a4d8c6a6838d1ce24c029b1c3831bd14d861c987df260147e639a86a314de4d6c14291f8a6b71a8c1d0934b142a44ec4c38365050a377a39ac6a50e694a962e581bd0766456c3d38548a2a72ef43e547af829613f426947358f5e1a8c5378933125e0e849a58735269e0a3c193827b0cc24a944c3836d043e172c9ab8aa90b9a4d6c54f86671c6e2a2c20391530b0e4c0455787db26bf14bc2f1879ca2a74c2c8868aaf0a5e178c8a9535b8b9a29bc4c385cb126624bc2048e1717c246fc8e0935b0b1e4d767838ff0a6b74c2c88685fb22a62abc24285e315154a963d786a314de24cc4978735269e0c9c13d85d320ae2aa429a9307153e199c71b92a525254c1e35183a126960a3c19393072637161c9808aaf26361f52983c6a307424d2c1478327221a2abc98d87d525bd415e19383b30b8638c482b85448f5f1a8c1d0934b0e6a4d3c3d792d9942a18e419a828f064e19844c3836d1f8e2ebc0ac47af8d46)) (q (ReplayFast.packedGroup 6 0x37422cbc6a31ffe4b5c19a83a106a219c43f287eb0ef24b647718ecf0e5a1fb438d8f391f6a0cfc335857f10f627b44ca85c70b2e4dcc8ad828f026e0adc8a980fb01fe28242e68dd106da25246a98173043e44dc04b838f047d37460da823504460a1412d8259012e05c484e842f1ab637441d780cd03f6441a7ffc3a10d460d4433887e51dc63ffc8388a131f8e2612838c3a10d460d447ff86710fca3b8c76787ed1e72196c2bf89ed1292171c2cb9373026e41c4867836f257e4d244fc51538ef2196c2968eaf07661f2c326849ca19f087c3f28ecf1eee1fac3bc87f10d6a3b8c3bf87ed0e363ce47da8607068a1e741458605219e454c504862d22c20c7499981b5047a09ec95cc5fb24b315d499751618fe21ad43f5877f07264e0432a5153a0f63abc1d9909d093a08e43288392a19f13bc2d885cd1eea28244fc83b308a6180a838c4750bd217bc92f83ab076641c45044fff8ba60e841a886a30ce21f9477187ed1e723ed41b290cf14da284c9b986b704363ffc55382852265433e1d086a306a219c41b285d30fd61dfc3f68fb504460a148998259036a433c28d92650aea41fc9568a08a19f0a145f28be31ace377c949838f25d6433c72889ed076628222bfc371219d0d4635183a106a2496454e8a3922a625d475a87eb0efe31a41d092590d460d4451c937b0afd454e47588ef091a3e04970822709d24ae405490db06be1e9422191bf082645840a6457f94722a7432d8a010c720c942bf89c5066a0a3427492b922a625d43f58eb4a57313a41af8e168aff28e47c089751d6a1fac3f8877f0d6a28042e8848d0afe4e0a92cc35124b21a8c52583a125724d1c4d252b98d46292c1d085d1091a4ae44ab8eb50fd61f943bc8ecf260a4d24517530589d2174499e8f78a573227c44d822914824c4c9848fdca4b34c141a841578c2e0a8c1bd92b902ae3f9492c53058742174424693050ce2428c984c7e51d9e1fac3bc84e9026e132c7b8840509de11041d5852109721272982c4e91fae19a41d085d1091a1a8c986833525ae2efc3388e170fca3b3c982930906de08b41ab85bd05161eec5e0892b0c7221f2984c33525ae0df47105305826e05949844f8186b6168e11382851ee50d4635183a106a2168c53692e32681168e1a883a10d46171c33787eb0b461dfc54e8c69a5c24b7a5a5c12b1f0d0d461a886a316964dec5114bbd8aea4e225a5c6a306a2168c9bd8a388b470e8435185c70cde1f9476783511eee4bd409b85a309e20e0c9b745a38b8e19bc3f28ecf263e4bd21a9c54b0be23e021a8c6a306a24b5c19a83a10cb619c43f587e50efe3b3c1a98a6d14be27b44d78639260a195c2d18bbd175e12fc265817116960504564435387421a8c1a886710fd61dfc39687ed1e724b5c19a8c690cb6171c1a98a9d11d223b450089c50c7241fc982828d21ca195c2d18b4b056e07fc25e849b018a10c21a9c3a10b8e19c43f5877f0e5a1de43f68f390d464b5c19a865b25b20d4c525889d13c6269431c907f260a0a34872865716960adc0ff84bd0936031484e4353874219c43f5877f0d464b5c1a992df142512f625e938486a70dbc1d086710fca3b3c97a81370d460d4c7e6d2bf16074d24544435386de0e8433887e51d9e4bd409b87eb0efe1a8c96b83350cb618e432b84bf1f9a08b48378353051605c40b787cb16062d2c5648eb181c601f40628eb09f9b18e43f28bc11c2b0a2c7af435198d20dbc351857f06a242a4511457f86de42a451c43518742171c33887f10d6a1f9476787eb0efe1de43f68f39055a0dbc35184091eee4bd4277813706a2292c4f183250c7241fc32b857507da066425c84bf0afe08d486f8e150a363f341cc9389213a128c04c918ea7130eac1d98a410b9a41c27e6cf391f6a09ec2fd85cd148241ec1d98239213938560bc852102ea11d42fa82c705a210bc6e882391b2531a6351938925ae0e8433887eb0efe31a496f8a6c98d31a8c96b83a10ce21fac3bf8c6925be292a634c3a10b8e1a8c96b86710fe21ad41c9827b0fca3b3c3f5872d0fda3ce419a8fcd1402265497a8e15026e25241168f5f06fa0a2c1a98e21056a05c411c8c68a54f4b7c54e4fcd874219c43f886b5072609ec3f5877f0e6e1a8c96f89d1051a4a9c116837d1f9938562e9822706be097470b809702da146484e83ab1c294e261d086a3261a292c44e88991446278c2e383250c7219bc3f587f10efe1ad483f865707da12fc1ca839301964e1e101922e8aff15d42e38899113a0ab44ab854b14820ecc2bf909d24be128c06491caa70b12fc9175383864a41fc1c993818aea09ec2fd537f888e122624484489dcf196c1b882910c8a3b9a9bec5b50c4d4dee1ad8f60a6f307b454c52ef8a024bba9bbc0fb02e9401e1b29006a6eb04948de53738b52102435b8a008b2f165c97a8a00a6e3196c8a44465a522119495146078b4a181c1a246c58d4e1b129b7d2bf145d4db639a8dd0a6d700c40198174a02b0a7480a536987d61af29b3c3b30c054d960ad92b8a6c706d483d8a92a6c315d41d5855088ef0fac23b434f85460de41a752ef88fe4bba9aec37d257d4d6e1af835b12754d6608f849e8efb0ecc3be5357a61a27129aacf231d694d4e203879ca69f0e244e5534d808e01242b9534b8b76096a867c639219d4d262788fd4a68f) (ReplayFast.packedGroup 6 0xc7490243418536041419882d884530fe41e141c9806e00d42ab41c5a5ce4c3a0d3c3812151057631c907681cb0e84351822901ca057424684db0ba2105422380970882249c4958667015226142e48eb50fda1c6c33a81a71c6e292c544902f1dce087c92b823f270245b20aec0e504521a8c1d08a6d02ba292c2e3866f0fca3b8c3f6865b09be07144c2821f1f8e284c0a5906b08ca2a24556840726bd071632d85c70cde1fb426f87eb124e24ac33385d31c6e2a24203814b0fae107c7738a1325222ab4755852f0792178c9b88d2f06861e720aec3a101ca1a8c1148a6d0b8e19bc3f289271256137c0a8815d06b627448518a1325ae0cd4322828d1781039611486a3074203940e281c90afe123426d85d1082a111c2208fd70cce028c1a087eb0efe052c8278f950c4a186424a84971df208ac0128045008e21f418b831d25bd0d063338eb51fba20cc4be8535076e3be41158155004a125c82741c9891a138a0e3c4fd1da9071611486a306821f1418e8325038a06744f641c587421a8c0e283510fd61de43f68fb50f8a0c9418e83410452137c27e84d326d618442cb819d038e4b5a0cec4df09fa134c30c862526d60e0c0ce84990625071e26f84fd254621f40e48a08838b1f1411484df07421a8c7e28223050a16fc7d187eb0efe0714971836520824cba0e2c3a10d461f142df87eb0ef21fb47da82290cce137c1a08f952526107c11182851f463f14193831d09fa4aac269801f0c2218942cb81c525ae27240e38f328f8b0e8435187c50e220d423e2c22909be0d048358f950742199c3518fc504460a149498fa3083e1c447aa866f1fba29542ca8a6525be334c3ed85750b0e19d43e28a68838b0d949888909038916fe192831d1eaa3f7497189ed14ca156e14d90068683052c11442998fd61de424e40e584521a8c1d084df068216fc24685d1082a3f5c22080e5034e255c4d28eb5064e1c420d3c66702a208b48b540e58756137c33382ad0b4e156c44f8eb51c6e12ec31b87ed0fd640bc51786750ef21dfc25092df064a0ca492a93710bc60f242b280e5034e0a622dfc3a10d4608a41a085be8c0704bc08345bf86a21fac3bf85bf0c064b1c4d246038efe054485192d725bd16fe1a887eb0b4e288c3bf877909764cbc5de849c8b4f054482543418452137c35183a10ba60a142df85fb0b4e15d41a085c7260d16fe26f85152546121424685ef0bea11d435192f90682226c44f8a2f0b8e101c669866f14821fb41d98f390859156e4ab882f10664d6c0ae43519d6a3d544b14341944622ec45f82f684531a8c2ad8341091a0e841a8833f0cd613a411492e1138a0a3c2d3836d12ea087c75a87eb0fca1cb477182b722760d2a2d3c5d1050a35342fd4229868213a4351855b153a12341d0835104521fb43f5871b0efe4a9450085a712ea087c2e4932f0aea16fc549862d1dad169e14285a6845323ac4778eb51fba25d41148a928ab71a8c1d086710fca156c767834125de2c0a2adc3a106a20d042ad857f0ce21744246833f0cd613a4984860306da396c6948d6702ee03347888f9d1a01180e27486710fca3b3c3f58779091a02a486d8443080a0eac7388eba8ab70ab41d083510afe19c43f28ecf0fd61dfc3bc87ed0e360d042e8848d0d464c24989855b0c06087c2e492ef150a41c431692591dad2a1697786710fca3b3c3f5877f265e15d42bb910d26922a12301d2ef1ffd156e2748ecf0e36196c4a492ef043e17244fc840d25da3f5427785210972127424f83ab0886025c11f827f231e2d746bc84530f390d061d086a30ce21fac3bf8341153a156c63445979d5e0ecc8aa455b87421a8c1a08a5f0b8e2a741a886710fca3b8c3f5877f0fda1c6c79c8fb50ab625d410f8fc71402165c7e68a930c5a496476b855108ea12141d5860314f13f3675785bf8aea15dc9a145978bce17348868a9320162a622adc5d306ca088c142913326c609621a0c3a10d4619c43f28ecf0b2e16fc1a0859707420d4435186710fca3b8c767833f0cd63f341b692b912c626bc10f828f268a156a95ccf7725ea13bc09b8383032e066478890df02e53f3633887eb0cb63f344d7828f219e29a4111828507064a727e6c5d30ce21f9476787eb0efe3ddc97a84ef026e3f1411182851f460e0c0cb8271021a078c7d292b88683165c1d086a30ce21f9476783410b7f29b497a813707063f321a0c5bf0b2e0e8435186710fca3b3c1a08f718ab604dc2658f7125da10142778a5522a712147ba455b87064afc9a48a5486830e841a886710fca3b3c3f68fb50fd61a8c32d8f7725ea04dc2ad836f0682454c86792bf25a241c48b0c5872219433e29790849daf17342fd85539dae154a2adc3a106a219c43f28ecf25ea04dc7bb84ef0812171c14d8ee30fd61dfc3c587ed0d46196c3038383257e065c0848fff043e0d143ce8605256a4b4425d932f0ab612da838d34915013ffe9a4896c9ba312ec9979361093916fe2e9859705360e8435186710fd61dfc3bc87ed1e723ed41b285bf04460a1412c81b51ba229941c192ad253a15dc5344dd18446174c142825d012e171c204842f08ea4ae22dfc1cd22324cc42df459787421a8c1a886710fd61de496c87e51dc61cb43f68f391ffe0cd496b8597125229b450989d10b8e4dcc1488fc721ca0adc4c280ff0ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c0724237846e10c22c2d1a90b0928767bb914d214927761f983d2933f123422147dd87fe4852241c3270ca911ce2398a1d09064c9c5194483890611cc50e8a43097618dc273925b133e3af419387d31d6e1f744ee90091451277679d84f101ca4e2c71f47dd8a0614045238f3b145111ce2398a428bab17948124473890612ec23987dd146612741d98a3b0baa18a46e887d51e923ddc27784f3148e1a8488947dd89061a947c8848288e7120c3bd8eb70fba28cc27e84dd086a4a8c5238f3b1452106c23947dd8f061f743bd8ecf09763ddc9a484f31452291c8ce815d13b9120e2418a44a7a7052c87544838906039424193a3148d1a661c38698890718f42418efb1465120e9938a1d1eaa1f9475b84df1e7628a420d84fd254611ce05c8f7508e6120c1e953d189e63c7a9e7c6330d154f363e787f6a0131a94804515f8c7e457a7cbc1f31f2d414e375870f20a54f2e062922ea7930fe401b804301a63dfa7cfc0bf22b23e7c8fa53a79c16332c24d8df6996f35d46bf849b196d2f261c78e24978b174424685fa8f871f0c07293c905c20cd41928b0317922f1432d832509764b7c1d087d5134a1f9c1af8eb512752f2607293c905c20cd45818a4d13a60d7c5e48986a0b712e424d93a6979324c449683250c722f245e2905b074206e471e817109d231bc6ae8a6f013212f29e4c2e1066a0c940728e1aa13342647aa47c385c20cd419280e509d638f2339c7c309ca19ca3ddc5d11ebe188c3dd8f7aa6b73ad40de935b0fd53bbe2408eeea78f4ab47d58fdca78b13c478f45538b9a4b8c2c38552a77717449dd53ab8f5e2a7a9aad3551f8d44ce111828506ca44ca99dc4090f391c0e0f98702977b197c5de4f7b8cd23dea7e6c66726753be63338ef8950b173454247af89be1eba7a8c63d1f99159631d85648faf17443eb41578b6e055a282c5051ea142262e29088886b1a8421a47c389ca0d8c0a883550c264eac3e1444b807e112a9e1c5750aee15b45574fc98b8a42240de8fc8a783174405482850446096c221922924c944b62e28577211244b480d443589ba10d433e860b0d2910d627d85b10d2a18642684423850a10d2048c09108454efe2788a809f2313ac0a584fd1f2149f62ee927ca77b123422384430826488c8b753bb891a17f29dcc50327114ede2ca866ea7630da49d853b58d424ece2759020a76313ac34053af8ef21dfc6e853ad8baa07229d5c5b10d094ea60548256a74f10b423a8526a74b052c0ca53a38a06444a959c13725654e8619a8e3ca73f173c352939d89d61a0a9cdc28524c90ef61cf83bca347174c8d152ff8bca4bfa963c7d50fa61f9c75b92c6a6a7171c9a946818c561a021e6c77f19a505561e68154a73312142808524a72f10048b753958d2634a627a8d28a727088c14282708e07068c38181c2a72302e4139500786ee18e480346938bca13d43494f9189a613543088f909e670a441bb8f32a71b137c9c6538f844609ca9c6c4fd0296093c291813102ed4e2e12781330a45093e29192710a490916122824f0b794e262749385891a14929c0c147016e06629b9c0a3082e111a9b8c3c5096d4dbe0948110838b173431681c4a6d743b481853639e4a3f729a8c01326a14d8639d8344a6574cac2ca859d2061089611281d2a6b71cb415a535180ba041a9a3c52d20c23f729a2c0450086064a855d0ab0fd54cf67aa93339e4a3cea8bac38122e94b8e2e692e2a663087c75a8f2306894bfe20392fea657196c3e487cb0fee1fac963531f8bca1a2a988cfc31fd94c3e147821f037a0d2c8dcd1b905754c263259034a60f12ec3bc877f09424d84997431986d20c62982cf0506214be60568278a5db3b8c3d052e78c560da433f52e38b0e17e22b1c5750ac51fd63fa87f8a5c317342a852d18ba6096a963d0d50cdd1efe2bb87bea57314bc9a845658bc21592952cf490fce415682a84caa51b1fac81ac63709761e2c3bf84b3206a4cba93fcf1102e549ee1479263a0c219ba153c4e524fd0a9615282a68e7b0dcc39e52599cc639ac3288e1aa4af45141e183f70bf549562e7869f0cf948162f28bc0a2ab172c8aa516b8d3e40820e2c1c90389181e1fb846a866f3b2c3038336a2bb00d401982dca2ab179420390f0a287172494a513b9dc644da877c5e124c542b6802868e8fe705241be87f2a133197c3f587e50f963b3c145909925e941e609b92f49e873d0c7bb507788124092838c4f32051413e2c3927b0aa12c0e14883710c722c0c3ea9296a0933394752849b1d15410625d9062a00f0a443044fff82b63d7a7e6c5e51e593e5624085fa8c1319743044f33a1da4a52581c6611d962c0a77dc4f31d85131e2799049098d3b4e3bf92b49d570e0c95a4e718c9615ba6a6c151214534be3338efa9a533b847ea4d0186e618cc32e828f0c11334e39f8d008c13334c30487cb0f2234063fc915c99a716948774c699cc6394c24d8cdc978317248184bbd8a5e10349a84bb986c60544769467382a219ca5aec4bb1c712c0e30387c8950b161c2fd47c586ca1f123edc5d1090241e2205c40b25191f5e240841108891f16142932a893312d496f8109093116fe24084112071165e1fb83c289330c74784449581c2045485643a187420572232d2df17720e821dbc3631ec10e863e983818c72450a1a8c3c50212) (ReplayFast.packedGroup 6 0x410413150438c263ffa819d00713e540b61b790a8a0074d8c7c64ffd9f1a1efe3fc87b18efe1ec413181550c26182c3df931d2035126613184bb09313dce7ee87e51d6e3dca613cc2703c13dce1b9868e9e670dd43d14efb86e63b52203c411091a174423584e9232e3de211bcf39080e08dc97f45858b5208da167c7e71fb9098e13185850b460b3a550cebb0d664242131ca4704c64c3451a42cf9542098c9868a4a84c72a840aa85850b82098c16780e5153a19bc3f687eb0fca3ce43bc8ecf1df613bc2808fd515113bee9c48a6d08120ecc381905b09393b56348868f0b42432a167c58502aa170494a82cf1cef168c4fe42cf8b0a05547ee87e51d9e1fb47da85c106e63d6c76a838305922a543e08a8285930554309910d0aea15144b785df05920b3c73b4ed58b0a05541b9902d026e4ca273bce4708cf126c66b42cd8b76119c13c42638b0a0554308826306e640b47ee81370fca3adc16684ef1e8d098e550862d0c1e182c0728e7714da1744246841509b645bc9dd8ef90882085c131919707f63b162b985909cef2a842c281550b820ecc0f1866f0aea1fb479c8e770b52087c216898508ea4e6a73bc155154216142e081e30cde1fb43f28ee30aea196c29686110d6e284c8868aad27a62a242f193529a5f0f7423e4d2989d23ff234ac6a30d292e8e24690028b0b18ac2c28ab11543182c51dc6a324b91c0e1d984a28c1b140423845858c1a18ac0aa8611261a29242c287031476071c54d4a3b950e179432e852d081a0dcc4b387fb0f3a17143e2898292cf13d47b54703a5de161631585850e0613dc54347038b0a18ac46384f3153516163158a6b02aa1834490891d0c22161438148c7890a14122c2c4090b860ecc32e852d143a3ddc76087970f2a3ed479c879d0ef23abc218842d0bc2128c0ff83eb019204842c2460d8c5618344c1821f261a2922306c3650c560a142e9860d1536166c10d815504b209740da80970f6a3dcc53547b587662e8c852460d8c561834524835b0c5618345248613043640ca306c62b043e260c1b2862b0436087c4c1860f0ba63f341b9860d252605546978a6b150e0a142cd910b036a41ec3d08eb71ea11e961b9902c8e071ebc54d45a38c7a3bea283c4f51a523daa166c4df09a5078e7578fab0cdd069e2748e6682ab055431681a7154e078c50287a50fca3b3c1c284ef233a141c53e8fd5151d069e3168155034e28f40f1937b1409069e316815506e6069c0f18a0507060b347928f58859b055431682ad0c22183c306860b154225bc0f682c9059a36fc3818d9683c7182c0f185a30d0e03943da45a383c618b40aa81a7154e231c3f28f5506b63ad453085a312f1231e31f837503c618b40aa86131d9e3adc796859f1ffe2a3c26581371ebd159631f8f3283c718b40aa81a71dce28f20aad30d03c6182c0aa84ef251a1e920aac1e30aca18cc0d3862d0c1e05544638f551d6a259c1b9866f0b2628ec796496792ce286a51dc56503c6055431982d38c260b4c3fc496792ce39da463c6330c261fac169c77f1d5505562b28633034e18b40aa8ec50bca0b4c3f28eb7118e3cb2169c5650c66069c31681551d8a45dc308860f1eaa3ad451d8e771daa0b4a813cf3b09ee405681a87f882ab069c2b281e30c5a05543f58f5525de28ea0aac4bb0c164d3431986110efe40d40ae865309e6219c2ba89fb0ade15b487581e902a915960f18565202a039481e50158a061592762ca27160627c22b2c62d1d8a28cc1be85649d8b0e0c2b24a7ba0d24bd24b7c6130c164cda2efd095232a3ab22b2d0a903c618b451985650c2642522b2c62d097628cc0f186130c16043407290271cc60b2499b437f808200fc2b242d3960627ea119c4e90152177c9de41e384660dfc0f180e50cc9078e119862d01ca2a8c1bf82d303c625f40d38eb50fca3b3c2e4862d0c2242a4520821f0f5e2a4c5de8a8125de4afc83c8a6483c74e4c2e9828503c617e42fe83ff0b21169e2e88f7a86ff0b4c119862d06fe42a4519437f8466182c072869685a708cc0d3862d05a60e0c1c48a3285a70de41bf8a09154614bc31c80e5045a169c80a835b152604dc95287d520fe15d48b7909914c908ce119837d06de18b41698f5912de1fda4b3cec309ea259a4b7c7e70f4b19c40d342d388e62c0c1c18a02846708cc8d481a70c5a184453d87f70fce3d5475a87af14ae25bc11183650f4a0b4c97d4a7b8c6618447ac8f2d0d1e2a342f284ef1d8a29ea4b3d2ef144d08ce31981a70c5a08cc5238efb151908ce11990a9034e18b4463c63322ee18441b987af146108ce2f086330c5a454c1198373144d08ce31688c5118e069c821823312ce29c42e484f322e5454e280862d235242a48a9841b06e628c28d4c6331df6069a804c3731e5a3c9679286709cef28c4697895094c72c0c23944998c161e2c3bf8498948b179427a868a8bab10342ea41a78c5a18ac5528a45155203940d38503147e1a6473b4a458c5a18ac5528a4506fa0e0c5314e779606281a531ca07160628fa522c62d0c562a94804862d0c5629149bd8a3e948b18ac3168aa50c6618441b98a63148a4e5453f850109e639da531c4e909be298c548902589e642b2804ca07160642a451f4a478c221eba522c7af1521290e92687d29477286c58189e6946728245818a409453)) (q (ReplayFast.packedGroup 6 0x16b430782d7176227340de91d5130a03ac8d4825e923324642bb8926a1e715d4597c5ad165d30664c285771301240e2ba85ad12062cbe07285f89207039448185750b5a17dc5f8824b16ee150c606890787ee46aa481c5750b5a03942fb821504f643cc17085350a6e240c4838aa3154e15e42bd92fb1832157c5c5830104d62cbc8d18af712fa3ad43f886b5063a2fc48638b1301c2045408586ed0d7e02fc1cc52fb8c2e188c30e85370c1e0fc47fc52f9829e0d52879c5350a6e2aa4557857715610c5630b8623062a09a4879525da4ba3fd2961c20f050a0742952c5ad0c1e35da94bcb0109362e621e8c5370a720f42946d1ab18152e9e5d38b60a4f3188c30782db0a6a14dc61a8b77178e2c4c15889cca4bb185c311826d04d60c4a926c0eb1fe948de8f88b50849714d429d824b245b083c0e8521586b60b5a902cb730a86301a8f7c5b50a6a16b429c83f7239b111c1e051a981423cfa8cec0f323dd46662bb8c34972f2ecc5cb839116a5460e1ff9036939b27444e4857713993e0e1fe8f82a1b343643f54d3f9a7e312c11c8d50a15742ac3375153994e115c74751138aea4b82655ce9f1d2a1144655510b8fce3d527bec049008610447be47e38c6a1f8a876c5e5279d191e323934ca1d7017403084c088bf16c422f85f6a19b0fcc1fe846a9f830fcc91691989f7718fc1ba8fc081633eec058415182a2137c83550cb80f64c6a84cc38f1c9d425617581dea123012491b46858bba1a12728c1d925f1336e7288cdb0936397a841c373226d41ee281907981ca444a839c4f31eed3bb620693491dda116a834c09726ed334e15d872d19a5410e2ba916c898b190426244d98cce4df426c46098c7a18220f5c1eb24ed1a061b486809d9b3b347a850418a12444a39dc73b069516ae2d58692a06f14dc29a8590a06b171c99046b1843e0dcc358479b8d661ff43cd87911df540b62b9856f074a4602813c21906710aa610981d084630aa41188356a04708e455f44c58bc613127f0c40d24f13cae1b98ee1a1da4dac8c1866e94cf055401a803305b51e1e0aa8067006a00cc03292c28c5b17349d741558c1628ec0aa462b86ca4ea21e8c3f507a1136e2e99082897f12fc9ac865888df17048668fdc838f071c22042cf8ba2123420a84db0881071e0b8844482ab18ac0e382cf02aa1e1c5374155838e0b3c31580e502aa2854316861317464e5c260807122de04cc09693350b21098e5338eae82ab098c58181c702aa18ac309846f0faa1f9c7958fdd149911be131846f20fd0b3e0aa826308de4cbc16787d48f0f11bc0aa826309763d9a237c46f02aa098c2bb81c71fc21e1c7708a688f0f11bc7f08ee10f0d3fa62dd84409fc3071c2ba80e522dd3c2631b90229dcb29345818a1488df182c315815504c6071c2ba8577155e15bc30880e522de3c2453785f70bfe16c4135846f15163b9427893aa9dcb182c315815504c6071c2bb8aaf278618b48cb80e50aea45bc5378fe11dc911be2378fe189de12ec31b90369e1305540e3862b04c615d42bb8aaf02aa071c315848d14de170c2428a8b08ea4d9c3b4877f04c6443494b8a149dc3055414c82629da704b49384787838e3b4c131930d14462c0c4f6838302aa098c0e38ed30c5629bc7ee930d14462c0c4f6860b0c6e12ec3f5878b0efe4cbc96f8575063a15b43c38f08896f042425b4ed3838e0394281903c8f3f402c3cf8560838f291c0e347b19da63d62345cee108e515862bb8560893327bc8038a24853312ec14c4351946e401c4ff41c78932071a164c3732061071e13187b1200e071c27984f713de0e0c0aa83510b820dcc7ad8fdd14e61fb47da82c88933098c1a887b1200e071c277815501723fa425d84f3090a3dd430683c509320a644f28a59070607b4166429987660a647aa43519fc20d422efc3830bbd1266319868a86a318ac13187b1200e27fc30983730706126454b896f1d5a0d4484a47b18c561ec47f0930d146d3ffe1ba91cd20fd3f8627981c68f63071c279826302aa4c347ee87eb0efe1ec494b89d88f630e0c13186330efe1ec47ff847294cf3eac7aa47bf86ea48123c3c10926e11a2e2bb87870ac112663df8f5885a70904063823c838f098c31984991fc21a2c2f290691d86299c30881c705a64bbc4f74fe182aa4d8c24cc2632082098c53386330c56183c30582d3093228342e88fe1204e1fe44fb868f08223dec7cc449984c640b40aa42d384c60b4c1b9909b0ff218cc1c1849885a7098c0aa82d326f611cc816c5771f1a1dde98087f885a7098c319877705a6426a7ffc6131d551dde13186330c260dbc95a8ead0fa60f143bb90229ffb28b480389f69fc340d45064ee1a00e28323a7cecf0e9d29167708a449da73f848054a678c26299c7ff82631da641a40aa862b1ffa27ac83889fe9ffb4dec533ced304c605543158a4714ce28848388a3694cf291c1318ed320d218cc31583731ffa0e0c5334ffd93d642b44ff4a6784c618cc34787f90efe3b4c31586131ffa4ad453390ad152d3b4e0aa8fdd20d23b4c821815504c63dcc31986110fd61f943bf8eb71f1a1a2c347847306de4f4c2f286330c264ad44eb4ed39da6098c31981550b8240b48394ed382aa098c7b985c120d218cc30990031d8611cc50c89d91eaa41cc3f5836f1da53dce3198f72a0d3) (ReplayFast.packedGroup 6 0x75495241ef83aa055c0a78537141e14d450481ef2332284a0f7c1d50be615d40ab8535029e28242e0824b03de09ec43b887b17262f1c5bb8b8b1fba308c0fe81a30fda1fc47da86b50a8a0e5c1f18123019a404a0eac1d50be216dc2d681570a6a053c5048379142a07542ba82a91fba1fb47da92ad036a241412d8b93171d24160ab8535029e28241bc8a1503aa15d47ee87ed1f6a4ab40da8b930c46183c4a485f12112265461582da86f307548f1814f02ae252415485750a6e283c29a8a09142618d48988904855307540ab814f0a6a28245c986230a76183c5908a1523c6252415482d706f12c862ba81570a6a28249e381b50be22c820eac1570a6e053c5078535141207542bb8a1283ab055c0a788790a6a28245b38a1523c625245f681d516ea06f4482c369132907568f185350a76092c48281d496cf055c0a7853514122fb47ee87ed1f6a4ab40da8c1902ae14d45048b930c46183c8d387d913292c860ab853514122e4c2db86230b5a183c12c82d712920de67df8994829f053c1bc8ba716420394142824b1726188c307836d05b605840b5810314ce2ffc5b391e6974f0394590814f04962e4c5d3927900662ba25d3cb210cfe01a457441ef8a6e14ec10481ee95d32ba402385b706fa3e3c5744b679266227c9aa883296432e4c0728baa95d3188c77f49cd94ce215a482c5b71f46188431185370a7614e477982d104e609c405b818b030a42e2076c0330a7614e404780ed00490de60a78369029e2e4c590890506f227345d5437997262e9c8f18b9306f22f0a482c53523c62e4c29d81d516422e5c5d9814f16ce2414574827b06fa3edc5204ae9972616b42fc89cd8cf62efa482c5351212241429d91e303aa2e4c0ab86210b6e188c29c8ae9179a2734139808702d60594012818b01f12f365c98ba6972f1f0c4e84b2182ae4b5a574c5370a7608340f7414f97262ec45e6814f0c1e478c5c981570c464b5c88f82d6829f2e4c5d890c115d2053c7e98b96829f2e4c0a78bb12182215c5cb414f8c4616dc1aa8bb12182299c0a74ae9a35246bc5908b93176243040c0818b167a48dc5a88ae9010209a405f8b7d015e1b5438391b513a626948eb8b6b26aa42ca8dac6230a6a14ec3078a6705ae0b64858924ca35f46a45c98bb102ae16dc31185ad0a6e14ec30782eb16fa07bc7798f0105ae24ec4e99355134946a65c9831f1761430602280472181460e58d8b2d0abe2c9288fc25f246d43ce0a38f3e96cf0c7c0de8b66a1832c841758b7c97272e4c0ab9117235542de85b83ed07d6307285bd0c1185140de21283c0a047062413c4fe5a49e3f727c2cb6f23f62e02785c5370a76462a5c9c0e51e162e4c0ab85ad0bf24ba40978b109e172e4c0ab85ad02663e1409985ad1e153e1697485f89e174ba428e85fa9dff053c7af4c1982de30c25d0d29717412e5e2db862325f12e4e29b8157043214d485b859096e727b45368b0314452cbe84492ed226d24661f4847c82af055c35289189627100433f4919a54a055a417c219230519fe10b903686f314d429b8c1912f90c562d6860f0cfe05c433e425f8a6a14ec916415781ca055c18a8c3482af097c0ab85350a6e08642c89183105e10041bc85f1162205b429443798432460c2d68378905f14d429b821916e51116128816512310de607285fc84bf14ec29a815706f220bc197825f03a20b1426d425f82ae0de4417832f062a14d429b825f1626431c5f6859123060fec2224acb959e2f4c2158bda888b16d42d6844516d62b3c5e98bdb0856258c11c8acb17252c4e0ab83151626039429b860f165e447c61a4b2f8a6a14dc1fc808d18692c4e5978b1296e70fec2c84b2f8a6a14e48d583c109d247ba589c0e51621097e1bc882f0b6e16b41b2825e962346bc589482f82ae0c542db85ad182646ec8df882f04be096c10a8f87218e04cc5888c2909364a32417c36d17d90de630b862306f2428c7f28b2f029e3f144174b2f8c2e188c1bc8fe52146055c2db8535212e3c2c0a78c1310ae24140de8b7282af2cbc91b8157171f05c48d24919a1460db20abc9190c46183c5978c2b05b648dc2db85ad04b60db40ab89cd171e2d241c6837b172d055e4178156985748dc0b791a4971f0e448118b44965f0c545c78b2e974f17c45e34b8f850a24648f686230c1e2e3c1b68a6705b60584081816b24b92e3e8f683150a6a428c84b814f1fae24bc482826311752cbe5f68acb8be22fc24e6cb8f16ce08e45654919862a24648eb91b1174d246629a853b258648dc18a85350a76092c1b282a9174d0c562ba8315165d240e0a78356862b240c48c8535154e15d418a80e523690c5629a89190aea240c18a812d050e27341448f84939b16b41fe8efe923343cc1438537139a2ab42ba8903123243cc8f68315235216b407285f724f230ac06d8129247146a612580e517e1273648190f3062a14dc48c91ed0aea188c2d6860f139a475c125820f05b204a47d28eff81ca17da4e6c9cd16d6273448190f30c46183c77f828506da0b6c0b78b729dff14dc48c8156939b240c2bb91ed0c46183c0da91a9242a14dc48c85b50c4614d42d689cd037a3bfc4c251a98a8606d448190f30aee0c548f685b50c4614d42d685390c1e46a4142836d05b605bc0b5937f0782301a8d4c1b50a6e24642db86230a6a))) (q (q (ReplayFast.packedGroup 6 0x112c22290b7012a075457a8ae515c20814016922f065b01041968aec83ab023c0ea8445824a048c5dd41d583aa023c22590b7012a16d429a85ad0a721b4c222815f23992b4e016802915811b4e363808e888b00ec5a18b3916660814016922e83ab023c22590b7012a16d429a85ad0a7611145868447207246ac030807503a22bcc01d86c70da62d0416385ad012a11149b980371e7e037c2da8447011e112c0b281d5231a2c22369cfd102ca2be2363d31723e9112e06691ea83ab1ae47de81d504d247c2163c02b005a2bf212fc25f058e063429042c78086025401b85ad088a4dcc79f8623235647bc31080f902ca023c2d685fb04da075212fc095011e16d429a85ad0a720f04223816b03aa0644290408f8da6025429a853915be488c4838aeb16b214d429c808f01921b1c55f40ed86e611ca047c25f168a09ac5a3808f250e2d6c0768b6116b20fac0ff802d008600dc29d8539058e2afc043802501be03ac58b811b08950b1e5a3803f16622d845ac83eb168a07fc01685350a7201f416386b9183648cc1e042c7a50e2d6c093811b169a2c5c78882c716a1023e5b08b5907d62bec5698abf01922bac047811f02422d349e48b5a811f097c5a2826b168e00fc5b081ff005a00dc29a85390d72306c0478b31206e485a047c26b168e010c29d8539011e46740128b1701be112e22582f104da2d4a569c5390a6a1b1e1e0843f16bd097e5b08ad3169a08144838b5907d614d429d8539250e2d6c0938aeb2162097c55f82350782465c064842516ae01043634aeb8b5a17ea569cb61120e2d6429a853b0a72084460991c503a20ab41628afb250e2d6c0908ad3239200ac11a83eb0b6e16b455f825d01924414172826b168d2b4e2da903908891bb610c8f068cff16b433f85fc8da7025437686d2956b30842288c1486ef0ddc0a746ed8a6e11347878b5708a21bb2417c14521e51ce6365809a8da7025436986ec8db31c4c36c46ed920e2d6236bc3011e151b4e04a8b5f018614d429c83c1084a10fc87a8abe8a5730942558b28888b14d429c83c0865b14d48cb431596560c5425284a916490c5660784af164d0bb6369809a85c703ac79f4095812a301a076c04301d9025604a8b0b02de2f4a154c0bf23e908de03e80c7013502565aa8237176e0e341c88bf7173209a404a8b8084e7170c8a54237846e301c0b48bd2846f2d5459f82e315a608dc1398c1b23b60aa45cc85f518190b8e59f80e305c608dc13986dd16aa047408082ad18262dbc41782ed03f607fc5cc85f318150b8e01f82e31e162e02176c237167e038c13986dd16aa047408082ad17a60bb45cc85f5066a0c5422242ed80562d5408e80cb245d08de01582ed170200fc55a8237173207d45aa811d065a1af436a9107046a0aa45e98ad30b6a16b40e3816521be2cfc8fa8aea855314d429d82350472439c5b7423796aa08dc575852b15a601ec13982ed17022ad401f832d183600ac08e82a916de07cc917452b846e2bac1768b81156a00fc196802b0a6a14ec8588b6f03e62f4c0b28b3f01022d5408e924486f3038c1bc43978b6a16b412881710882437a11bc2ed17022ad41cb832d16aa04745b781f304da2fdc11b82e105e22c8c1e8c12b25d10e5e021821504e6306c29a853b006a304c0e890b1055a08d4569910523b2045459f919d16450bb61968c0305da033c0618b9904d62baa196c3d90e710bb61768f0b06022c8c08a82e305c200ac35f86ed23c10bb629a853b05da1bb436b832d173209ac575921d01662b4c2268451216230045b783d103fe302a196c53503f62dbc29582de84e71ba413982ed85da3c2a139c02b170200fc1398b23022a0e5c41786b9065a2ad65808c02865b09cc591832d07fa0fc455a8c04960303345aa432d84e62c8c30b86230c3a14dc307832d180a3fe455ac4ab18010cb61398b23065a1444604482f8a6e14e41ec8739105e302c1f083d318011ce629a8537156909ce13987391731241605e921c84e724145fb85b704f6062c1394ab5811a473a482c36f0b6e09c439cc12b25d22e04170870d072e076c0d18b6f182614ae1628bd2872f07d40fc8b99120a302a196c5370a7212a42578c0513ba3002176c30105c2478459142e5807e07e435c42e3807e00f45c083011645025604a812316a902561cb809505da07dc01f85350a7608dc12f90b1046a2b4c01486b90d5e306c38581db000a026a11bc03f16de47440d19012812b0bb411b803303ee00fc2da85b70a6a14ec17582e516462fdc02280eb1e7e062c0c0809516aa2bac59f90b102460b8c8fa91d120bd0bb65808c0c85c702fc8e9423796aa0c7439c832d05da0b8c5858b6f0562068c08f91c703ee076401f8ab50a560e5c6068b010d721af43578f970e0a1dd43858f8503ba17c42e28c0b0abe300485783f107e6300c60290e308fa039411b872696032c042f88c0a96030f641f090af18011ce6311860f04960b648eb432d9616047c8e381f703b200fc5b781a30562076c386870b0e0a1ce47c2832d072e2414357857d18152b8e0708ffa920b17c46064397872e2e645aa838d017e474c5fb439781962d521bcc11d02010aa612f8235013507be05f80cb15c507568f98bb082af2c740758b00829f03940a78b93178e0e345b1414f972607545d581d517e2053c0ab81ef142a) (ReplayFast.packedGroup 6 0x143c6d148eb91d600cc01a842b120e14346d3849b1979241e01980351b5e126c66048eb806a00dc28585171b4210ac6d548d5806600c401a80371872313c62a849b18a2142c62948c180ca00c401a8067067213646264787853a1e1a45dc913103e21240de93c6914b08b40f6928490273f1440948a186ea0c941c945578b9a155a44dcd9f1b6210ac2888da8912718dc32b48578856490a1cbc397254120be3cf884f063e21ba3cfc325064e20d226bcd731afa32d21e9c3d320f6249c26b882f10ae0ab43cf831d06d24d04497485781ca019c032806300d20f4c83d84d70336249c42b833d064e21e6019803719aa38a471f849b1c7a142c71c482f81ca0f4c83d84d7072e215c493806500ce0cf41938e1a8f73048c668479f90ae0a6c4e6471f864e38d225ac49509691bbe1e484b28da721cc58188928d3b1a7458188890896224a34ec867089621ca1bbc36106ed19662608e3487a70f4c0a480e5214d136643988530646247a1e9c06500ce249c1e98f61212e0d6c0728857067a0c9c71e43d390f2249c1e987c289af21e44938b0311350bb603d80bd05da48721e9c92710f21e1c581829d11350b3680e8658839313a47eb419b833601dc018803709de0e140e482cd0fae0f4c26b82cf11d5135e01880370fae13dc16788c0859b22ec27984f7114a231c4504277a62242220e4c19b00ee09dc16685cd148e0722166c4ef070a0b341e988eb09ee23021e9c4f309e22352166c4ef22c202e400783d31f9d09de0cd8077001e13bc13b83d3059a13bc1c2819b00ee09dc26b84f7118a0ecc464803709b2129426088cf0b2215dc74344d98f3e233a26bc00f07a600cc01884d711d6137c99644d789de13c446a82cd81723f3a13bc383001e13bc8868ead03da4a4416680b91eea17cc13b446387663b1a225c62927590fbe1b48396877b0dac1bb439782aa0a6c8ae4377844617748ee419b89de010c022838303350d5e02380430b7609e217cd24308a20be2163c2390e3d090e1f783bc82a7054c1558f5e83df1b8c1214157818648fa09fc5c322f103b604783ab1621021e31992c70ca9012e0258009010e05c45a8408780122d7a027cc25009e2c3a03ccb5b15f6013e24d808e8097012c004804f00f2145c5af404f8012013c5ad8b17001212ac5ab4079819200245ac404f8096032400492fb16b1012e55f8009818a02fc0278ad7156e002455d808715aa12bc2558adb0a222b62004c0c5009e055c56b85f315ba02fc55b826b1586021c56a855f0096010c8ce80088097023c29a8537006a23cc2a18ac08013002401982c7009e031405f80b7156d0026062804f157a055c05f8ab704d62b0c56b85f315ba021c56a855f0086023c30b85b70c4614d429b817304962b042a1800911e609b479f8ad106ae11cc0c6810f0d3a0ddc5014009809e03140ab80bf156e09ac5618ac10346023c56b85f315ba2ae4071808715aa0e6c025802f00f2002435687550de60634903813f09e22b6a027c0cd009e055c047844b07560e5c5ed404f817e013c0ab85f515ed014e0d1805300a21c4c384875303be47ec1918582810f118c300404f809e010c0188087028a3cfa027c0430062021c79f815704d617cc29d85352162012c30b86230a6e013c05c826d0f721b4c30081ef031a13648fc8b6516e22db40a7855f01d907be06f808f0b6a18843118537162a03e458c8b1b164a460c0b681a30736449c23984d703de1c32300c5370a72180226cc6d302ae063497d861723f2053c311860f0c421364047854304d614d429b86ef17d22df45eb84f30abe2a32377c08f0a86021c1358053017605c412880ab084a1bbc3ae8713170e30440d191268ddf023c1da839b18211b4e0ab85f30bea30d20f7c08f005e14d429b81a30a861aa409d8a8c809f055c043804300623cfc3108623021203e413681ef01be055c1358043009e02ec08592fb0da60bc41758bf9176612ac10a812f1f062fea369cb7f17060b9c2558b79170a085491d41ef82ae09b40b5804304d614ec29a90b100a21bbc38981ef16fa14ec29a90b10062014405d82f105d62db45d981a3042a17cc09781dd00ee2ff41f8855f17f107be3898b7d24822daa0ead0110215055e06580cd0c42188c0f781d5173a010c04380311e7e055c0848ba502ce05b407c4157808600c40438f3f02ae03ec04783ab1742145c5d2444587ba1afa04ac3e10d7d023e04a9287011d0f0692486b886370c6c36b91b6811f023c04a85350a7213a41e0432d800a076a171c2191ec50b1e02282e2811f025429a853924460254483808e83ab032c0628ac483a3049408b8b26811f023c04a90b7088a07440ea844b156a0b1c5788ae1065a049401681ff00b21d6457785350a720f04212847c858f023c04a80370a6a16b429d8539058e04945868117164e03ac022802526e60f02163cab5011e025422281d103aa112c85b80370da60b1c7de81ff008e20bc59942c7812a11140e882c7007648bc04742c7805a0b1c569815f16652ad604781d50896025457a8c29024a067c37a86d1235602cc1f78ab48a5709e418081928637010401f8b8284bf14ac60841d583aa02548d580730a4216b430b86230bf609ac974826d031a0c6a0eac095088a074412f81d4888b01d48d541d18b6a14d429d853903a240e41e041d5811e)) (q (ReplayFast.packedGroup 6 0x4aba335c39f21f9196635193b88aab4c5c8c4454d81c20402270c3a32445136626c85691ff113660aa854c888b03342224277885609da244cd6b071a386a232c7e71d960a3c337859b0689112e31e8f2a8893002c2db8902882f16c423643ef989235e42158d7287a70494091865687833ddc8a68eae877b12042e8841108820eac0478f7a85b7055416d43a180161f721cbc02907810e0605f86c686ef07ec92043678052032435d435d826248821acc0c5019a31fa173d1230886096c2a79264852718cc31d8a9484ff0e441c68de484ef031490b41e387c60fac74041c9843e09dc7e4838b165d07160aa835905ad066e0cd8d71071635720cdc391179101a63a187910d661fc482a4067801601147d4406585ce4782031cf1d0995016e00e841709124dca01bc4571bf100ce0aa8edc80631a3438b40278c66195a006c3b30019003e75c8690801b3ad47d58ec68017009c1e9800b001a01940318031006e019c034805b033600cc80187e51d6e43b40078575221a23243eb82991159003e1e9800b001a019c032806300d2016c0cd863300661f9475b868f06de1fac3bf8027200614b400782350cd6197432a831d0f960a2c95a8a671175016e013800b07a6003402d829910ba00c401b87d710be3d2c167886280b70034192800d004e002c3888fdc806b3ad414690608067002c75a800e804f003c1e9800b001a18cc032806300ce01a475a87eb0fca1dfc75b802703363e3484d90ed06de0dcc01985750caa0c9c02d85cd0069016e44488f3114a231201ac035006e458488c8848806700d401b910d11e617342aa402787a6002c006800f1d6a1fc435a87eb0efe1cdc2e48633004e00cc192837520fe05744508f5b072a0fb4092820304fe16041498765007a0162019c035006e219c2e68555223215d43cf8654801f3f141e9800d0c6601940318035006e019c034800f0066206c2aa91190aea161c405881f064e3ffc32a880d0fa6066c8b140339f8a0f4c005800d0c660194031806700d200cc0cd8f731d86203c6a688168067002c2e0852d1f8a0f4c00686330cba2034581880f0f0e202c1469262801f3f14005800d0b9a174400782991021003e7e2881a801b002c1e9806500c6019c0348fc5104a3ad43f28eb71dc6003c0cd800d045a3bec446400f87a6002c7e288251d6a1fac2e4865d10de18fc94a8375111a2f043c3859d210e213a006c3d300163f144128eb50fca3adc76785c91f1a243429b800d11663ddc470800f119e3f342e688f903c615d48868f3310dd003e75b85e51ed6480c1ba888d26ca21ba006c031006e1f5c77c88cf227e2382005c00d0066016c005800d006607140e4806700ca0cf4193835d06ee2044006803307a600c401b800f102e1f5c40984f50d4a21e21aec033001a07140e4835d077a203a1aecd0107a507267e2880a838b00cc006800b072e0d9c92d8810801b0034019c00b039222da006c00b038a00cc0338065001a0ab419e81bd006a0d741938d8a86bb00d41938d950cf6364a019c3811165003600688b324b6213a007c5db006200dc007400d801a0e5c41c80331f1220da019c3d30c66019403180330062019c034900706e620d40cd868f0fee3b2c3db813709da05ea006c3d30c660194031806700d20e0441c835d10fe401c1b9885d03360a6c3478a670ff20c743bf8655203600321c0c4e71fad0716225800b1152071492d8844838b112c47c83d30cba0194019803700ce0ab46808327067a22241b18baf1c2633347b0849b0742219a007c41509c21122006c575221a22b2005c00b001a112c00788f91f161a72007c00f038a3f1441241c5801e00341d9806700ca0cec01a8037038a20bc42781bd1b19071601980350701003e1d9806700ca003419d80371f8a003c0e2880c801f019c032800d067600cc01a800f07030da416a400f8766019c032833b006e003c41a81c5864a1a94714400f806a00dc0de879f1b190036033806500c601a40cd844b07a600341f781c5076e1194007806700ca018c034819b1eee1e543bc87971f6a0f4c319865d0a5a0ecc2e18a1d2016151438187cb0aea0abc1c04465907e34044424381a21a21220e2c44b11f2213c4708a1d037a016e1de8824801f22246808844801b0fbc033806500c601a40cd84fd09ca112c0328067067a00cc01a80371b62338c7448e3b07660ac4422400b923e12ec033806500c601a41c0819b1136247c21283d30cba016c006800b001e11944728f771d821e5447f8779093e07148b0885312260abc867446580ce019403180690702066c26f84c1006600c401b8ea31d0a412428a8c808703247c1e986330cba01940198031006e019c43986d30f0e214c19c84d9070231ac61d8ac9093645d21c0c91f0da61e1c26c806700ca0ce4019803700d2196448f86d30f0e136403380650672214c439889b07a619744608381085600cc2328ccf0a363352232c49b08c90e0648f865d006e2ed4709838106be1d2441482391141230601b85190a2e38a42158e329137247c0328033006a00dc033889b0da61e1c19c84d9118232e46c6849b085636446c985171b1d226e032806300ce01a40cd88d500ce01940318069033600d401b88eb113600cc01a8907197e126c6d64907806a00dc6cf48eb80ce01940318069033600d401b88eb1b42) (q (ReplayFast.packedGroup 6 0x10404a48e581e60442470c5d11ef1237e24c8a7485870554161862691b7093498148d591aa236c10181f51b79236e46a8db503f2374a46ac1f7040a08046dd48cf840a4da2166c327059a19ba466ce9d190a10ac74548c9993611446ff48c5995611542278ca4901f203c6f148c18bc644f245dd00f2691002e021800a835b06b40e748b7840a00ac08f910e916704840928127195d22c662282391a7922b601591ca915703540218133074109160d5804707f6153c782824510364832454c65b24f5112e147844a914b06f47f68fc321491f261e487c90f1212ca450c28f0522265244dc9890522265a303c0d300ed0f0e023820d00ed090e121860707851e9e83e87a71d8d22360bf8172911716cc966488983b20bd631f82f490ff266c14689d890e7278c14689a4876f21cc4a8837d076d21ce436897d12f20edc8038383128921be3198482876f0edc43f8950876f0edc4bd886f10da25f44bc863310e521fe95d886e90e740241b985e126564b1c4bb828b25690ede1db836306d2254449b886d12fa34044bc43b790de13ac724886d12fa0dcc1db895090df21cc4bd886d12fa2514437893710f30a341ba863f265521ce4a2886f126e0c7c436897d06ea0cd43528e2490df42a4436897d12a2401c4bc486d94524e8a433c28f0689072614781c886470c8c31c8656909b0ecc7a990a48c130a3c3044847989635d42158d7a90470e0c2dd841d03ce4a1240ed34d121d202614790a0900f161c97047d1858a073a3c6c2150422095a34fc5cf0d3e17da35fc029018e1afa3c2c29b05ad1da6015811d01961aba0eac1f520a61b540578003000a0752398c0bd262e2412339c0b90329175e24f86570acf03ec18e82d889bb041416d4435811602aa0f2c1e50b1639c21dec5671de50e1e32f933a86c300a40178c7b18d6194463b435589d20ef217bcdb31b4a157c6c442a7892614a2018c031005e00ac153887f10450a9e4048031054e0d54492836111be0bdc44589cb06de0e1c868886c86c30a9c018835500520d8443988b10152039464243558c760d5421a88de86c313a41b04435a2ee233486e836190e622c21aac5e10c76202426f82f711160dcc4378f2d11ee1fdc76587e708ca1f1c42681370a9641ac2ba873080630a9c48e8355104600c4352836080630a9c48e803111be0d544118029005a22c43da85d711ed0d86273927c86ab00c446f835501ca2494014802d005e0d8445884e722de4eec810857504f623dc4b08fc304750d86014802d0f6a4ed447b43558bc200c446f8029005a00bc35283551162172c3da909d11ee1d9c775920306c10d563528f3506aa0d861b1888a8063173c21a89250bc213741b088230ed222c433985cb005200b41b1888b043e0dcc01882408ed310d449283551772222a1aac35524b621321b0c435124a18ec1b04731863223321b0c435124a13741b086738d4a1a0a1b0d109109a00b4015836111160dcc1478cd28bbb0dd49ca4319a2da3d0479d42b98bc20f2427b878c81df03bc96d42a78572236c43c891109ca0a9c42382b38b9e0c62153c2a7122e201c15c88db10f2244433984731a02242a153c2b3108e177415342b390f2244415c88db09ca055492a42a790f2244415c88db09ca1cc48cf88f1100e19cc239802d005e00ac14782b30e5e3ed476382a710391cc640382b911b621e4488867308e61394016802f00560da41b58847103a0a3c1aa89170bba0acc3978fb51d8e45ac47845dd864e242a1aac28f005a00ac8dc908285730ae42398355108e0a3c016802b25b21cc415d45d789d646821aac87912220da41aa92cf11e10d5643c891124b622ac014802d0f690ae643c891106c6219c2ee82b924b644243b488ab0fa2170c47842b990f22444433822706c600a4017802b108e0ae445580a909da175c61e8c7923fa43a215cc8791222219c96c87850e661dec767822706c600b401592f5026e0d54145890b064e0ae2433c87912220d8c014802f103a219c42392d90f023ed479c8ec711e218a493788ab0812172c2184867903a21e4488925b1156172c3b4c879122200a4017925b1156102421888670ed11f4614e87d0910b0aec7ed824090ff21fc75a486f8b823f747d5886e839b07346cc487f8fd61de42514879a5b21de49924873a5b21e0479c8029005e171c84e486f805a00bc2a448678ef24b62005c00b1f05218e0058ae890bf002c84847bb80161eea339c00b0ce52176005907490a7002c8be42a580160a9217bc00b05ed213e00592a89093002c7984845801638da41fc00b255520e60058fa4829b002c0a642a180160a8241bc00b1efd20d60058ee88f9b002c3e6482f80164a2a414c00b1fe120960058ff6903f002c7fa441d8016107240dc00b1e89205e0058efc9027002c77a40258016009203bc00b00ed20466318e03085637ca407cc730472366a3d9c00b07fa1eca222c0410889203632f87ca901713c477647dd8b864d9a2c2c59b0b09055e01d81568f6b170c3da47d98b864bc22a6c1150a99071614e81c48faf07cc920434182aa0d023cfc15520b11e1e0aa904c85af055416b42dd82aa0b7216cc15505b118be0aa862e8e9317449de47358cb64d1a1a9c5cd06a51c460aa87d88da7196c9a946c78b9a413a0cec14b03391a761b292fc8d1b35bc39a467b86ea) (ReplayFast.packedGroup 6 0x46e5ad811b162d2c6e01f803d16352eae0fd81f516c92ad655a898495fb455c57e4b6f88a22dba5d3ca1306e2292a588c1550c360a6c07a4b0f8b9a4af23a8c3dd07961d4423d4afd8bfe44742fe4a6b94d629ba12ecb11161e2bf46ac422584ae089412e4b998c66454432b4b5796ae28e204ac1f901292e4e96b8b55272a22ca5bec70f0e41139e273938496eb42d48764b4588aa431256ece9719c2126c741491796aa22cc27a92d691672df456e891686c32dd44e0403186c200c23dcc03f1b6d047e3dc88b3023d2c460928b10945f2d14517411f823e35625c7c455089e325208fc11f024632ca5c5c3750c7e3e848af4b838706065a5c0cb81196204846b24b81824a047466c4af598862bd46a14b7f9cc212ac6814b7d95ba26da5bbc1bd0b8a09025b5c5e509ea2daa3fec7fd0f81107e0ad841e8ddf19043774b7593362c0c4c64b71843e198495c4b6f87ba3e4a5b6c4a5095e33fa5b5c6331e852d8661f8d170856346a5aacb55131a0c944e044c586fa2d8222dc3c90ede19d422d8e5109892d9e19a8e2516ab0c9c5aa4b63850a4eea5b0c4fd1da102b6278865f0bc602b25abca9d160628025aac9c1063e27f23fec6b30ffa43b25a0ca75160627ba33ec5cf0d4a19f2568c52f15a10ea614d82da81ef03dc1d44243a5d6090a405d29f14811f1e09580f488430dd44ec40ad879214bc7ea880b08421e5c056821b0cea2d0413c406986e601a43e38f15267d2a365468a8e84e70ecc13949939326401c4e742738ba60a148d185fd0aea11d41394b5387923c225a6c983200e251a5a3cffd150d2d165448b0313f12d0e79290ec9507395c72a84a919f9218e8198a828f77218c1be85a706ae1eea210c40d1e424d2220fc86302a60df47bd82310842107c1ab802491e3398c68284a91cd102d61c18285016a23c25a0c1d909892cfe7ee866f0b920eda59cd1670ce12cce1c68d8296630a1495b4b2f812e470a596c4891c9d19ee5968d6883ab19ec18f9110818303040ea45b18b6217da22fc45f08d92cb670c83911bc12cae1cf920a965308440e7478d8f1a095c2c7c2cb067916362c7858d00ed0ec62be83b108dd2c9e1fb903e964b16c42fd4b23a05e3c0c8fb46838b9e1a0a590c29b05b117a694985e8963b16cc2fd4b1991b6093400d9274926f357c49b8d52962b42646f1424781ae091c21a4abf819a032c70049198ec6246243fcabf10fd2c4608d812719cd2c3e091811719ed2b0e47082e315852c2e0aa9138960303640444afd823233aa55ec5c915792bee5818a0c814b029406e4a6b944229ac80389ea95f318cc8338654935726b42bb89aa95ef14b4330828f25e63b1a404c66110112bd611c8d3a8d6317243584af19d4a343c2558e9295df0fa43c9cfb108f517a62f480d908691a4e20687930d252bb605f931721891f3e2d885fc890312043e78fe295d728045818a38923f286480389e48d1b1a3448f8d5a8cff16b433f85f686230e0c18843cd8c660dcc14783cd1d792ba60998f8695cb3424688855f19dd23c611188f123452b862f2928295bf10041fe85fa86a32a6c1a88a9e93970fe44e54add864a0c9c4c54adb9dca2ac217cc42b05f12a862f082c88f9f099c236469195421f3c2cf87f70d212b663c8925095af010c024847085570aac1a6885c95ab0a1c144807695a705243dd45dd8c7e1772568c65d0c76407c7c640b5816a4202564ca4f076629c2561c5d11f29123e2e8848f0bf92b0633887e51d9e1f0255fc291051e263255ec5c1076d2aee04783ab239e2d846108add24622cb255bcab7088d2ae61289322956f104c99c426584ca16f24bbc08101450b7e782836505bd15564bb8442814703342aa405b8146016a17cc3dd05f1228608e8ab6908b137c42247b9823a1ee2439c8a110e521260f9926a8fa308443e844498c4611223bec5c30ef917661c1884885cf17641734397818a0e5a17cc0c905f12ade06290ca908b199c422414d8b760532478c3c304e1066e0cd88f092ef40841fc897704512ad64ab8b031291299e96984f309ee29d2523ca4714ce13cc5188a8da00e27ea533d3bf1525291e53e84f1151d278e06680cb1a35231646291531955273606180cf193525ee4bd8dc692f31bd44bc836c93970ff4221497d85420b724bdc2eb1a1125e619f8f1292ef110c2ed9021088e104c1df48258c1e188c3108824928b25140bb4951814e05e24a2c17501520db20eac11903a9022604480aa806f00dc64b49378716350a497c38d1c2d242e075936e83ab0bac0ea407583c6242c917406f80ea24ba035c06f00d61302497c0710981249e09688e4923f4db4346838f1c41094e10b8606848f091c12985bc923b0fcc1ea4917863e27d2489c5b12695242e1f383e11cfd23e66ab88f907220e3c70e425182ea09440bb41afa33606bc48548ff9226032c47f491391fe033c0638c46922300ac0168029187124362d98fe884c3033401e8117247e09820f1c0cd033e1be437d86bd088a078a485c53b0c4d241e023820900ed1ee645987b8920703240668c4a91e7033447946078086181a47fc8ff018a033462f48ff988203246a448f99b9e0e346f348f78086034403b48f3817e329a008c3f7002123c66ea8d51071a37b2008c0d9002123ae0959272887304ac033832f022100460088438812b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c7f584e9037203a41b2929b16e612fc2048bf5084609cc50444bf86ca05545b984090b8e12fc2bf866f14f61fb43f581371e721de43bf877d101641fa25fcb730b8e174c5d38a4b05223d5433693610fda18c4321821b0c3a4bdc3638aa681d3055415685bd07fa16b443d89ed10ee284c4fc8949081244fc75a8a7b09de1fb43f587e50a4e3ce43bc877f08ea497c81a87dd07560ebc04c8a09100e17342a88a0f0aea2dc412d935f219e12fc35d821d01d21b0a2d6c5bd261a0ff45b98a2f156a3d5489f87ed0fd61f942778f390efe3b8c2938fc708ea292c92f87dd075616b452041b989d603942de84df1fd613a430087f325ae0cd407284e907fa06e44f689f91292102475a913f1c3638e43f684ef02de3ce482d8cd483730ff43e18a6d124a24a454489d1130a102414690ab1d6a44fc07f87ed0fd613bc79c87790e5a149c82d82b508ea12746ac81b9206a0ebc9e54601a5ae0cd40728b7310e628bc2e38f55227e1fb43f584ef1e721cb4293847524be1f743008617132a453c15b461790e61f0c8328aa70c3a0a149714601a5ae0cd41b68e1a896f00d426f8b57153a280412fc14920961f0a01ac03504be137c27484eb096e1804319836f215205241188feb07ea3b0c2778689032e042433887eb0efe054c1a48f5f27020094459828b0caa2e2c39a90cf0aea27c44f985cd230d1806300917706920dd44fa44b784be00d427486170c6612da30bc4b70c0318fc4f48f4d069227d225bc1491c2a4caa01ac4e909be097c25b8633067e13ac7f58149006a0dbc75f90a920de494c19a8b550ce205bc0b887ed0fd6047c30b871b0efe146c32a85750516184c313863306ea27944a1898d0f9600342d28ed713f500d63f986330c4e19bc3f28eb71e5a16742f28035069227ba01ac1490692259401a904b136112de52d89fd1eaa18fc1ba87e51d6e3cb42f28a75069305249ae425f89d2137c2d18421058a18cc34585a10b261794846866f0c0213bc3f587e50fe21e2c77186b5090a10841628633258e02e43069269078a097c4ec8349026e19cc25d84b68d173cb480487f722162862210c373084119fe93f81968c4f17242e3895a8c47175452946218f862ac230eca631559185e66a8d2518de3ac46ae460f8cca143c1c24601968228922f4c35b0f3d16f62428fb28b6f12ec50f45b595062db45bf45ad8f8641fc0aa91128b4f2a34518400980122c4229dc0090f8d091e00482468a7300242f442c380120b0a240c009090114de0048b0a8557002415542658012099207ac00901e909160048244886b002421a40ef801203ba29ac0090b4d0bee00482fa89cf002442e44d980123dea268c0092525022e004808a84cf0024133445f801245fa224c0090b79100e004862687fb17242e3896287eb13d43fe431b89ea29147ea431594e6455c53842fd8b6617da162c9fd0aca28d212fc3752705096e31a83290af61952125c009137e1e1c23941d18d162aba0d7d10d08e5053e3198654823718cc86c410389762ac2025c3e3009503b622f8470817b1f6c59140b38d4a139a047c0bd242500d632d8034811b0fd426c404f89e222ea025c42b0192486461b847c801300248758049008a040a004c04b0012183c33e4009809e002428e80ec8013012c02785370a722d7c004808d023627740258c2d1862023c60f83e30b5a30441cd844f0bf611ec3a887710abe1b445c3826b01662bca08dc04b0a2630ca046c04b0a6a14dc5898401174a02341c88bbe809f03b4351814f0096023c01783ab0b6a18845af8c2500120f94092804f0a2a17bc24285f509a230b46188601174a3e6c60891a5071e080c338804117c61aec3f281af0ea63adc9028f590b01013e02585370a721484027850107ad013e0258b5f011e03b41d585ad009e040c094811b0bf6100c56a411b809617c45d28391177e01d45f141038096097a027c04b009d03b6619804b8096012402280ed21d60c52076c04b00c2143c286867e80f3036c1fe883680eb0864863404b809601d428d816f17e101d602585170a3603b2025c04b0a3216b403a8b130bed01d602585ad2235012e025816f160a058c29d85390236040c01280b7103d012e56581d1049613ac31180ed0be2012c16d828506da11241348acf04b601d403c425b811e14d401f8b8916f22d9447d8b8480eb00245868bb4809707442758b0502d203b42f8824b161a2ec44128fbd009601d415680790012096c01f8aff231e2cd212dc009176501d65ad83348097092c4128fbd161a023c01783ab0c2e188c30e85370c1e0d945a591bf00962c6c55d8ff900ea46b20e8c169160a2c2428781d100f2023c1d582c51741074612d85ad0a761f442fd85350a6e02341fa911703a21b5c17e819683a30c6c04783ab235a2b145868bb1005e067c0e8922e84b716dc2d6836504b646c42fd4b098b5a17f2582c17102da2b2a567cacf040a07e45bc4acf978607dc5c442c5811e0e448ef8b04835f023c1d586170c42187429a860f04220b140d74acb811e2f7c24d8b08958b00245ac80cf1691046e788811b011e0eac5a88acb159e050459e41d18dee2eac60d8ac5173a09dc59b411b83a2046a5dacbb11767023c017922e9763023c1f183e51839209630b861d008e09ac36b8824961b2c348f44b5ba12e0db258bc21305ad) (ReplayFast.packedGroup 6 0x17047aa8d29115d1f8627790ed0ff21dfc31984bb1d791f7627790ed0ff21dfc31985750fc11f1e3d684ef0c8e1f1c3ee85750d4a1d2c2c387f501ca17948768af90fee0c943f38fdd10d11fd649988750bca0c9457c47dd8092011c2b847c78f8e1f6e35289228f8f191c49584ef0092011c3a5857110e2161c799936311f91eb651487ad0fb61f1c07284f1081a010c0228f3b0fee3d248bd81948fb71eb43ed87d111cd1f6e3d687c7008601143e888ef032a04dc0a4888709ee1cf23e8c043008a4e923e3c043009211c402e806111a61f1c46184df098214823e3c043009211c42d188d68f5b017403084c10f591ef63508dfc8f5b13ac290474b8092011c93b46b18bca1ac2350cc9908a23812342c325063e024a33bc3931ed23d52330c0d9015515e6193863708ca1d2c3ea857907260e542418ebd01960fb49c346438a121a1c83c44c98a3200d2059c64305ad024e33b89cf0992268433080931f2213ac4e0902124fa271c49c852d0b8a087c05985010a0626dc4e8840d06e617943de8f50816719dc4e784eb0126149423a8523097249f449c9021138e17147c889c10cf202cc4d64679881240aa33bc0930cee270427e8f2f0f5e137c0a589ad092e148c29284d50b8e4b6c7aa8475080a05d459787ec8cef168c4e88093274505461b1939c8127024c35189d0812719e433b89ad02a2268404989c10d0a273c7a68349136d1a160a88363134119e60a88f89134118863a087fb1da905460a886a5139d13863c887f10ce105460a88093138228a44e884e1135a3d342b289b7265226420a8c1371452024c4e0806913a1024e07286a5139e19dc4d685c70c42214404989a102a2214c4db836f0cf1024e35289cf0cee26b42e3885101260dcc42289b70cf3179431e90308cef1384072462189f6274431084e11359188627d89d109f226dc79d87f70fce1a947aa89ce89c3138499389c089c31a944e784e11272172433b88510fca188456989a08c43188497789b689c313a433c836b09c21a1233cc9cf21ba26dc56080e489c343744db840d10a205344d086790d4227441b984f51ed61fdc7a492b309990b0e2a784e105851e7e07581108dc7153437187ac8f0f01146448049194a12ac8758ca88efb00fc806446985d6050608b90c8814710845ab408f9c1a3544275846919e6023c0bf8d210146332c08e80e3028205c463280c500fa46f48c7819f046a0ab44bc414188d233cc047818b1629028e2348cf3011e062c0b78b14811f11a4679804519361df469087c702de023c703850d0a2e066401a82ff1fe5023e0b68c6508d233cc788816f010205042858e0f01461154091808f0f3e37520a0c47518ca382c09293750bfe05043c3880e8f8f326c3be8d21017e13a4665811d033e1bd436890c50f8e381c22a88c91c1e486c28593a68f8f113428685171c1e4e9c22b87c68efb11a467981690ef912c608e897688d338342348e070a2e382c28684a91c1d11a62348e0d02da31942348d51019a045c0cf86f7183612c490c809d1bee109490d8dff0fa212bc70747d19c1a142c2558e0a8963383403e81631a4111a66a880cd1c1a045c5d68ba9199611a4632819f0dea1bdc37d86d10dce1b743b191e10a9a0b84322828d0e021dec4828c9b008600d425c849d07c610ac23e4469999635440668e0d175a2ea42348e0b0a16383c3ed9159231e1bd42578f9d0da212c46ff828d07e61c043bd849d04c207c41908dd5026623dc3e847db8fb63832234cd5108ea383425c852708d21f6e0b38d2088d312e406691590dea1b4425593a708d237fa3e8cb45193511a6234902f1936273491e446188c240ba3e3d02f1bfd1e7e165880e8c070514301817c8f0f109421590e11bed1df60c08b148847108c715414d829a0d7c0a49128829b02a41af822721d20d7c0a68f268ed72e5c4ca47538b9244fa39ac83915aa17f236cc8bf11de0f04484432d8da21c2c19680ae8daf00d4291457987a60cac1ca43c7878e15e485d46c78c66420c82884828d8700d4290468b88aa2282344c5c91d6a4a3c11e466da2ce3ad2321c16f05b518867718eb709ea3bea1a1c3430999187678d87dc8c13161c2b78207248d116605f80cd08b1180635093a286d33e2c1b482b30c1218044d684eb0d4a19f4810860b1352187484d86170ff226ac980461d89e63e444d34617a02a426a304c6010c110ace27582b28c030dcc7c58369a73e0da43528601142e13dc4cb863d0b6e287c5ba8ebc8c0313ac9cc45dd87464c522d6c31f24020e4c2c990450e9515fe1b98a5e8aa3076c25fc6d9120912de31e876b09e61fd2211c4ab095238b21a8c4010b624332139c3c9009d06e64ff8a9b160628da074c155217d00d643684eb006a03a40dc930d15b506e6275803501d2188450a40e9806a137c27484eb01d227fc4f58a1107ea27dc1a48a110c663e6481240e9806a03a40dc930d09d613a41a841b981d200d427484eb066a06e428d835106fa0dd42ee92c504e50d4631f8f99204a29aa139cd551c3e387409280cd15dd06e631f84df09d616f40dc837d06ea0cd45c98e24837317745a340e9806a137c27583510292412c01a84eb09be2a6c192835102920dd419a89c3051a03a4287851b06fa0d247118e1d032e29dc2298109171503a61928b5c806b13ac01a80e5096e)) (q (ReplayFast.packedGroup 6 0xe6024804309f2235c1ab888b09b20dcc441401589c6003c08c8083002a1a6c27d80870d2e192402e8049008e00e402180450f0e341c7398dc51cde030c1ee82ef08f2337c3ba802b01c2045436f877d0d7a040473e81f7055a409c7124087a59a1a6c2778049008616ec2368318802b046400780490086005427c88d6802b046400784e30092005c02180610f0e39cc73783dd002a337c177842503460eec7364015802a0ab400784e31ce6012473783dd00861e1c06180451a0e020c08c84af0a9a39ec36d86e10da21d8c86284791a5a10942e38e79211a133c1e34015801e138c73980491cde0f7402187870186011c6e280451a0e020c08c8039002a017c076915726a2337c0158115010e11e45b7877303ea07cc60d808f1b3a490c0e7824d18e9021e0248e6f07ba010c3c380c31ede171c0228d07022a00ac0238dc500721af43be81f7010e3d6c48742ef818611e43b887730da2306c86292431a5a057c63a40ed802e01847f38d9d01da0efc73640ed808e37140f9802d009239bc0218787008a341c01c839b01da4d4466f41a3885639e40b68c7481db0f74061811500b22dbc3aa8eb30795020e08c800f09c6017402480470072004c00b8043008a01843c382ef0b9e4b9c07682f7020e3f9c1df8cbb06e2341c7398dc51cde337c6ce8e6d01860f740708115034607cc1cd80590d722dbc3548755084e0ecc2148083079643bc484437185de03b42e7804900860d5c26c846d11060dcc46b42ef8086012427c88d28233003c445835709b2138c021878700920bbc1b8844d0232225c1bd837307110dc600784e30092010c462850300861e1c02482ef118a13bc27e9345026e052459892cd04360dc4443889f21d63d345d1888086e3196c1b988ef10660dc420684cd0b9221f43cb935f0e96246a177ce7308a239ba076c5cf05ee017c03086470b221a7a007c4e3001e13bc02e80610982149a007c4e300be018400780ed05de0e24323841711a6173c34f82f70b21105e00780ed05de0e24271811906f7248c332837b10e90e26499811911ad0bbe02484e30086003c076838911ae23140c4804309c6235c0248c8d11e624ac32d8047008a18dc20b88ef1e3e22fc5d184b90836305c6848dc71a6212cc7ce82ef0f11106e02184e30f0e01142288d0b1f3e34ca20bc0490086235c27e88c486f7010c3c3805d0092017c170833b064a183218cc04300923c7c4618503118903b600784e30092010c56b846d083603b42848f7d117e3c7c47740ed80860124236841b01da2b5c20b85751efa017c030831905ee1b64323859086331424499400f89c6003c1b78f7d00860124076857508da106c18c837a878f238c45a8ed91f1a1a3c318881c86f70dec49188e31e3e22d21bdc77721350c66021804901da105c023805f00c20bdc2c885730c1635da007c36f09c6003c2e792e70232234441d909b0fee3d2418c868306c63404441431989da13944518f771185046627180430f0e012408c845109d63a4a17bd2e7002a005c77590210c520dac27692ca8233017403084c10ab23a62007c4e300861e1c1b78047008a017c03085991ed61fec3fc87f70cea1dfc18c800f06f6046448082f708a2342c6e482eb10ea1d2c2c887ad12290bde0248047008a25ec2b088750e96245208cc6330fce138c021878706de0124023804500be018417b83c70aea1644329874b0ab211441f48dc712f607dc40081188ab301240228e8f0956342a1e3c7e70092011c2b88fdd11e9046602187870092011c01c8045018611446848dc712f6046461342f78cea138c02187870092011c01c804500be01842ac83c72002164457281190f5a20142ad87d71d1e030c46786bb0daa1c2459f84e300861e1c02480471b8e17fc00a823510920bdc858890518f91f5e228855f1b91156e2ad90ba8f5b15dc2b0855b88a23a821bdc7d71245003e2f280430f0e0174024805f0c1a003c491837b121e1d2c19d437b91fa170402e805f00c2156431d85910bfe4ba4164837b111d003e1b78af90aea17fc13d800e86330dbc7b587fb0cea0c642719157122a173482187ac8633138c8ab836f1ed61fdc3f38319121e1f6c18e83251d6a0c9c43588210ab6212a3edc5cd0bca2be42ba85f68faf0dbc7b587f70fce138c5988eb5104d0c6627185cd0f5a15d418c47c7a3f643dc3eb47ad8092011c2ff8b8d0b620992306ce3308a238ba2ccc36f11a2234c84d87f70fce3ad459888148af308b4966454b9dce220a27cc35708d9138e27187db0f5a140427184f90a961eb427780e51f1a1fe43c58b5289f31a9446944e38f5a152c07284ef1f1a1fdc3f38f550f8e1eb42a580e509de3e343fb87e70af213e445184e31d6a20522bcc7c70f5a152c07285e109de15e42cc84050c1a4a0c468460d8092010c23645798f8e1eb42a580e509de3e343fb87e71e92012401c80430c1a200c46888a31186133456881371d6a0a2c9a2881520320dbc98988830af220ea3e3c7ad0a9603943e384ef279a3e323e3c7c709fa238a3e3c3c909de3e343fc878b1e11152e3d6854b01ca1a942778049008e1f1c3a585710aea140446888611e6642d483f47c79196245427c8f7d11ba4f44457454b8f5a1f1c514890f123613bc87687fb0fee3ed43f387dd0d4a245475a88210fc2212c2a5836511ea) (ReplayFast.packedGroup 6 0x1504537866f0fd61de424e828f0cbe1c040bdc64d14d903f60d2828f001a0134296865f01fa166c0bd81e10e020dac537866f0fd61cb40d441e182f603f42cd81a5051e14b432f83b3143a1c04253841a81fb0694147852d0cbe05ec07e870082f700343d090a51fbe03fe1b58a6e81fb0694147800d009a3b8c07f836b14de17041a2866f01fa1fac174872d1f9503fe50e84a7109903f64f6836b14de17042ba910d14d22ef41d08a54801b01340d2852d0cbe05ec00688bd1172258c51185c5037a0a3c10f8367070e3fb41698241040603f4166809d01fe1b2415d930f0e1e1cbc39581391f6a3b8c3808549226e0eb435586c105e607821c3c28f037a1c64396880903530ad43278a6c81fb087c14781bd0b8a1af435786c90e160e1c07e839d04821c6438b875f0e5a202477182b5069644dc09d82e903c215240d483ad0d4d07862ae81e0873b0b3404e4387843e0a3c0de85c5261e221409d809c86cf15f453642cd80fa103c23f400d82f6069420485c307660b340de800d08c6287442687a909de12e43b6842d06ce11d41ce4367949a129c57b42cd82f6255c02689850aea15dc5818981221a25220bdc17b059a29bc1b18a6d0f863d844f642cd92c606940de8eb50fd61cb4872822d258227b20bdc04d034a05ec416883104863e2c4c342438766170c204866f14f61fb43f58fb51e721de4852843124be04840dd807d07d603247d3417b834a00340de84630fb21ed43d487ab026e025c3c187330e06439407d817b214628520bdc36309d605ea10ec36b0cde29ba0edc1db0e260d9a026c04d034a087453785c1048629b433783270fd642ac3bf86050905090e0d28a6f0b82090c24d846e84870b34536421d8b9e03941b5815112c60724511404d834a3abc3d487830e0603f482b87a11d9e4bd403e83b302421d7c3f583c11ece102409f847507d212e427780c90052170c296865f009a090c75a839d126208747d786f3070d0e76072851e84873abc3d4878320ae1e8476792f502423d9c204813f07d2032401491d90d921af4418836b04c624c2026c1a51d5e1ea43c1870301fa415c3d08ecf25ea01f41d983c11ece102409f83e9019200a42e1852d0cbe013410e86f30486476436486cf0eb211ec229844f027a1e641ce82210d55090e32f852d08120ecc2e190570782069409f8eaf0f421ea47b383e90f063b3c97a807d0e0603f4026821d0de606ec0f8875f0fd611d4277853d046a3ad40eb83870486367c27581028487090c8a284c715150e1e76792f50812197c1c3421d819200a43b186cb08f6026c229844f0f320e7410e86ac834b14b432f89af0812170c26481a520ae3abc7b3813f01921e843d483e91d9e1e0c97a8703024201f407192dd0db61b8437887630d96026c23d838788a604f410f8798834b26bc0d287ed0b863d5425989d2834b15d42e183b308123ed479c90a5085a42740ff80c907d60e1c03f8585220606921c3c3b30b863ce484e8409085a032423a84c910aa2164296838708a63ebc26389d302421de43f5866e82430ecc3818121093913262e183b308123ddc1e087970d6615d479c87ef085a11d42638fdd13a5131e07285cf0bed06960d28585037d12ce1d9840909d6039425984ef1eee3b043cb84b91e72417429444b38a46149425c847501050e2e10f828f0766118c45287a70f420e2c89d447f843e0a3c1a587430d66132a23cc50b0069116e2f1935f0436116a0f4c1e9205910a68b28eb4884f4b7c80b9072883b14bc32087c8883738c424e4417943634044d4436b86d64e7a1e3ca010f862a720e5c32f03961e121d0c223050a0e0c05c82748713087c34443478706121428092bf1eea05141a3414d9f0205321bdc12d0549003e00784c886e3003c3614357801e1b5a0a6c00f02990d4e0078734868f003c4114035801e00d203cc00f00f10c66007858c85ef003c56142ab801e0aaa177c00f15a90bae007897c85c7003c17142a5801e1eca150c00f0741093600786ec839f003c27341cd801e0a920d1c00f06a50466007884e81db003c2ec4087801e20fa03bc00f107101a600782a080c3003c41b405f801e20d2024c00f0f99011e0078f62808b003c4174043801e107201cc00f103500960078024802701dc007c00f0026144428a80388027004c02180450329004e02484fd0092003c28681370026017c28081491186221c1b98ecd008d017e00780490a1a145428081890292004c02f801306e639e202fc5d511050126009800f25aa052c0a4836f0092221c31e9395090a220a024d2d5029604dc02484eb06de004c02f88e70aca0e0c432404980c2021c3c887f10e861acc009800f0092010c7e7848d00d2239c7aa88a680d33f8403440878d4a43ac2914061a5aa0dbc03080478026011c1a387b710862064884836511ce1e942b28dc111b21f1c0e6406980d2234a030c01300bf18f4263401381ca4e8c009405d9b860bac70d401789a20db2009c00f00ba004c00b805f00c2021c27593b12042216c08383bf12560cf4938871e810f003c04385110073143401c40879266003c0248043008a1e1c3e8819511de04dc53d88bf08fe13a446b8e9308ae3a9a041c5c30cf100e6024804515e100566838e751cdd003e27180490086003c08c8083002a00e434b86490af20d5c236854b10c1))) (q (q (ReplayFast.packedGroup 6 0x45ee812d0022056c015811111ca077c0108b3b246a01f4566400187ee036c000802b00522c1c566812901b2004a000c00117d60fb40238b9104062d3c06581a917aa0e7c0ad90ff15ce00ec9174001969e011c5c88011156604ec0008b7b01e62f540d4c4a517ce063c04640f3873e10dc079400183ea000209dc04717222d3c065801102b62acc02b83df17aa0e7c21b80f316f604ec385930a81e7489c2b481b108ba112206dc04717222d3c06d8beb043202ba06dc1f107da00045bd820b015f0e445d740018196056c0008ae7031602361c78bca800300fc299852f03ba1c2c38786af0daa00040574047808e036c5d7801112162c1c0798bdd06f6249c0f8820f167602345b440f380222f8425c803481b7085406d4047969e2f64066801102b614cc298890b160e00ac0db8ae70076011c06f80f3167602040dd4047836e2b9c01d801112162c1c0158b4f17b206a45ee83e9019a011c5d7815b224a056c55992670d7a2fac0fe81f716d209145bd41b7969e011c5d7826d036d077e29985310222037c0ddc6a7261506a60969220811b07bc0e1404787a200460ad81a916f6078c095821717a200440f881f903ea2fac5c8804701a6035c5a78ae70e622b32008c1f3160e00ac10b8bd103c606a45bd803f011a2f74170815b0a6614bc0ef87130022084410e8b9101b62f641f481bb0d75036e1fb80db00cd08760f182ff01772f2c1c78b4e80230b84299852f03522dec0ef870d0e0a085c5e881e3025602345ee852d16d2212411a80bb07d20fb45ec8beb00be08645c8801104722b3205dc2e10a6614bc0d48b7b03be14b40f181f30e2a1d943898b070056085c5e8812b007e056c35d80bb05c616045f541f383c606a45bd82e10a6614bc29680eb1e224a241568b6903e643ea10bc1e303522dec10e8b0701d6085c0f9928916d10876046849b17b9078e0468bdd043a2c1c0f1849b17a1078e5d781a916f607dc17085330a5e077c3868705043a2c1c0e18b69164202345ee87150eca078c5f583fb0a9e074c01183be838714cc29682b1038508760468bdd175e0b84299852f03522dec0fb81df0e2a1d940f18beb1566085c5e88f1107f61e1416182130a9e48aa10bc2e10a6614bc0d48b7b03be1c2c01f808d17ba056c01783e50d5e2f840b68b4f0413031456641e38a5e14b4328820507da160a0ddc0cd169d0236096808d0376078c5bd8301175e2c8410281fd04022fac5b48b9108020f0c141820683c706ec0fb81f903c32ebc90f8bea83772d3c17085330a5e06a45bd81df0e161bd4096815b034a49c45ec41a9969e0c2c5e58301071a2eba0bdc0cd01962f645c882090549023604681a9169d02360bd8baf025a2acc0f8820103ee08140fe8b9116f62fac5b482a506120c3c78882c308022f645e880130c0e035c573808d159a0be45ea41a99e2205ec5d782e10a6614bc0d4870b03be2dec18581b7871a2f2a0d4c17b0f0a2ebc096815b0dea0e445c8820f054a2f640d2c0cd033d05ee096815b06023c445bd835d065e0b2c01f806b17a2217c5b4921f24e200bc0f98bd903c62d3a0adc5330a5e01545a7811d0246045c5838baf163e05ec17083011e222dec87c815a82f72d3c08b8b1f023a2c1c089879e82b714cc29682ad0596070c5b4413b8a6614bc0ee413988ce3902090c575248d03fe30e87c08093056c02440fd8dc2001439c40c986e6087c8aa405b890640747aa40258a7a00342e884e9004a3de48cb80e5091a1744208846d1de23bbc240826b050e0fec30a8ec4804b03f400680ff0192039429e848d09d21744220802508261f3c2d8821700b62e8c2ba853d23664a447c488730ed64b5c7e48ab480b70db40b287ba804b104c2e884e900b6123435291411e6a131c3e786110c2605ac0b28217228e14a49cb91b305de3aa409680f90049032629e800d01fa03fc05383ab232e3c3406486a5091a13a429493970ba2054404b812102721daa090c6a50ba214f40908ab502733ab48b78f57277504863318ec70f561c745bb821b08910326274848d01ca03244e989bb12761d4c74e844f1d25032607280c9093a12e45d140ff801a13a429e80e50e9103f6006853d01ca08ca064c7810ef23ed43f58ec71fba261a03fc28504464b42026c1490f750036006807f06be089c0648409009a0a8c80c813725ea03f43cb404d834a03241d9804d001a01fc07f849d06be089c1b584090cbe04e432680fd024104e6006836b15620694064804d001a01fc07f92d9046a24a412141218a5a1fb43938f55051a285207fc35f044e10243c080fd8ba64bda03fc0c9034a00341b5807f149a013444c8235113a090a064c07f001a01340d28a230192150c29f836b14de19bc3f5872d21ca0d3c4f640c9801a01340d280c90ef21fac10e85c101fd03261b58a6f0b823f941b58a6f0b82128c24e852d055e19bc3f5817b101901fe006804d01fa150409c87e5043a04e43f2877b0ece013407e8543034a06ec2a0802d051e003411a84091eaa4274090849d085a03241f6813b0d72306c8ec809b00fe1d1209dc36b126104e60d2804d001a03f40d484091d9e150c0db8541005a0a3c11a852d0cbe3ddc97a8701027204ec0f084ad094e1bfc041849d0f021de479c87eb213a3d5406491d912621b120f0c36b001906a61b5852d0a86) (ReplayFast.packedGroup 6 0x399a02bc0571cd2002c68284af1cb204c48c9405d85c2002c682921f1dee017202bc00b11e1014e0b18e668017014c73191951ad601440298e63001639640328e5d07ba015c02f879280af39641ee80411ad60144096800b098248842008e531cd600bc1cd8057245e048c70d83011b86157c3a84057840a07e402b406580a63b4c73140579c360c046e14051819a014472e405380ae39a425c85270922121402983d5094a396202fc12d1ad604743cf8cdc8017113402b8e69001605fc651845508ae397472c83f107aa014c02cc5171ccd014e1ab810d03ca01da005c00b089a015c734805902ee145c634817309d240bc0298e5908ae328a02cc0571cd23974293844f232a3962028cbf50196031405f8de318e6328c0288052801704a4075844d00ae3c44005835700ae39a434c8527271a299c249849100ee10e43c2821324b1002e788812900ae39a48ca8e59089e115c72e8ca30316002c596832f0f3d015e02b8e59232a016202bc0651c3601640c18d2b00be33746b5811d025a015c8c7819f1fb21bd437c86d1116e14447358e5d0802084c90480130722328c0698de280cb01640c18d2b00be33746b5811d0056015c0cf86f50df61b44288921f1cba39ac9048445012a080c6518dc304d6378a02fc0eb031e242c72782e1091223ac788835d1b860ab41658e53243e366c73585430f8d01666b580571cc604940c18d2b033e1bd4368818d0552328a02bc0bf031a328a029c0530ba6437a029d0df0446014c5fa825900ae468c029808f07fe084c47b8d6b0722386c099812f18d1015e1fb91a309a2153c9064053850a437a028c433087a099a023c30307790086109854f24c24402008c249086900060008047004100065ee802100222f440008b1f095212ac5f3846117a900860088bd100a22f741fc80210056015c583402197b22d3c066805117ba00445e88001163e056c0298be700b22c1c0cf86f70df61c143b184af004101660088bd100a20d745ee405782621302029c053030e0162010cbd5073e40bc90d844d084a44ac23b805717d6440490f802080a701645ec8001163e2b9c02f8b0701c2014c03d8acd02ce2f8202fc16317c1016659d805900fa2b340008b1f00222f440288bdd17c210fc90d8bd5095e142c5f3405980022c7c073803d0a6614c435486f7169e2f640ad81a480a301445a74053818600445e88001163e00f4029844d08a240bc5ea40538a6614c4058405197b20fa40088bd100022c7c0ad84ab17aa486c212912b089a40ba008c01117ba2f8424d8b0700022c7c0b18b3b169e00d4170816d04123e72010cbaf03862da2008c053002214c429683e3076a2f842158acd0042059c59d402180422c1c5a780cd00a22ebc0008b1f231e3e74190826080a32d3c298852d00220f8c1da842b159a00845838be1005e03340998001163e00f40ad81671676014436e8379055a067c37a86f90dce1af40a081f105c20ce2028c03d0dd21ae40a081f12179008600885310a5a00845f583e7076a011c02840218042014e5ec80478a3a2fba010c52d0a6200440108047076901465ec804788562b340b68be08043015c1f183db17b22f545a7813100be2e440108ae7115602ba010c13100be2e442008001163e008412683c3175e03045bd40218a6614bc06c8acd00422dec25f81dc8043121c2b4891c80231d743ab87470e261b44372801107b2015c1f283e307ce2f745ec8beb00422c1c02380d501b22b9c4828acc80431b9c010404780022c7c299852f026209341e18baf212a2dea010c001163e47842a682e1055a0c7c1998bae80232d3c3ab86e700022c7c0108bdd008e2c1c0988011019603340bd805317222f645bd8b3b00f211a45d74011808e2c1c017874700422f740008b1f007a056c02c81f100222e4410081fb175e2da41658f188023000458f803d02b61d1c017805903e200845ee8047160e04c439482a517b20044573860708022fac1728080802300845ee8047160e04c43ad86c90eae1d84017805117aa004406b885715990146298852f0175011e017874700422f743ab86e70ec2000458f803d02b614cc298852f01c21a9c0288059011a011c5738b9100f62b3406b8065175e01e40308bd907e62f5405dc451079501960008b1f03ee01945bd8269179501465a787470dca1d743848001163e014406580c5019a2e445668bd900f215345d782ad17c2070c21d8b1916d102360008b1f007a056c02c8047172202341368bca811b000458f91e105e202061358b7a808f080410181e0804300840234053818a057c56640218eae00bc0008b1f007a14cc2988be102c62cec07386a700fa05b456640118e8e1d740008b1f007a056c297852d07e6217c0f880590186033c5738b9104a6241c030820f17d62dec5d7805316d100060008bd100422f74008804789362c1a008c011121500865a7800117a200bc008815b025a239459d802117ce0634573803b017e02040ef4021825a00444728b3b169e00045e8815b00422f547e0844d15da02e4573402182b614c429783db17c2145c5ec81a5089e479437a4001808e2e440008181017500060238b9100022f9c0c780ba80032cec0008bd9008e00445a7808d03162b9c2588020811b02345c84001969e0044000802192162c1a000c66b17aa01040238b910196)) (q (ReplayFast.packedGroup 6 0x3fbc1b440f189d619f2071c57522dd03762e785fc81a331b471340c1933a03244d940378d4a3e4401b8f8b147200c454986a5276227141b58975039215d4275867d078e2a74042916f071615dc52c40379f1600da042c613070644342ef83b912de034c153810d054100de3528f91056600dc2f286a509d64e6453a8a251a0226c201bc6a52762030401886a5010a00dc1b5897101262a3c0e4838b0aea45bc52d40858d4a3e441b986331e5a1fdc76580310d4a34041b589bd126a210441e84eb043e17143db9399068a43c44d88295052e021420540c180621a941598037133628c41b584eb129e173c33e8a350c1618cc1939131225a15d423985f90ade06bc134842116cd00de3528f9080631a949d9402f9d721a3a004c0090a1e023a004c0090a36023a004c1bb0011005e10c921080130744004816302d2059c0bf8ddb1a8637846488c590d16330a004c1d1006a13ac27481dd006e486c06081250012346c4f181a507d21bec068876316c211f2004c4df03a200d40878037213e0774274921b018204340048b9f1bde005c29b81070936331a00bc30d060a23e2004c4df03a200d40878037213e0774274921b0182049408680d309d603341f4819f0dee1bec60d876308f61134068802f031600c406e8009061e192c88a8b1d04e10026226810f213e14dc33f8017230244541d2856902520c4c1a68008802f043c84f85370cfe2c7459292c1002d037618083050a6e46fc907856f07a900c65cd8277158d00260868313001219fc1b68235237a316c1c68c56805f03340cf86fb0ec611ec226810d01ba066417f830d061600bc88a81e5102500be066856f00622354917802f0f710346066819f0df61d8c23d844d243604340b880d103320bfc18683070616038c46a802f192611546fa402f819a067c37d802f245e055c01f8c8e81c7460488a83a7150a18bc5ca840281a3062c86f80d10ba64e4c0ad85fa8183380455f8df11a3a430c060847d085631840b88ddc81831dcc3ac8c1b0dfa09dc0cf8c61023a05b4664403783ba077c01b8e091c0237ec22783dd08f61d6437e819f023a33240b78ddc806f074401a81dd03be034c092819f0dea1bec3788763006e381468f8dfd07d211ec23e86a1031637ac06080f106e60392060c4eb09d203942268f4d018100de0ee81df024a067c37d8763006e346c68c83e9089e11ea01bc125033e1bec3b186f50de21be40e8803501a6137c0db81e107d211ec226844f006e299c0c5827f1b9a3764180816f02e236e46628c5d0056038c8c7937500fa1df407286c7027907862528df883bf033447f81711bb507762748d4f1a9607746a2921b094a351a0eecd131a9207740b681c31881077624d8cac83a306ec01a8b8302d237846ee84a919e1070e03e804a8377146404740378f7a2e3c01b41b79452023a0d8c64104e506a610f840d0cba44dc19b87910fee16aa031c40900c619bc09b87ed0fd63ce43bc842f20d2127a0d3c375064a2e6204ac0951c5633e42528cf4831b24dc708838f1b95060e1db802512e900360068aa682f7247c52d415b841a204a0a8d305075105360ad850308f228240a685cf0d4a05420a6ca0702b6140c504850113e2179427e89fb20ee3cec4f387f70fce3ad41db814d0f8a276c225898e82b7056c4fd817b14121a8c3218a3b207a0d5c4f88631140612e4139417b8b46281c2e786a509d605463408151131e281425d83cd13b5056e26f88c71e5e1ebc4f889e70c22186433e8695140e4cf45044141826e1cf209dd0390152244a094c5e7089103a616b821901d10456009824d162d042608a810882470b6416e82112421044619783310025042601e802b15c503ce897854481c31fac3fc903a81b70c9c4dd40d985aa0b7414d921081af105c53040d5801a2992069c5290a4e033e23c860f0187033c06184eb0a1e137c55884ef153e13a45378f770f2a1dfc28680d322ae2abc31a80d513a6040c75e40d58b9a13bc5378f770f2a1dfc3bc81551ba1034e2778a9f20522aa2067c0cf0186143c23c866501a613a42778f1f14aa3f5435987ef0ce1034e28784790cca030c26f8a9d09be030c28584e90a1a143c27785030b7a297c53c84bb05323d5454987eb22ae1e2c3778a988187137c274850d0a16143c27780c301a616f406a8a5b1686293a06acf550fca3adc79d8f8d14ea0a6418a40d3818611e4285850d0a1e13bc26f84eb05c2425c51b83730c7a137c2758a9b0d1e002c25d87f902e205a474c8d7f0f16240c69a8f9d20d9030e06180cf8a1e142c2de40c38b4613ac274847909de0306311863d0baa42b484b8373145902fe1b6800a81770dcc85640b181b20a82057c63f0f7d02560848422811b07d42a840818c3e0aaa008c5b3002101e61ba85ac8013187c0044065825e1e3202fcaa9004a2a7a02ec5d1088101660e88aaa80af3e6456d405380d20b6a028c40100c1002e0008e63001634142558e5900a631a40d3921a8003002c682805319ba04545f980011ad6014402b819f0dea1bdc37386dd23c2153414683211ada386c395921f056a07fc73540579ad601440058d0500a6337408a802b007a48bc02b80591cb9015e6b58051001634140298cdd022a0f741f58e591cd6067c37a86e700ba4782029c057001634146b580531a5601447ce82e108f2) (ReplayFast.packedGroup 6 0x27140aa81d11d6a18d41c487eb036a1dfc093831d203619540908a92824f074475a87eb0efe096c1108a39043e17243f6871b047e3ed41c481b50c6a002c0e089c502aa23b405982db020a05841369247152615dc805901b0fc60ec46c38d39024e0e5a136c1d11d6a1fac3bf87ed011e15d41368653152612e41538318847b08f41108a39043e07442e481c1138a05540478eb50fda1c6c2a98a93221a09b67da82211472087c2ba85f31d5e1d3452f423d844228e410f81d10b9207044e2829b1d6a1fb43f5871b0efe08f40da80b3063a4a9a110d357038309cc4ba81c106be039400541c1947209b4110859b051e09cc4ba81d111d223b454e83270cde1fac3f8872d0d6a456c15b81b500fe02a452f82770cee0e5406581fb023a0a0488387210e0e0ec40e04277947209b41398975153a07442cd866f0fd60a3c5ab85a504a60dbc9c9908526f109b651c827312ea074413b872f0fda2a748ad8f55036a09b452f4277947209dc0da867504e625d40e8827f0d6e219c500836f050a4e4c7b281d926f202e42978a790bc61b4c52f8a9d178a18d42b1427f8e7e1cb48ad8a9c84ef28e40e8827709c2219a13bc27312ea0dbc05181d100fe4e4c1d080a926f229e452f852f0bc61b4a139c2ad046a09cc072805084e74aec15683c684db02a403f4247880204cc009405f8bd6091a006c00d00bd09ae0068b46837300340dc4103801a040a134c00d14d5099e006899284cb003456d4261801a4b12129c00d1fd509360068f9a849300344904245801a24c2121c00d15510906006892c847700345064233801a2782114c00d13fd089e0068a2c843b00344dc4217801a2a9210ac00d1305084e0068a86841f0034524420d801a268a104c00d1129081600688908403003454d41ff801a28da0fec00d152d07e600689f683ef003450a41f3801a2aaa0f7c00d142107a60068ab083cb003455741e3801a2a2a0f0c00d14dd077e006898683bb003441541d7801a29da0e8c00d153d0726006836c837700344e941b7801a270a0d4c00d14a506960068a5c831b00344f54183801a28820b3c00d12e5056e006896a82b300344aa4157801a2a420a2c00d14fd04f60068a3e8253031c7d340b189b6468c0588b30817f030414780bf0c6e04f40ab81290289055e2cd85a51151051632d873b069616540ac413d851e196c3fc87f70f961f9c9db412990da02fc31b80c1051e04f433787eb0efe4b7c96b80bf01820a3c31b8129026e04f4454859d0a5e4a0c79d84ef09be046483584d309aa218c30c81e8825302fc31b80c1051e196c094886d017e18dc060828f0cde22a43f587e50b4a1dfc771834525be028c2d192d6827b196c094c5950f964c9205fc0c1025228a405f84fb207a3b9c505852f0c8222a42e3938913d102fe147865b1dce27f433887eb0fca45247678a0b269202fc4fa412982523b9c73b8a1282533b9c5099327118e27a499e89f48183024c094886d018104a600681291346168c1b0800d13464c9c4638997267a2662094c00d0126264c80385a306c204a49938988825300340498993200e4cf4463898a818326945818994817f28a427f4059801a21b44a4894700b217944a084850b4614144a14059801a21b44a4863d128e168c4a18059127e105429a900912790166006886d1292251c02c933d1281016683b88c71285015e006805680a3003405f40018cb2000201cc00d15562bec2394001801a238416785d1091a110401c93bb050e4e24277841322de15d44cf8097121a4dcc5b1804d01a612e49cb921106a604c4096800100a22514034810f00b210842d18f9880b30034087863d02aa09ec060880702522d1c15c8058825304a434888de82533d4415c87f908e61dfc358865312fd043e0068ab5145e2b6c3a98b56818303040878abd0e2245cc2f28a26821f00344f090631491030600682db036a03045a38f510ff61c6c11d8b4c81830b6c0da86210e221c6c11d83b680a3061c8114001818205940004039a7760a1c144916f091a1744069939700a20d4c086831103ce03040a2803881ff365c6eb823918e103e61e48a7481eb1f8c2f092030fa5037629680dc804b00944e440f18b520d0a06ec64522e1035e6ee838f1ac902b649b818d071a0e446eb408b825a03d201bcd670722385a018d34315d50036300939f09d60dac01b800d00621a9429480ad04520da446686630b9e03740459302815b1a9400684eb0a5215540b2816b0d4a3eb430986110c16176c00684eb0a4a14a41b582b30062198c280806f03ae035c06e806f272e45bc2c880c11d5240b413280ac81af04b406ad39709810306134826b032502b607c81930072099a042c77f01c6194a01bc6a5006e0d8c0054037806e0acc0128031154e1f0c0a689c909d6003432f86a514820a3c2948525097213bc2808a81083a2a8c27586a5010a19f2006cf8b06d60acc2758485091a03c401b84c300621a94060802501aa060c0068a331502172c0428383015a2a8a060c485091a11d401b80310182035c07f8a1b16d6289a07fc031091a043a06bca1f147a03fc51540c1890a123423a82b3006e00c41b980c10126035c094895f14a217142f281a882530e2c07f896881af29841db80c914f903061598485091a00c409483b71a02030406b41298062043e2cb84eb0d4a)))) (q (q (q (ReplayFast.packedGroup 6 0xb840038023015a310c6a18ce9007a08e469d821100760cf201ec0231a86310c06380ad007a46fc8e0833d102e07c41088d411a760ddc5be8280807b008c0038ce9055a125465881631acd00ee15682cb092a32c2003c03b02e6008c621803d004600ec65880ad1a86002c62180c7025608e413e8d3b04220cf419d82ad05c20c046a0817f19160cb404686db000e05f40808519170100ee0118d43015a310c095803b007a08e469d803f8422163a01ec2ed02fe322a01dc0eb1886345403e80c7007634ec0fd82c6807705cc09591208053192c2b6402380060e3c0048dde800b04940cf89190df5000e6af8029001631c400180ad000a00ec007851b0a320b847228e4707d20494011808501fe09f41038b291b7e068401f81da8047019493285d3044a04e2002c003015a00f4002886d18e2002c28d8519018639142748e47237e008c72081390096058c03e8d268047392c72292e50776486c0118e4308d62ca422780ff02b500f600580ad04ae00ec274851b0a32499472390e100ca04e201dc0ad00060012014c003015a0024002c60302f1000e00180091bd1000e1568d5f015a032c638800b005233ec001800501fe365c01d82c119ae1b8c07e854c80770b7401d84931c8a0f8c1f48e4106ba391a01dc2dd025e0f640aa81151c9a0f841f392471c86465c720400587b2084400282350082124c08892110bde0272002c2ad0596335c2a686e10d960afc63880cb013e026c11b842500f6349c65080051c8a3b7c1f583dd1c9a2cac721400587b2124c0c381110246392c2548e468007045c01e800b18e22f3c0658155055a001416582bf0006335c101827d03ea15347268dbf0dc2011c3658403013e17bc2128edf0746482a002cc7101fe365c0fd8004805302b4084803b04ae03fc03380850051019e095806705360b0489a81731c9a051c1f083e705d6390c1cf8e4080cf0f6416e80671c8a124c088890a80cf0fa41ee8e47232a390a01dc0ad1abe04240aa8211059600ec00183d901be019c249888d0149000e1658cd7023a31c40658003046a0012084c12b040607d47268dbf060244d206fc21107b2019c2498040813b39341f68e46808339141f583e31c9a008472040038006002a01dcbcf008200fc7218dbf060206ac8c5856b0a7500a66af800b01960ab4056812901fe0b2c66b810919f6000c01d888d1941000e06582ad0596335c0848cfb023a0844638802902aa1da435f86bd0e161b84364810101be000c003809d084a06fc72381390042486c7268e43224e23ac6df41bf884a2f3c28e92111dbe177417d4129801631c406581dd000a049472385191c91001601482ad02521aec45680050e12335c0df82cb1b2d087e2e3806283cf137c9939322838b13d487641c19d6a02160e080e5010907060e085a312e213f479788c712be4cf44b441c1838a168c0e041c5833a016458184c5044106760a584df09fa13542dd87af092e021c797819d03ce434c1c1827104f24a2455c41c18c6619c43f28eb7038225942f2900922be07120e0c501090a0d1c0e041c5929e4aec02c41c18fd61dfc02c815d09720dc2042c1c1038a140427e84ef010a087c11f93d112b108fe0e284ef09fa14040e080851582087e4b889650c4e2b82042c1c1038a13f42778ba30972087c4b88633010a049a10fc5a30383071428084fd10da2614018896d0c6e4f144b18ba30972087c1db8b3f03821fac4c0877f047e057402c423f809a014414d8eaa843f12348ab81b113010716436823f038a4e241fe89630cde1fac3bf86370976087c75e8155127507160e2823f0b464e2495d86710fca3adc3f5877f0c6601440aa829b04e60dcc7ac8eab04d909ce110894e84db087c4ae423f838a21b44c2823f0b4625c211fc4df271606720e2c86d00b207144c2823f0aca254a11fc05910da07144c28375098a0df44b884f31cf5071602c886d038a09b43ef823e838b21b402c8639064a0dd455a82730fd61dfc0e242738cde01341fe423f8c720c9413683930faa1f4c13d87e71d6e4eec33790d507f9071611f865680674a640e2869d006509b60ae823f89720d5a11eca35149613d45154221918e4c9c4a6933d1295087e7aa82990fd618b41db401d8536058200cc01d003107067ee901d0fc5060e25d92df0ace12820b0d3190ace4b7a090c4650fee3b547918ec8814704840b080a30306288a090c161118e285c0518a23143e3cec3fc878b024227542db9309034f1bbc239418389ee231c50b41618146288c50c84f31432060c0518a23208e287a093c63301c104860518a230306048446385a3143104860518a23142e17940518a230b6e069c50f40a381464d3c50c40a38a060e145149041207a285c23984f107920d5c48e8e94806303941108a390062280414880a303a207044e2800b06ca4cc44ba4031844207044e2800b06ca25d4090827b153a05842fc80310b9a2a4c2bb812682c307044e281d100160d944ba8a9d1d6a1fac3bf812104f60a6c2ba81271526458454c86350ca6195425c831d0722058491482db02d634fa0b0c00b038227140aa855705a232da093c1c1138a0744005836512ea3ad43f68fb5024209ec2e4846f0a8e0eac0da812704c6297a093c29b0ba2000424785fd0166122c0884121847a2a640e089c505362a741108a390382) (ReplayFast.packedGroup 6 0x10c10081ef09e60dd485640438086012c21381b88087008c1928155045241c4839814d0c5a1e52013c86d01ca07a412082451c7a3a74745832906560f8c7d780cd1b0500660379211068e04cc00c84c107f2487c0378f1902aa4b84289801b0a321474514831d0972009c592805d0102010c072809f1d120ecc0ab814507ea085a021c01b010228a47aa805f0fca3a2478f8eb715923cec0184027826600648c9921f00de4844014851300361464514831d0972017c7488043006218f401380f91529009e01387d30efe3adc07090ed03ad017e5148a67013e039404d8670808704cc00c84c107f2487c0378f1902aa4b84908851300360c7425c804301023c7c76080e5010e085a021c0190a261464099851d003613041fc806f24223c640aa8d81008634dc4e581651cc9010e74d80cd185e3a2417081c31f3a320c68682fb01ee017402f40198266487c044806f00d649c426082fd0bfe0fe4574804306760554040801f0142233400c80b10706437c29540198bfe05ac55c8065003217dc2d7838305f6064a050c13309820fe490f92710bfe2ba40aa92e100d6010c00f808110da01bc18e84b90a160d4405080d714ce027c33887eb0efe224a050c16d02e249b406c40898266487c037806b24e213042ff83f915d2010c04080dd119a022405088db02ca057c06c40dd82d2002a05ed02f017a122c22140d79d1a321c2158e9e818f0d941a040c3846634040f740bf827a05345818216814b007c0eb40a38b3e16a4147837315b20d1204fc24d03c613c40184081813e020443681e0813f027c02580a2813f21b4040801f14be29b458189ed0ce21f947678f708103012c040809f09de006c27984f7068e293a04fc0a5003e028c04f8687017e293c2bf86b102423dac4ad89a70fee1f9c7ee913314ad02fe04083830146027c0a092be814b168c04f40818d0e007c040409f813e063400f81a5014a028c279879b068e4d240d440a5813e4aec0c6409f8d0e0b840258268813b1744223409b8c664592048c0210751023631e931e8117144c00d4087a5be109c3e98eb71e760d1c0eb408184d22dcc2d1817a80af18dc8b4401f89fa006e08c822b003e137c951801b118e199c0a587af09aa065c0ca86110c4a18641c1826f205a06cc1eb80812512015c08380ef010d015e14f82d100ad021e0828023012902060a584df02ea05dc12a81e680fb2b7c260401b8cce3cbc26f87af0c221864040801b0a420674045401b8f5e18643128611010e006c0a584df0cce2c9c28e819d121614ec03e82db004638d2040c5251da6148a03ec17502ee0954330407b90fe29ec03d40138b161624009407b81460a3c44d403da1be00f203cc285271d01b605183b30279019e0e4882880cb05d4128930280c315d49cd405980b22c0c10a4057829613f4993819521be137c0bc403b851618142eb40238046098401d80c1064e1a1405f89de80771a1c01d82608047008c463826125ae22cc999867080ab0d542df8050809b13d4349403386be00ca025d2bb000d00462dc801080930864123404786ea0752022c2810e46067a021c48d09d214a49cb8060807f06ec133820c807b07240bc4023a5ae09842d18b54800f13141be886d04a6001c7c487f3261a01340a48f5f046200f4011824303be07dc06e81ba800f0d2401f803b098a3e243f9930d009a05247af837d046200f4145822d0086001c02289b1131a02bc49a4045808e3f7402c87eb037a1cb45aa82b4800f053400389bc8087010c0a68045000f3ccc18f8006808b26a47a689b28087010c9b18f3280870164021898b1e9a2622021cfdd0fd61cb483e832711663d344f4403f80761a1c2628f890fe64c3402681491ebe0df4118803d051608b4277803f008601140238059122e4d6a023c375063e01e47ee827b0fd609c439b8888808b21e40a64043845a054c3348043039d00fe277803b0fe63e24986804d02923d7c1be8231007a2af426286250c3608b40a98669067e00fc4c6893506ea3d6c057824b13620114021cf29008617b47ba403f89e600ee3f9803b02923d7c30d84ef1eba1314018837d04624c340268f89007a196c27784f1033202e44fc896d13760374540403b8fe63e24986804d02923d7c1be8231007a2af479e8ecf0fe63e24986804d02923d7c1be8231007a131478b865b00623ddc4b189af14ca03744f64023804600ea01ec61b0c260df41168b0f0c1217347a7841f09b20204048827880771fcc02c804d031a172c986863d0cba05247af861b0516184c1be84c5069208a40fc824d08123cec3fd87f908b6428411d86090299008e1ba81491ebe0a2c986837d045a1a1400387a309de01241a4824c800f0dd43fc87ff0e6e1ad417a839303b209ec1384003800e008c00180ad0076445c036803d025e019401f881719d22bd46a082f100b101064368056807b05cc056803b066a0ab400380230006310c6748cb1092a0cd4156854d0db61b4417889051a82322c105921101ae12a40c38d688077000c056803b0266035c097833100e20b8400380231a8633a4658803d046a2bd40d6820704e100f662180c723c2126c3748d611836027c212921b0956358a01dc2e1004602b401d803d02e600fc57a403d800e008c6218d4319d2345406380e7046e1b2436686eb0e4a042c02a82808077)) (q (ReplayFast.packedGroup 6 0x18cc1b287f3037207fc14d837300ba3cb43fc87790efe058202ec00d0bca0e840eb4059803a0064100800d0c6604dc024829b26f607fc1b980590346055c98980810f620ecc0fe810f1e5a1794142822303da4e440eb40598032007410084bb00b100268b0910d02ae15d42e2908b0011016600c801d02ce080409b804926f600340ff837300b207f43258617068e027a02cc01d00320804024937b03fe00341b982e102aa0ab47ac80f50ff2055c3c585cd260e00a424a809f20d9012682581b88077027c1b790a900820a6c019800d00820dcc006808d0ff21dfc3c5863d041e12ec75581a6806700cc006401d803200340258029003a18f418d8032805312142808347004e0dc200ec04b00320034156802905c218f404f801d0d1e1d3c10987f90ef612ec3c584b5263100a6006850704d50076283800c8033014c014937b003a021475a87ed0fca3ed475b8037068e006201bc347002d0076029802900920d0414d87c50396068c0408077003a2a3c0308262803b19c43f5877f0ef20072014c0530062012c2108049005212e416286710fd61dfc3bc86330076057477089d88053014c33887e51d6e1fb47da804b00621084024800f006e0214014909b003213bc2428520806f174c3e282852266088c6ef925704b200dc1658cda80a7168c072404981ca168c024404f89e63d1a026cf331df601aa024c04906ca00c41ad804d068e00a2026c049090a0d9404285c900620d6c0aa86331d6a1fb438d8501068e3dd405c804d08420dc420c8471206227742d0804e809b0d6c0248031068e01342d3404f8b0e3b5a026c299080e0202024c365010a0d6c00b8eb50fda1f947da8eb7003300c400c80490c66172416486b100d2458424c401980620064024cf3b1449006631985c905921ac4034849914e244349588018807300c4876909b06e6289200bc031146a25c43588a748027046c7aa400980720d6c1b280130032003429e85f10bce15d4024831d00ea005c274800902e2020492b89110b86013c31980f3009a0dcc036404f801a0924100820f042a03241d98409116209f409f90e31ecd013600685750766435a00bc0130a7a00e4024804d06b600642f78521063a15d400b4049853617c42f785e700ca02cc03e8048809b004c29e85f10bde179c56f8519243e019455b80498102495c02e403980261e1490f801326f6004c00c85f10bde15d414d8785063a005c16e852102da0e0c001401789de0034280863d002e1a3c046803386e6089a00bc00d0c7a1404277852d01ee1fec3fc87f70efe3d240a78201041e084c1e092c901e21794206810b00be1e72009c019001a17c42f7803301d20a7402081b9002e004c160803506e205dc09b850104d618f4026401381d20a74145800d0aea0b54082803506e202b427783c115a20624040803912a2004a00bc00d0be2144c00b84f30cf500ce2ba85f1003200cc1ad804103720164024804f002e014a027c35b001a17bc2ba804f226a01d401a837102262b7426b84ef019a0f042808005033e09ac37d85e50ec634bc25b4049801a15d41d5804912c213bc3d08fb50c423adc84d820e809f14f42f78575006a0dc402784ef07820202029c35b008214f42ba84b90a32144c024804f1ece0202027c5ef0bce071c9b9807d082605ac0294049801a14f42ba83ab232e45144b08f6d0f4209ac75b8966806700cc1b2862b04ae06e4040809720ad006600c80e4805328d44b8914313f900662d180490aea098c04080190bde179c274937308de0eac7bc802906b6237c04286b1015e2762024c57504c602042e0853d0bde13a4027804900fb027422184132445012627485f10bde029c03283310092004c290829309de45cc17b80698bca178453940658f0a05ac1d4404f8aea098c04084e9053617c42f785e71fba11bc3f283ab1d9e110c22080a7080a3aec27785210092137403e40298bde179c27480e90882104c03440198be2179c032400d801a040406c80df261a03e2006c01f01ca013c00c84b9004e034404f8029272e1304086813122de15d446080d70b0e192c0064029809e009c04f80d90c6e034425c80b101023b0401480ea809f03945d1810301ca024406c863701620204760804f01d502462de809e809f00a42de80d0805306c402780d7078a161c014400d8122003202cc05902b1026e9e2809a804b009407040798ba6088c7808078821f0d943fc87790efe060a085c7c50101027e436809e81b721b406d403f90da00fa018c86d00610426436823c804b21b4012410790da043a006c86d0019040e4368102820321b413240ff90da299a07ec86d148d03e643687c281ef21b412940ef90da2162075c86d0485039e4368a8881c321b44e240df90da07da06cc86d03d1035e43681e481a321b40f140b190da0742050c86d1375026e4368a8081232c8414d83a905be0c5a044c335004638fa043c2ad00df012c028406b93ae43b44ef406584460d9412c405f8b8a085202ec0d107de0e444084027804e13a49cc8411090a144c7ba4027804e01744638043010101761fc835d090a0174280924a80bb006402e85131eda101c8b087e880bb13a42df8eef01220152013c8c7004e13a40408347008721b4021826503d2097c0fb40438c7a010a013c8c7090a113400c88e10102009c31e83470087) (ReplayFast.packedGroup 6 0xc319802b010a1fcc886801b002a43b200dc00313322a844da4015800613d42f282c91335004e00180070126003c008801f000a005406780e500560214040807100e64e6c2ba8013063a03b40b1878e802b000c0038093001e00440408f550fca3b8c75b801f000a148427780e5005643b477d808500960e844cc40118006001c049800f09d2123429084ef003e17449b9800501ca18cc093802b0efe021486d8413039a3aac9e0400f801e007c00c400f8006001c049800d0c66034c5d184850102007c10e802f036d001e002810506621e3a002c01f001e0034002800700124c341ab80d3174601040dc84ef090a020413590051ed5003e0038005001e007c004400f801e4c341ab80d309de121433887e51d6e3b8c026400f803e0024986835701a6002c277848506ca041a003c003000d00160018005000f012c0604005800a022c0044005826204cc2f4812d00e201cc005800509be13a406781690a2e02043398edb15fa36142ff80fd013e15d413140058262055409985e900160d940028003026204b40898ce51d3a360c68780cd02861532002c4b908ea123424285110102006c02185c71eaa087c00287eb0c5a005a002c48d0b2e020400280311fde169a002c48d010211d40418063017d000e156804b00060a140e48007070600442fa800f084a13a47248d671cb624bc0028ae91cbd003e00180110bd60ab4025828503920a240038383001e02ac21a9381019e2f92008c003050a021a007c08101ca007c00c82ad0096000c1428f550fca3adc771800f0fd61dfc39687ed0cea02140e48007068e005484181af06fe18ec7c68109064e004c214825b18ce354c00e83ed024a0264917400f80060a1402582ad0392001c00a910d068e2d2c5748f87237e04bc0be80cf07aa16d2001c01f0006006400780e4800700545e280070706012402582ad234617fc0e486610005003e00a8bc501024f4400a8bc50102171c33787e51d6e012c0038347003e3cec2258a24800f012c0038011055a008c19a80152736072470b4007800e0ab40078011002a4e6c02840118022145c01a40118022123400a82ad066a00a458085d302be059401f818502fe468c9c982230a3a3c0401e403f855a0cd40088015005205942468b0102be00fc0c08f64807f468c03c851d007b04d403b402980220ab401183350052145428881871aba31bc71c8c9f024a1cc2014c2ad00460cd471e801b0032004409b82ad091a052403d80810b8e124c011866f0fd61cb415b82b501f606d403f806680230044156803e802300441568023066a145428e81951216047c6ad8d2307023272008c011091a00540c8818b0052437c8d1826f0a3a1244242848d055a008c19a8015012a0f541e7856f074a185429c402982ea03ec00f848d01020ab401183351c7a006402585c70cde00f43f5807f0e5a423a008c01100520ab42fa83350d1900a60cc848d002a0ab48d180448023123424982ad066a1454027890b02ee05d4008805900ce47fc334802880b30ab419a82510335013e28a801523460ab40c9848d008b437c0bc804b039100a622f819a802b011400a8b3100b5005600a802900b217cc00f8081008a15d402e819b0312013c6c2405d808a016c2f9801501ba0ab49128523030e06248404015802a17cc02282ad00ba0cd401180890336357469285110322063c8c8825d070101760148059003e02042ba804f813e013c07f4015808a00a402d85f3011e124405a8223070601c4086929d01da44542888ced071e005202dc045010d016602282ad00de1234598804580b213a402240598aea020400f801901ca18f49e8804b00b9013e31b805a808b012c072801f003217c42f780290aea0ab4027813b0152110c05e82e70756074c914846f03d6008c0a680fd008a159451e404f803200a42ba844b010a3ad43f587e50efe3adc4378f3b145500a6014808109d20ab402740298052016402980290aea012c46380310c7a0176225805b146901660258485055a2cc4028405589d24e62027c0550be213a42e88f7907f612142808f6d0fd20e7c54283be809308bc05b8274808f12546874045829e2be43ea8593208900fe01193a0805b012c020402b8032002475a87e51d6e012c01581c5005a26641b9804e805b00640048633090a14041a3802306e212e4214402b809600640048eb50fca3b8c4cd92810d6226341a389b08033012c00c401d805600b415e40198032002400e820d041e07fc0228081001a18cc01f4045864e00343198209040a07fc2e8848d068e089c2f284f5081a43b457c87fb0ff21ffc2ba876f0efe1ad42fd81af1d7a09ec2bd839908b212f201fc347044e00be2f284f51e850076004801d012606dc00c800d06e600343198347272a087200ec00d1a02006400680f7040213cc006828f06e6028c31083470706084c4b387f71d9644dc1a282150436166c22d8285253a07ca00cc00d0012008c02581b9008200fc00c801d0c7e3ccc3fc87f70e6e3b2c8498fbb0092083c7e38047005e045c06581f500890126006803f003a3ccc3fc877f09760c8a00ec0c300190066279800c800b033400240098032007402c805d02ce00249bd8019003a016402e8167001205240244009801a06e40ff83730f6e1d043c88fb50ffe00247ac81fc80bb0064006801d0402))) (q (q (ReplayFast.packedGroup 4 0xea4274800f003e00648b7802100010046001800f003e00648b7857500aa0034049821d14864cba007c01f000e04c4099812d09720014170801105360d0426e800906ca06d404280130c7a006c0e0866d0fca15d475b800f0bfe09ec34485a10bee3cb42e6836f02a1006e0098011000a0d041b28007026204cc2f485a3006d004e008800506820d9404285c9000e0b8401880130cde1f947679349068e039a009c365010a172425c80130aea015a009c009026204b48b780811e3e003c27785ff0a4a05a476d40118006001c25c80930022039401880250c6e19c43f587e516721dfc76785750cae4d247dc80da8023000c0038093097218cc00880810026021401580e30cd9004e0088081091a13a42e8807301522adc14282e68023000c00380930c6612e400285c71eaa1f9459c8eb70aea00441a3801a8023000c00384b9012618cc7aa87eb0efe195c3f28eb7002213bc0678b332135004600282e1000e04b4098800f001601c4039852502d203b2007c0030a3a145c0238ce4800f000c0038093001e00440698ba3090a020400f85c71eaa1f9475b80130c664f444d890ed00960052009c003000e003c0088ba30102007c069848500624f1405040118006001c0078093000a0044040801f0b8e3d543f28eb7002612142f780e50037) (ReplayFast.packedGroup 3 0xd1c019400f8006168c072800b001e020478f84ef14f619c43f5877925b21dfc3f68f390002001c12780ff02de05c400880d30972488424f884706b2463a008c0030812171c23a851700ee10b481a8f3703e20eac1d7809b0c6e32dc2e6918507a60314917815501dd003e0298004800f12142de83510981001600080d5174500060038131026600442f480050002020400f800f001a009c00981d703fe03240b34013803e001c0078027013e00440008081001a18f401d90ac80230014007801f003201ba002c0030002020400f800f001a18f400287f3018e06dc10684f30175000600887c5000e04cc00281310022)) (q (ReplayFast.packedGroup 2 0xc431e800b012626c400a803880173d543f28eb70fd600c40aa800900160d9400b803909ee0a643168a70801f003400c80050102000c0db804b03720a6c0ff820100620d1c052809f007203243fc81670ef21dfc1b28160801b003c00c800501020034000863d0636004485684ef000e027a008c02d0096) (q (ReplayFast.packedGroup 1 0x24c01584bb010a1fcc86e80c1136213dc093878b26121bbc4df40018006003400780010096002c280800700120d1c060400b80063d543f28eb70b8e) (ReplayFast.packedGroup 0 0x3e000c0068031001e000404080050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29092 : (runProg 6 (evenMask 217) (s29092,get4 s29092 0) p29092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h43 h46 h58 h64 h78 h79 h87 h96 h106 h107 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u57 (R u43 (R u42 Z2086 42) 43) 57)
  have good : Claims4 f s29092 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3914,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),Z5487,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z6602,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2919 57),Z7673,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4376,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1205 u23 23) u56 56),Z5742,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u120 Z2059 120),(R Z6874 u46 46),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3207,Z7801,Z3207,Z3207⟩⟩,⟨⟨(R Z461 u14 14),Z4688,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1375,Z6122,Z1375,Z1375⟩,⟨(R u112 (R u79 Z2436 79) 112),(R (R Z7253 u30 30) u46 46),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3481⟩,⟨⟨(R u79 Z743 79),Z5186,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u79 Z1595 79),Z6418,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2689 u56 56),(R (R Z7483 u46 46) u80 80),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),Z5530,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),Z6666,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2942 121),(R Z7701 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z262 78),Z4470,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1271 121),(R Z5854 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u42 (R Z2160 u41 41) 42) u58 58),(R Z6992 u30 30),(R (R u42 (R Z2160 u41 41) 42) u58 58),(R (R u42 (R Z2160 u41 41) 42) u58 58)⟩,⟨(R u112 Z3293 112),(R Z7842 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4723 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1396,(R Z6194 u30 30),Z1396,Z1396⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z7342 u64 64),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3547⟩,⟨⟨Z811,(R Z5337 u124 124),Z811,Z811⟩,⟨(R u65 Z1692 65),Z6474,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),Z7543,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4283,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1101 u30 30),Z5576,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1971,(R Z6781 u80 80),Z1971,Z1971⟩,⟨(R u57 (R u43 Z3013 43) 57),(R Z7733 u30 30),(R u57 (R u43 Z3013 43) 57),(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4522,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1317,Z5974,Z1317,Z1317⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z7092,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3357⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5091,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1459,(R Z6278 u46 46),Z1459,Z1459⟩,⟨Z2573,(R (R Z7413 u30 30) u80 80),Z2573,Z2573⟩,Z3594⟩,⟨⟨Z887,(R Z5394 u124 124),Z887,Z887⟩,⟨(R Z1763 u106 106),(R Z6519 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2758 53),(R (R Z7593 u30 30) u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4328,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1128,(R Z5695 u124 124),Z1128,Z1128⟩,⟨Z2008,Z6824,Z2008,Z2008⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7760 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4638 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z6046,Z1341,Z1341⟩,⟨Z2382,(R Z7159 u46 46),Z2382,Z2382⟩,Z3417⟩,⟨⟨(R u78 Z684 78),Z5136,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1535,(R Z6342 u80 80),Z1535,Z1535⟩,⟨Z2634,(R (R Z7445 u30 30) u80 80),Z2634,Z2634⟩,Z3642⟩,⟨⟨(R Z942 u23 23),Z5429,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1828 4),(R (R Z6553 u30 30) u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),(R Z7649 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3962 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z5498,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z6618,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R u57 (R Z2929 u41 41) 57) u58 58),Z7679,(R (R u57 (R Z2929 u41 41) 57) u58 58),(R (R u57 (R Z2929 u41 41) 57) u58 58)⟩⟩,⟨⟨(R u65 Z206 65),Z4398,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u120 (R u87 Z1218 87) 120),(R Z5751 u124 124),(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨(R u112 Z2067 112),(R Z6916 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3231,(R Z7812 u46 46),Z3231,Z3231⟩⟩,⟨⟨Z493,Z4692,Z493,Z493⟩,⟨Z1381,(R Z6130 u30 30),Z1381,Z1381⟩,⟨(R u79 Z2447 79),(R Z7277 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3495⟩,⟨⟨(R u79 Z747 79),Z5315,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6442,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u120 Z2698 120),(R Z7500 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4182,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z5537,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1936,Z6682,Z1936,Z1936⟩,⟨(R u121 Z2977 121),(R Z7711 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z274 78),Z4490,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1279 121),Z5862,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2196 43),(R Z7030 u64 64),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3319⟩,⟨⟨(R u68 Z574 68),(R Z4727 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1412 32),(R Z6218 u46 46),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 (R Z2506 u80 80) 112),(R (R Z7358 u30 30) u46 46),(R u112 (R Z2506 u80 80) 112),(R u112 (R Z2506 u80 80) 112)⟩,Z3560⟩,⟨⟨Z833,Z5357,Z833,Z833⟩,⟨(R u65 Z1703 65),(R Z6489 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2735 53),(R Z7553 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4294,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,(R Z5584 u124 124),Z1110,Z1110⟩,⟨Z1975,(R (R Z6789 u46 46) u80 80),Z1975,Z1975⟩,⟨(R u121 Z3038 121),(R (R Z7737 u30 30) u46 46),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4534,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1327,Z5985,Z1327,Z1327⟩,⟨(R Z2319 u46 46),Z7113,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3375⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5101,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1471 u30 30),(R Z6302 u80 80),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2585 u58 58),(R Z7428 u80 80),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3614⟩,⟨⟨Z899,Z5407,Z899,Z899⟩,⟨(R u43 Z1782 43),(R Z6531 u64 64),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u53 Z2762 53),(R Z7622 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4348,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1160 87),Z5701,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2021,Z6830,Z2021,Z2021⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7767 u30 30) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4645,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1348,(R Z6062 u30 30),Z1348,Z1348⟩,⟨(R u112 (R u78 Z2389 78) 112),(R (R Z7192 u30 30) u80 80),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3424⟩,⟨⟨(R u78 Z688 78),(R Z5145 u124 124),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1545 78),(R Z6361 u30 30),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2649,(R (R Z7450 u30 30) u80 80),Z2649,Z2649⟩,Z3674⟩,⟨⟨(R u87 Z956 87),(R Z5451 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1836 4),(R Z6558 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2899 120),(R Z7656 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z5506 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R Z6638 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2933 121),(R Z7688 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4413,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),Z5826,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z6972 u30 30),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R Z3235 u64 64),(R Z7827 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z543 u107 107),Z4701,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1388,Z6162,Z1388,Z1388⟩,⟨(R u112 Z2485 112),(R Z7292 u64 64),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3503⟩,⟨⟨(R u79 Z751 79),(R Z5324 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1623 32),(R Z6453 u30 30),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2716 u124 124),Z7517,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4187,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z5560,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),(R Z6694 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2999,(R Z7719 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R Z303 u15 15),(R Z4501 u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1302,(R Z5872 u124 124),Z1302,Z1302⟩,⟨(R u43 Z2208 43),(R (R Z7072 u30 30) u80 80),(R u43 Z2208 43),(R u43 Z2208 43)⟩,Z3331⟩,⟨⟨(R u68 Z587 68),Z4731,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1423,(R Z6234 u80 80),Z1423,Z1423⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7382 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3569⟩,⟨⟨(R u65 Z849 65),Z5365,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u42 Z1726 42),(R Z6494 u30 30),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u117 Z2740 117),(R Z7561 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4304 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,(R Z5660 u124 124),Z1116,Z1116⟩,⟨Z1984,Z6801,Z1984,Z1984⟩,⟨Z3072,(R (R Z7744 u30 30) u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z361 68),(R Z4544 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1331,Z5994,Z1331,Z1331⟩,⟨Z2342,Z7123,Z2342,Z2342⟩,Z3382⟩,⟨⟨(R u78 Z635 78),Z5109,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1496,(R (R Z6310 u30 30) u80 80),Z1496,Z1496⟩,⟨Z2607,(R (R Z7433 u64 64) u80 80),Z2607,Z2607⟩,Z3620⟩,⟨⟨Z913,(R Z5416 u124 124),Z913,Z913⟩,⟨Z1814,(R Z6537 u30 30),Z1814,Z1814⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7639 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4360 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R u87 Z1177 87) u119 119),Z5726,(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨(R Z2028 u119 119),(R Z6839 u30 30),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R Z7783 u46 46),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4673,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z6082,Z1358,Z1358⟩,⟨(R u43 Z2412 43),(R Z7228 u30 30),(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3441⟩,⟨⟨(R u78 Z698 78),(R Z5169 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1554 32),Z6374,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2662 u119 119),(R (R Z7460 u64 64) u80 80),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3689⟩,⟨⟨Z970,Z5458,Z970,Z970⟩,⟨(R u68 Z1851 68),(R (R Z6566 u30 30) u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2903 120),Z7662,(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4160,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z5524,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),(R Z6650 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2937 121),(R Z7694 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z244,Z4417,Z244,Z244⟩,⟨Z1256,Z5831,Z1256,Z1256⟩,⟨(R (R Z2131 u106 106) u107 107),Z6979,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3260,(R Z7836 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u4 Z554 4),Z4706,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1392,Z6178,Z1392,Z1392⟩,⟨(R u112 Z2492 112),Z7336,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3530⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z5329,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6462,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2724 53),(R (R Z7527 u30 30) u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3739⟩⟩,⟨⟨⟨Z88,Z4266,Z88,Z88⟩,⟨Z1088,Z5565,Z1088,Z1088⟩,⟨Z1963,Z6734,Z1963,Z1963⟩,⟨(R u57 Z3003 57),(R Z7726 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z4509,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R Z1312 u58 58),Z5958,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2242,Z7084,Z2242,Z2242⟩,Z3351⟩,⟨⟨Z618,(R Z5085 u124 124),Z618,Z618⟩,⟨(R Z1444 u124 124),Z6250,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7397 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3581⟩,⟨⟨Z875,Z5371,Z875,Z875⟩,⟨Z1750,Z6513,Z1750,Z1750⟩,⟨(R u117 Z2750 117),Z7571,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4311,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1124,Z5682,Z1124,Z1124⟩,⟨Z2001,(R Z6819 u30 30),Z2001,Z2001⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7753 u30 30) u64 64),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4628,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1337,Z6010,Z1337,Z1337⟩,⟨Z2347,(R Z7132 u30 30),Z2347,Z2347⟩,Z3388⟩,⟨⟨(R u79 Z640 79),Z5127,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1531,(R Z6326 u80 80),Z1531,Z1531⟩,⟨Z2613,(R Z7439 u80 80),Z2613,Z2613⟩,Z3633⟩,⟨⟨Z917,Z5423,Z917,Z917⟩,⟨Z1818,(R Z6545 u30 30),Z1818,Z1818⟩,⟨(R u117 Z2786 117),(R Z7645 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3861⟩⟩,⟨⟨⟨Z175,Z4366,Z175,Z175⟩,⟨(R (R u87 Z1181 87) u119 119),Z5731,(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨(R Z2053 u56 56),(R Z6859 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3197,(R (R Z7793 u46 46) u64 64),Z3197,Z3197⟩⟩,⟨⟨Z436,(R Z4682 u124 124),Z436,Z436⟩,⟨Z1366,Z6106,Z1366,Z1366⟩,⟨(R u112 Z2429 112),Z7245,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3471⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5180 u124 124),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u87 Z1590 87),Z6406,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2674,(R (R Z7475 u46 46) u80 80),Z2674,Z2674⟩,Z3696⟩,⟨⟨(R u4 Z980 4),Z5463,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z6574,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R Z2907 u119 119) 120),Z7667,(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3930,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z5494,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,Z6606,Z1865,Z1865⟩,⟨(R u57 Z2920 57),(R Z7674 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z187 1),Z4380,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u87 Z1211 87),(R Z5744 u124 124),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u112 Z2061 112),(R Z6878 u46 46),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3208,(R Z7804 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z472 78),Z4689,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1376,Z6125,Z1376,Z1376⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z7254 u30 30),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3488⟩,⟨⟨(R u79 Z744 79),(R Z5190 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z6422,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2690,(R (R (R Z7485 u46 46) u64 64) u80 80),Z2690,Z2690⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4177 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5531,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1919,(R Z6670 u64 64),Z1919,Z1919⟩,⟨(R u121 Z2943 121),Z7702,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4472,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1274 121),Z5856,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R Z7000 u30 30) u64 64),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7843 u46 46),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4724 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1398,Z6202,Z1398,Z1398⟩,⟨(R u112 (R Z2503 u80 80) 112),(R Z7349 u46 46),(R u112 (R Z2503 u80 80) 112),(R u112 (R Z2503 u80 80) 112)⟩,Z3548⟩,⟨⟨(R u1 Z814 1),Z5338,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z6477 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2731 53),(R Z7545 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4284,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1102 u30 30),(R Z5578 u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1972,(R (R Z6783 u30 30) u80 80),Z1972,Z1972⟩,⟨(R u57 Z3014 57),(R Z7734 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4524,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1322,Z5978,Z1322,Z1322⟩,⟨Z2295,(R Z7108 u30 30),Z2295,Z2295⟩,Z3359⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5094,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1464,Z6286,Z1464,Z1464⟩,⟨Z2576,(R (R Z7424 u30 30) u80 80),Z2576,Z2576⟩,Z3595⟩,⟨⟨Z888,Z5395,Z888,Z888⟩,⟨(R Z1764 u106 106),Z6526,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2759 53),(R (R Z7596 u30 30) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4338,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1156 87),Z5696,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2010,(R Z6825 u46 46),Z2010,Z2010⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7762 u30 30) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4640 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1343,Z6054,Z1343,Z1343⟩,⟨(R u78 Z2383 78),(R Z7167 u46 46),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3418⟩,⟨⟨(R u78 Z685 78),Z5137,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1536 78),(R (R Z6346 u64 64) u80 80),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2635,(R (R Z7446 u30 30) u80 80),Z2635,Z2635⟩,Z3645⟩,⟨⟨(R u87 Z948 87),Z5430,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1831 4),(R (R Z6554 u30 30) u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2818 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4126,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z5500 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1883 53),Z6622,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u121 Z2930 121),(R Z7681 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4409 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,Z5752,Z1235,Z1235⟩,⟨(R u120 Z2068 120),(R (R Z6936 u30 30) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3232 u64 64),(R (R Z7814 u46 46) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4697 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1384,Z6138,Z1384,Z1384⟩,⟨(R u112 Z2481 112),(R Z7282 u64 64),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3498⟩,⟨⟨(R u79 Z748 79),Z5316,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1611 32),(R Z6446 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u120 Z2699 120),(R Z7512 u30 30),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4183,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5539 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1937,(R Z6686 u64 64),Z1937,Z1937⟩,⟨(R u121 Z2979 121),Z7713,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z277,Z4493,Z277,Z277⟩,⟨(R u121 Z1280 121),(R Z5866 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2198 43),(R Z7035 u64 64),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3321⟩,⟨⟨(R u68 Z580 68),(R Z4728 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1413 32),Z6222,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2507,(R (R Z7361 u30 30) u64 64),Z2507,Z2507⟩,Z3563⟩,⟨⟨(R u65 Z840 65),Z5358,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z6490 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2736 53),Z7554,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4296,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1113,(R Z5585 u124 124),Z1113,Z1113⟩,⟨Z1976,(R (R Z6792 u64 64) u80 80),Z1976,Z1976⟩,⟨(R u121 Z3040 121),(R Z7738 u30 30),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4536,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,Z5986,Z1328,Z1328⟩,⟨(R (R Z2320 u41 41) u46 46),(R Z7117 u64 64),(R (R Z2320 u41 41) u46 46),(R (R Z2320 u41 41) u46 46)⟩,Z3376⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5103,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1472 u30 30),(R Z6305 u80 80),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2598,(R Z7429 u80 80),Z2598,Z2598⟩,Z3615⟩,⟨⟨Z901,(R Z5409 u124 124),Z901,Z901⟩,⟨Z1788,(R Z6533 u30 30),Z1788,Z1788⟩,⟨(R u53 Z2763 53),(R Z7633 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4352,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1161 87),(R Z5705 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2024 u119 119),Z6831,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3158,(R (R Z7768 u30 30) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z415 65),Z4646,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,Z6070,Z1349,Z1349⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z7197 u80 80),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3425⟩,⟨⟨(R u78 Z695 78),Z5146,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1546 78),(R Z6362 u30 30),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2659,(R (R (R Z7452 u30 30) u64 64) u80 80),Z2659,Z2659⟩,Z3675⟩,⟨⟨Z958,Z5452,Z958,Z958⟩,⟨(R u4 Z1837 4),(R Z6561 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2900 120),Z7657,(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z5507 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),Z6642,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2934 121),(R Z7689 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4414,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1250 57),Z5827,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6974,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3237,(R (R Z7829 u46 46) u64 64),Z3237,Z3237⟩⟩,⟨⟨Z546,Z4702,Z546,Z546⟩,⟨Z1389,(R Z6166 u64 64),Z1389,Z1389⟩,⟨(R u112 Z2486 112),(R Z7295 u80 80),(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3505⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z5325,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6454 u30 30),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z7518 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4188,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z5561,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,(R (R Z6698 u46 46) u64 64),Z1954,Z1954⟩,⟨(R u57 Z3000 57),(R Z7722 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4502 u124 124),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R Z1309 u30 30),(R Z5914 u30 30),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u43 (R Z2210 u41 41) 43),(R Z7077 u80 80),(R u43 (R Z2210 u41 41) 43),(R u43 (R Z2210 u41 41) 43)⟩,Z3337⟩,⟨⟨(R u68 Z592 68),Z4732,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1441 u96 96),Z6238,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7387 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3570⟩,⟨⟨Z859,Z5367,Z859,Z859⟩,⟨(R u42 Z1729 42),Z6498,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u117 Z2741 117),(R Z7566 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4306,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1118,Z5661,Z1118,Z1118⟩,⟨Z1985,(R Z6802 u46 46),Z1985,Z1985⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7747 u30 30) u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4548,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,Z5998,Z1334,Z1334⟩,⟨Z2344,(R Z7124 u46 46),Z2344,Z2344⟩,Z3384⟩,⟨⟨(R u79 Z637 79),(R Z5112 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1497,(R Z6314 u80 80),Z1497,Z1497⟩,⟨Z2608,(R (R Z7434 u30 30) u80 80),Z2608,Z2608⟩,Z3621⟩,⟨⟨Z914,Z5417,Z914,Z914⟩,⟨(R Z1815 u107 107),(R Z6538 u30 30),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7641,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4362,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R u87 Z1178 87) u119 119),Z5727,(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨(R Z2029 u119 119),(R (R Z6847 u30 30) u64 64),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7786 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4674,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,(R Z6086 u46 46),Z1359,Z1359⟩,⟨(R u43 Z2413 43),(R Z7237 u64 64),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3446⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5170,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u32 Z1557 32),(R Z6386 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2665 u119 119),(R (R Z7464 u46 46) u80 80),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3690⟩,⟨⟨(R u4 Z973 4),Z5459,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R (R Z6567 u30 30) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2904 120),(R Z7663 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4166,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5526,Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R Z6652 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2938 121),(R (R Z7696 u30 30) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4418,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5835 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2151 42),(R Z6981 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3261 u119 119),(R Z7837 u46 46),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u4 Z555 4),Z4708,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1393,Z6182,Z1393,Z1393⟩,⟨(R u112 Z2494 112),Z7337,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3531⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z5332,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u1 Z1663 1),Z6464,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),(R (R Z7530 u30 30) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4272,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1097 u30 30),Z5572,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1965,Z6737,Z1965,Z1965⟩,⟨(R u57 Z3010 57),(R Z7727 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z334,Z4510,Z334,Z334⟩,⟨(R (R Z1313 u30 30) u58 58),Z5962,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u43 (R u42 Z2245 42) 43),Z7087,(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,Z3352⟩,⟨⟨Z619,Z5087,Z619,Z619⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6253 u30 30),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7401 u30 30) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3589⟩,⟨⟨Z879,Z5372,Z879,Z879⟩,⟨(R Z1760 u106 106),Z6514,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2751 117),Z7576,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4312,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1125,(R Z5684 u124 124),Z1125,Z1125⟩,⟨Z2003,Z6820,Z2003,Z2003⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7755 u30 30) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4629,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,Z6018,Z1338,Z1338⟩,⟨(R u112 Z2376 112),(R (R Z7133 u30 30) u46 46),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3412⟩,⟨⟨(R u79 Z641 79),Z5130,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u78 Z1532 78),(R Z6330 u80 80),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2619,(R (R Z7440 u46 46) u80 80),Z2619,Z2619⟩,Z3635⟩,⟨⟨(R Z938 u23 23),Z5425,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1822 4),(R Z6546 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2787 117),(R Z7646 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4367,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,Z5738,Z1182,Z1182⟩,⟨(R (R Z2055 u48 48) u56 56),Z6861,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3200,(R Z7795 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z440,(R Z4683 u124 124),Z440,Z440⟩,⟨Z1370,(R Z6110 u80 80),Z1370,Z1370⟩,⟨(R u112 Z2430 112),(R Z7248 u30 30),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3472⟩,⟨⟨(R u78 Z703 78),Z5181,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u79 Z1591 79),(R Z6409 u30 30),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2675,(R (R Z7478 u64 64) u80 80),Z2675,Z2675⟩,Z3707⟩,⟨⟨(R u4 Z982 4),Z5482,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z6582,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R Z2908 u119 119) 120),Z7668,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3950,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R Z5496 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z6610,Z1871,Z1871⟩,⟨(R u57 Z2922 57),Z7675,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z193 1),Z4390,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z5746,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R u120 (R u112 Z2064 112) 120),(R (R Z6880 u46 46) u64 64),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3209,(R Z7808 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z478 78),Z4690,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1377,Z6126,Z1377,Z1377⟩,⟨(R u79 Z2442 79),(R (R Z7256 u30 30) u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3489⟩,⟨⟨(R u79 Z745 79),(R Z5191 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u87 Z1597 87),Z6430,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R Z2691 u56 56),(R (R Z7487 u64 64) u80 80),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4178 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z5534,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z6674 u46 46),Z1924,Z1924⟩,⟨(R u121 Z2944 121),(R Z7704 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z268 78),Z4482,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1276 121),(R Z5860 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2194 43),(R Z7021 u64 64),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R (R Z7845 u46 46) u64 64),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4725 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1401 32),Z6206,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 (R Z2504 u80 80) 112),(R Z7352 u64 64),(R u112 (R Z2504 u80 80) 112),(R u112 (R Z2504 u80 80) 112)⟩,Z3550⟩,⟨⟨(R u1 Z817 1),Z5339,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z6478 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R Z7551 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4290,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,Z5579,Z1103,Z1103⟩,⟨Z1973,(R Z6785 u80 80),Z1973,Z1973⟩,⟨(R u57 (R u43 Z3015 43) 57),(R Z7735 u30 30),(R u57 (R u43 Z3015 43) 57),(R u57 (R u43 Z3015 43) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4530,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1325,Z5982,Z1325,Z1325⟩,⟨(R (R Z2316 u41 41) u46 46),Z7111,(R (R Z2316 u41 41) u46 46),(R (R Z2316 u41 41) u46 46)⟩,Z3372⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5096,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1469 u30 30),(R Z6294 u80 80),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2581 u58 58),(R Z7426 u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3596⟩,⟨⟨Z895,Z5396,Z895,Z895⟩,⟨Z1765,(R Z6529 u64 64),Z1765,Z1765⟩,⟨(R u53 Z2760 53),(R Z7604 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4340,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1157 87),Z5697,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2014,(R Z6828 u64 64),Z2014,Z2014⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7763 u30 30) u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4642,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1346,Z6058,Z1346,Z1346⟩,⟨(R u78 Z2384 78),(R (R Z7169 u46 46) u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3420⟩,⟨⟨(R u78 Z686 78),Z5140,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1543 78),Z6350,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2639,(R (R Z7448 u30 30) u80 80),Z2639,Z2639⟩,Z3651⟩,⟨⟨Z952,Z5446,Z952,Z952⟩,⟨(R u4 Z1833 4),(R (R Z6556 u30 30) u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2820 53),Z7653,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z5501,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R Z6626 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2931 121),(R (R Z7684 u46 46) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4410 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),Z5823,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 (R u112 Z2070 112) 120),(R (R Z6945 u64 64) u80 80),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R Z3233 u64 64),(R Z7816 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4698 u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1386,Z6150,Z1386,Z1386⟩,⟨(R u112 Z2482 112),(R Z7287 u46 46),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3500⟩,⟨⟨(R u79 Z749 79),Z5319,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1612 32),(R Z6448 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u120 Z2704 120),Z7514,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4185,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5540,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1945 u46 46),(R Z6690 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2981 121),Z7715,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z281,Z4494,Z281,Z281⟩,⟨Z1288,(R Z5867 u124 124),Z1288,Z1288⟩,⟨(R u43 Z2206 43),(R Z7070 u80 80),(R u43 Z2206 43),(R u43 Z2206 43)⟩,Z3323⟩,⟨⟨(R u68 Z581 68),Z4729,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1418,Z6226,Z1418,Z1418⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3566⟩,⟨⟨(R u65 Z843 65),(R Z5360 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u42 Z1720 42),(R Z6491 u64 64),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u117 Z2738 117),(R Z7557 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4301 u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1114,Z5586,Z1114,Z1114⟩,⟨Z1977,Z6795,Z1977,Z1977⟩,⟨Z3060,(R Z7739 u30 30),Z3060,Z3060⟩⟩,⟨⟨(R u4 Z352 4),(R Z4541 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,(R Z5989 u30 30),Z1329,Z1329⟩,⟨(R Z2321 u41 41),(R Z7118 u30 30),(R Z2321 u41 41),(R Z2321 u41 41)⟩,Z3378⟩,⟨⟨(R u78 Z631 78),Z5104,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1478,(R Z6306 u80 80),Z1478,Z1478⟩,⟨Z2601,(R (R Z7430 u46 46) u80 80),Z2601,Z2601⟩,Z3616⟩,⟨⟨Z908,Z5411,Z908,Z908⟩,⟨Z1803,(R Z6534 u30 30),Z1803,Z1803⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7636,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4357 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1163 87),(R Z5706 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2026 u119 119),(R Z6835 u46 46),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z7775 u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4647,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1350,Z6074,Z1350,Z1350⟩,⟨(R u78 Z2394 78),(R (R Z7201 u64 64) u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3427⟩,⟨⟨(R u78 Z696 78),Z5147,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1548 u96 96),Z6366,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2660 u119 119),(R Z7455 u80 80),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3677⟩,⟨⟨(R u87 Z961 87),Z5453,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1838 4),(R Z6562 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2901 120),(R Z7659 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),Z5508,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),Z6646,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2935 121),(R Z7692 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z225,Z4415,Z225,Z225⟩,⟨(R u57 Z1253 57),(R Z5829 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),Z6975,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3258 u119 119),(R Z7831 u64 64),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u4 Z548 4),Z4704,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1390,Z6170,Z1390,Z1390⟩,⟨(R u112 Z2488 112),(R (R Z7297 u30 30) u80 80),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3506⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z5326,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6456 u30 30),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2722 53),(R Z7521 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4254,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R Z5563 u124 124),Z1076,Z1076⟩,⟨Z1957,(R Z6710 u64 64),Z1957,Z1957⟩,⟨(R u57 Z3001 57),(R Z7723 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4504 u124 124),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5923,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u43 (R Z2212 u41 41) 43),(R (R Z7078 u46 46) u80 80),(R u43 (R Z2212 u41 41) 43),(R u43 (R Z2212 u41 41) 43)⟩,Z3339⟩,⟨⟨(R Z595 u80 80),Z5080,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6242,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7391 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3572⟩,⟨⟨Z864,Z5368,Z864,Z864⟩,⟨Z1735,Z6501,Z1735,Z1735⟩,⟨(R u117 Z2747 117),Z7567,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4309,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1119,Z5662,Z1119,Z1119⟩,⟨Z1986,Z6803,Z1986,Z1986⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7749 u30 30),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4550,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,Z6002,Z1335,Z1335⟩,⟨Z2345,(R Z7127 u64 64),Z2345,Z2345⟩,Z3385⟩,⟨⟨(R u79 Z638 79),Z5113,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1498,(R Z6318 u80 80),Z1498,Z1498⟩,⟨Z2609,(R Z7435 u80 80),Z2609,Z2609⟩,Z3629⟩,⟨⟨Z915,Z5419,Z915,Z915⟩,⟨(R Z1816 u107 107),(R Z6541 u30 30),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2784 117),(R Z7642 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4364,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R u87 Z1179 87) u119 119),(R Z5729 u124 124),(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z2030,(R Z6855 u64 64),Z2030,Z2030⟩,⟨(R (R (R Z3183 u30 30) u46 46) u58 58),(R Z7790 u64 64),(R (R (R Z3183 u30 30) u46 46) u58 58),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩⟩,⟨⟨(R u65 Z427 65),Z4676,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,Z6094,Z1363,Z1363⟩,⟨Z2415,Z7241,Z2415,Z2415⟩,Z3469⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5171,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u32 Z1560 32),Z6394,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2666,(R (R Z7467 u64 64) u80 80),Z2666,Z2666⟩,Z3691⟩,⟨⟨(R u4 Z976 4),(R Z5461 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R (R Z6568 u30 30) u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2905 120),Z7664,(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4169,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1030 53),Z5527,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1913 117),Z6654,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2939 121),Z7699,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4419,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1268 121),(R Z5836 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R Z6988 u46 46),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58)⟩,⟨(R Z3263 u119 119),(R (R Z7839 u46 46) u64 64),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4721 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,Z6186,Z1394,Z1394⟩,⟨(R u112 Z2497 112),Z7338,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3534⟩,⟨⟨(R u79 Z757 79),Z5334,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1680 u41 41),Z6470,(R Z1680 u41 41),(R Z1680 u41 41)⟩,⟨(R u53 Z2726 53),(R Z7538 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4281,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1098 u30 30),(R Z5574 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,(R Z6744 u46 46),Z1966,Z1966⟩,⟨(R u57 (R u43 Z3011 43) 57),(R (R Z7729 u46 46) u64 64),(R u57 (R u43 Z3011 43) 57),(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4511,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5966,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u42 Z2256 42),Z7089,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3353⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5088,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6254 u30 30),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2560,(R Z7403 u80 80),Z2560,Z2560⟩,Z3591⟩,⟨⟨Z882,Z5391,Z882,Z882⟩,⟨Z1761,(R Z6517 u46 46),Z1761,Z1761⟩,⟨(R (R u117 Z2752 117) u119 119),Z7586,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4322,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1126,Z5685,Z1126,Z1126⟩,⟨Z2004,Z6822,Z2004,Z2004⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7758 u30 30) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z384 u80 80),Z4632,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1339,Z6022,Z1339,Z1339⟩,⟨(R u112 Z2377 112),(R (R Z7136 u30 30) u64 64),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3413⟩,⟨⟨Z644,Z5133,Z644,Z644⟩,⟨Z1533,(R (R Z6333 u46 46) u80 80),Z1533,Z1533⟩,⟨Z2622,(R (R Z7443 u64 64) u80 80),Z2622,Z2622⟩,Z3639⟩,⟨⟨(R Z940 u23 23),Z5426,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1825 4),(R Z6549 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2788 117),(R Z7647 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4368,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1193 32),(R Z5740 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6868 u64 64),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3205,(R Z7796 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u42 Z450 42),(R Z4684 u124 124),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1372,Z6114,Z1372,Z1372⟩,⟨(R u112 (R u79 Z2431 79) 112),(R Z7250 u30 30),(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3475⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z5182,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z6410 u30 30),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2680,(R (R Z7479 u46 46) u80 80),Z2680,Z2680⟩,Z3708⟩,⟨⟨(R u4 Z984 4),(R Z5485 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6594,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R Z2909 u119 119) 120),Z7670,(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3954,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),Z5497,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),(R Z6614 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2927 57),(R Z7677 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4392,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 (R u87 Z1215 87) 120),(R Z5750 u124 124),(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨(R u120 Z2066 120),(R Z6882 u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3211,Z7810,Z3211,Z3211⟩⟩,⟨⟨(R Z490 u106 106),Z4691,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1379,(R Z6129 u30 30),Z1379,Z1379⟩,⟨(R u79 Z2443 79),(R Z7264 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3491⟩,⟨⟨(R u79 Z746 79),Z5192,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u79 Z1598 79),(R Z6434 u46 46),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u120 Z2693 120),(R (R Z7488 u64 64) u80 80),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R Z4180 u124 124),Z35,Z35⟩,⟨(R u117 Z1058 117),Z5536,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1925,Z6678,Z1925,Z1925⟩,⟨(R u121 Z2945 121),(R Z7708 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4484,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1277 121),(R Z5861 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2195 43),(R Z7026 u64 64),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3317,(R (R Z7850 u46 46) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z566 4),(R Z4726 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1407 32),Z6214,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R Z2505 u80 80) 112),(R Z7353 u30 30),(R u112 (R Z2505 u80 80) 112),(R u112 (R Z2505 u80 80) 112)⟩,Z3559⟩,⟨⟨(R u1 Z825 1),Z5355,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z6486,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2734 53),Z7552,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4293,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,Z5580,Z1105,Z1105⟩,⟨Z1974,(R Z6787 u80 80),Z1974,Z1974⟩,⟨(R u121 Z3036 121),(R Z7736 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4532,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,Z5984,Z1326,Z1326⟩,⟨(R (R Z2318 u41 41) u46 46),Z7112,(R (R Z2318 u41 41) u46 46),(R (R Z2318 u41 41) u46 46)⟩,Z3373⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5100,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1470 u30 30),(R Z6298 u80 80),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2582 u58 58),(R Z7427 u80 80),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3613⟩,⟨⟨Z897,(R Z5405 u124 124),Z897,Z897⟩,⟨Z1771,(R Z6530 u64 64),Z1771,Z1771⟩,⟨(R u53 Z2761 53),(R Z7617 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4346,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1158 87),Z5700,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2016,(R Z6829 u30 30),Z2016,Z2016⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4644,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,(R Z6061 u30 30),Z1347,Z1347⟩,⟨(R u112 Z2388 112),(R Z7191 u80 80),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3422⟩,⟨⟨(R u78 Z687 78),Z5142,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1544,Z6358,Z1544,Z1544⟩,⟨Z2648,(R (R (R Z7449 u30 30) u46 46) u80 80),Z2648,Z2648⟩,Z3671⟩,⟨⟨(R u87 Z954 87),Z5448,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1834 4),(R Z6557 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2896 120),Z7654,(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z5502,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),Z6634,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2932 121),(R Z7686 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4412 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z5825 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2072 120),Z6959,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3234 u64 64),(R Z7822 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4700 u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1387,(R Z6154 u46 46),Z1387,Z1387⟩,⟨(R u112 Z2483 112),(R (R Z7289 u46 46) u64 64),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3501⟩,⟨⟨(R u79 Z750 79),Z5321,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1614 32),Z6450,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u120 Z2705 120),Z7516,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4186,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5541,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1948 u46 46),(R Z6692 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7717 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4496,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1296,Z5868,Z1296,Z1296⟩,⟨(R u43 Z2207 43),(R Z7071 u80 80),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3327⟩,⟨⟨(R u68 Z586 68),Z4730,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1422,(R Z6230 u64 64),Z1422,Z1422⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7379 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3568⟩,⟨⟨(R u65 Z845 65),Z5362,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1723 42),(R Z6493 u30 30),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u117 Z2739 117),Z7558,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4302 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1115,Z5655,Z1115,Z1115⟩,⟨Z1982,Z6798,Z1982,Z1982⟩,⟨Z3061,(R (R Z7740 u30 30) u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z353 4),(R Z4542 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,(R Z5990 u30 30),Z1330,Z1330⟩,⟨Z2325,Z7122,Z2325,Z2325⟩,Z3380⟩,⟨⟨(R u78 Z633 78),Z5107,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1495,(R (R Z6309 u30 30) u80 80),Z1495,Z1495⟩,⟨Z2602,(R Z7431 u80 80),Z2602,Z2602⟩,Z3619⟩,⟨⟨Z911,(R Z5415 u124 124),Z911,Z911⟩,⟨(R Z1813 u107 107),(R Z6536 u30 30),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7637,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4358 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1172 87),Z5707,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2027 u119 119),(R Z6838 u64 64),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z7781 u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4648,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,Z6078,Z1355,Z1355⟩,⟨Z2401,(R Z7226 u64 64),Z2401,Z2401⟩,Z3428⟩,⟨⟨(R u78 Z697 78),Z5166,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,⟨(R Z2661 u119 119),(R (R Z7457 u46 46) u80 80),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3684⟩,⟨⟨Z967,Z5456,Z967,Z967⟩,⟨(R u68 Z1848 68),(R (R Z6565 u30 30) u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2902 120),Z7661,(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z5521,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),(R Z6649 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2936 121),(R (R Z7693 u30 30) u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z228,Z4416,Z228,Z228⟩,⟨(R u57 Z1254 57),Z5830,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),Z6976,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3259 u119 119),(R Z7833 u46 46),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u4 Z551 4),Z4705,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1391,(R Z6174 u80 80),Z1391,Z1391⟩,⟨(R u112 Z2491 112),Z7335,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3527⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5328,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6458,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2723 53),(R Z7522 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4258,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,Z5564,Z1082,Z1082⟩,⟨Z1962,(R Z6712 u64 64),Z1962,Z1962⟩,⟨(R u57 (R u43 Z3002 43) 57),Z7724,(R u57 (R u43 Z3002 43) 57),(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4506,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5954,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u43 (R Z2213 u41 41) 43),(R (R Z7081 u64 64) u80 80),(R u43 (R Z2213 u41 41) 43),(R u43 (R Z2213 u41 41) 43)⟩,Z3341⟩,⟨⟨Z599,Z5082,Z599,Z599⟩,⟨(R (R Z1443 u96 96) u124 124),Z6246,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7392 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3575⟩,⟨⟨Z873,(R Z5370 u124 124),Z873,Z873⟩,⟨Z1744,Z6502,Z1744,Z1744⟩,⟨(R u117 Z2748 117),Z7570,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4310,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1123,Z5681,Z1123,Z1123⟩,⟨Z1995,Z6818,Z1995,Z1995⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7751 u30 30),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4552,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1336,Z6006,Z1336,Z1336⟩,⟨Z2346,(R Z7128 u30 30),Z2346,Z2346⟩,Z3386⟩,⟨⟨(R u79 Z639 79),Z5114,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1499,(R Z6322 u80 80),Z1499,Z1499⟩,⟨Z2611,(R Z7438 u80 80),Z2611,Z2611⟩,Z3632⟩,⟨⟨Z916,Z5420,Z916,Z916⟩,⟨(R Z1817 u107 107),(R Z6542 u30 30),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2785 117),(R Z7643 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4365,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R u87 Z1180 87) u119 119),Z5730,(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨(R Z2052 u48 48),Z6858,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R Z7791 u46 46),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4681 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,(R Z6098 u64 64),Z1364,Z1364⟩,⟨(R u43 Z2418 43),Z7243,(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3470⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z5178,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1566,(R Z6398 u64 64),Z1566,Z1566⟩,⟨Z2668,(R (R Z7473 u64 64) u80 80),Z2668,Z2668⟩,Z3692⟩,⟨⟨(R u4 Z978 4),Z5462,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z6570,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R Z2906 u119 119) 120),(R Z7666 u64 64),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4170,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z5529 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),(R Z6658 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2941 121),Z7700,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4420,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1270 121),Z5837,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R Z6991 u64 64),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58)⟩,⟨(R u120 Z3292 120),(R Z7841 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4722 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1395 32),(R Z6193 u30 30),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2501 112),Z7340,(R u112 Z2501 112),(R u112 Z2501 112)⟩,Z3546⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5335,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u65 Z1689 65),Z6472,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),(R Z7542 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4282,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1100 u30 30),Z5575,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1968,Z6767,Z1968,Z1968⟩,⟨(R u57 Z3012 57),(R Z7731 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4512,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1316,(R Z5970 u80 80),Z1316,Z1316⟩,⟨(R u42 Z2258 42),(R Z7091 u46 46),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3355⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5090,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1447,Z6262,Z1447,Z1447⟩,⟨Z2572,(R (R Z7410 u64 64) u80 80),Z2572,Z2572⟩,Z3593⟩,⟨⟨Z885,Z5392,Z885,Z885⟩,⟨(R Z1762 u106 106),(R Z6518 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2753,(R Z7588 u30 30),Z2753,Z2753⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4326,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1127,Z5686,Z1127,Z1127⟩,⟨Z2005,Z6823,Z2005,Z2005⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7759 u30 30) u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z387,(R Z4637 u124 124),Z387,Z387⟩,⟨Z1340,(R Z6042 u80 80),Z1340,Z1340⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z7144 u64 64),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3415⟩,⟨⟨(R u78 Z683 78),(R Z5135 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1534 78),(R (R Z6334 u46 46) u80 80),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2623,(R (R Z7444 u30 30) u80 80),Z2623,Z2623⟩,Z3641⟩,⟨⟨Z941,(R Z5428 u124 124),Z941,Z941⟩,⟨(R u4 Z1827 4),(R Z6550 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2789 117),(R (R Z7648 u30 30) u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4374,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1196 32),Z5741,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u112 Z2058 112),(R Z6873 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3206,Z7797,Z3206,Z3206⟩⟩,⟨⟨(R u42 Z456 42),Z4686,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1373,Z6118,Z1373,Z1373⟩,⟨(R u112 Z2435 112),(R Z7252 u30 30),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3477⟩,⟨⟨(R u79 Z742 79),(R Z5184 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u87 Z1594 87),Z6414,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2681,(R (R Z7482 u64 64) u80 80),Z2681,Z2681⟩,Z3710⟩,⟨⟨(R u4 Z986 4),Z5486,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R Z6598 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R Z2910 u119 119) 120),(R Z7672 u64 64),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29092 ok29092)
