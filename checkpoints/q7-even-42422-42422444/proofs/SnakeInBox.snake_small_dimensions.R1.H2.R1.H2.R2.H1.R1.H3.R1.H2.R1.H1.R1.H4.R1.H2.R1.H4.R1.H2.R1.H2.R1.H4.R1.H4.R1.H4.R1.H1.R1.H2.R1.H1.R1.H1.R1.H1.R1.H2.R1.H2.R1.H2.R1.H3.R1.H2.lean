import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s41543 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391829) (lf 8560145015501272629268) (lf 155653)) (node (lf 12013838499) (lf 774704903854850076) (lf 12013838499) (lf 12013838499)) (node (lf 116561924366468) (lf 864791188308705334) (lf 116561924366468) (lf 116561924366468)) (node (lf 1925347) (lf 1130496976098770982) (lf 1925347) (lf 1925347))) (node (node (lf 1155211) (lf 3473791) (lf 7969885235038023893014) (lf 1155211)) (node (lf 58827831894059) (lf 7822194198753371848744) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 1008923970718318650) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 7305541231908302716936) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 864790093561856052) (lf 7674755351953225105444) (lf 10403094675)) (node (lf 1080969475229286544) (lf 963862685945610280) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 46734814781461) (lf 1053959967663145046) (lf 46734814781461) (lf 46734814781461)) (node (lf 991349) (lf 7305658325498614562824) (lf 991349) (lf 991349))) (node (node (lf 85232590831888008332066826) (lf 954875280248963148) (lf 8560226106682844512324) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 819754092120686644) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967257) (lf 1130512367516958732) (lf 8120967257) (lf 8120967257)) (node (lf 3277079) (lf 7231799293808627335180) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3318163) (lf 6272586621870053474326) (lf 1204363)) (node (lf 95119098552483) (lf 8855247889082935050268) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159879) (lf 8633941017687197483062) (lf 7047159879) (lf 7047159879)) (node (lf 16040927431) (lf 1130517867088445482) (lf 16040927431) (lf 16040927431))) (node (node (lf 112710479126669) (lf 1008892087766876188) (lf 7674566195271317061658) (lf 112710479126669)) (node (lf 11068316684945203691532) (lf 8855247895680004816936) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449731147) (lf 7896161332227578953792) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143666798638) (lf 8191020976244990836744) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 83418980840616371454885892) (lf 1116991672695062580) (lf 7674728331454972461094) (lf 83418980840616371454885892)) (node (lf 99517816152213) (lf 810742494819418156) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 1117024657037197402) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130743) (lf 7305766411889671651336) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478020867438799912972) (lf 1053958870366240852) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564735) (lf 1008905279020417076) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 1130525562193559572) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260711) (lf 6272613637970259607564) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3211631) (lf 8560009908611962896406) (lf 11074084997)) (node (lf 100616656707747) (lf 85768618328092) (lf 100616656707747) (lf 100616656707747)) (node (lf 12101532535098593280008) (lf 963870381855916086) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1108016365787725990) (lf 1103509465208782916) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 1187975) (lf 963862688294420520) (lf 7231862355198526914592) (lf 1187975)) (node (lf 7449468967) (lf 963862685005856808) (lf 7449468967) (lf 7449468967)) (node (lf 6510223439) (lf 7896161338824648720460) (lf 6510223439) (lf 6510223439)) (node (lf 16175194349) (lf 8781325793804024987656) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838921751) (lf 100064887078966) (lf 8781505956480817807402) (lf 5838921751)) (node (lf 135801968320663) (lf 8855256905078282829868) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 138004682154094) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007277) (lf 8781541966586139164680) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 123154362826848) (lf 6375612447) (lf 6375612447)) (node (lf 4362575905) (lf 8265060178308352278580) (lf 4362575905) (lf 4362575905)) (node (lf 6376054815) (lf 1130493676758532122) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 7231799298206673846292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3449251) (lf 8191120063133374562326) (lf 1630343)) (node (lf 7046766601) (lf 8855392004271011168284) (lf 7046766601) (lf 7046766601)) (node (lf 1053954476615417994) (lf 105559827677242) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712016041) (lf 1130534362313244752) (lf 16712016041) (lf 16712016041))) (node (node (lf 9731940489) (lf 864785695783780396) (lf 8191264183819008819232) (lf 9731940489)) (node (lf 16174817455) (lf 7822338313941447966760) (lf 16174817455) (lf 16174817455)) (node (lf 1080987069898670284) (lf 9150639015030982262860) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13651122103079349665842) (lf 7969714090555602108424) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5972877321) (lf 128651921014842) (lf 7969885257028256448574) (lf 5972877321)) (node (lf 991287) (lf 8265060173910305767468) (lf 991287) (lf 991287)) (node (lf 66526426882133) (lf 1130514566271811592) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 5534689831825006821388) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938193) (lf 6641584557038233780252) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 8855401024664405458996) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 1130507970812559392) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293511) (lf 6125039689778361270292) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 8191237155624174780436) (lf 548883)) (node (lf 15235080355) (lf 8855211860285916020764) (lf 15235080355) (lf 15235080355)) (node (lf 118211393151171) (lf 100061598400566) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442787) (lf 1130514568285077542) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 756690508633669660) (lf 8191291199919214952470) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 8633850937998068514856) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8117504253868195217548) (lf 136347495645242) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 8190984947447971807240) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013723795) (lf 954862086377865268) (lf 7010528451209908797478) (lf 12013723795)) (node (lf 3959840803) (lf 92365688356904) (lf 3959840803) (lf 3959840803)) (node (lf 12544308434414017740820) (lf 8855446079352376918102) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2040053) (lf 8191102041038283653128) (lf 2040053) (lf 2040053))) (node (node (lf 10470252682) (lf 1008918476045942860) (lf 8560226107782356140102) (lf 10470252682)) (node (lf 11584834534455803985946) (lf 7896026217641687826484) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136904298930391) (lf 1130531059214909452) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277083) (lf 8559964867118130970636) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3490145) (lf 7674539171474529533974) (lf 1597587)) (node (lf 95119098552453) (lf 7527091322972686172188) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047094341) (lf 7896125297933001785398) (lf 7047094341) (lf 7047094341)) (node (lf 15637995687) (lf 1130534359763107882) (lf 15637995687) (lf 15637995687))) (node (node (lf 112711552966797) (lf 1116978478555529244) (lf 7674593216869081333786) (lf 112711552966797)) (node (lf 15906218155) (lf 7527091329569755938856) (lf 15906218155) (lf 15906218155)) (node (lf 14027448523) (lf 9150539929242110165056) (lf 14027448523) (lf 14027448523)) (node (lf 16175194319) (lf 5903633718300100444168) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626117) (lf 100064886734902) (lf 7969885243834116915238) (lf 99516339626117)) (node (lf 134152566636692) (lf 7896017206044386557996) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232641470535) (lf 1080992560946430052) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 117656804606038) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 1116991671687921716) (lf 4228341815) (lf 4228341815)) (node (lf 15101305037) (lf 1130491477466808342) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 7453205258689818394636) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 7453223278585886048278) (lf 13221601413)) (node (lf 12282290339) (lf 7527136358968959959068) (lf 12282290339) (lf 12282290339)) (node (lf 58829979639883) (lf 8634085132875273601078) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584161893) (lf 1130517868967493702) (lf 7584161893) (lf 7584161893))) (node (node (lf 1695883) (lf 1008898684836642856) (lf 8560027928508030550048) (lf 1695883)) (node (lf 1564847) (lf 1053934678895444008) (lf 1564847) (lf 1564847)) (node (lf 5436448785) (lf 8855392030659290234956) (lf 5436448785) (lf 5436448785)) (node (lf 132507057856721) (lf 6272586614173472079880) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117657878806662) (lf 1080963975456096310) (lf 7674737340853250474026) (lf 117657878806662)) (node (lf 1107986125593821334) (lf 963864884029112364) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 118211661586583) (lf 675614718748180488) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986864191) (lf 8560199052099731406856) (lf 7986864191) (lf 7986864191))) (node (node (lf 4228112407) (lf 1117015862219309152) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 9150503893848021368884) (lf 1597507) (lf 1597507)) (node (lf 15034212566) (lf 1130507970409906202) (lf 15034212566) (lf 15034212566)) (node (lf 3244351) (lf 7969669061156398088212) (lf 3244351) (lf 3244351)))) (node (node (node (lf 335881) (lf 3219847) (lf 7674701301061115166742) (lf 335881)) (node (lf 11342766217) (lf 1053928081825939484) (lf 11342766217) (lf 11342766217)) (node (lf 44535388921869) (lf 954875276826345530) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 1130534362850115672) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 94567328858156) (lf 7231871364596804927524) (lf 10805715081)) (node (lf 12953428113) (lf 8633995053186144632872) (lf 12953428113) (lf 12953428113)) (node (lf 1080987069898670224) (lf 8634040113371674230868) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007219) (lf 6272631650169745866760) (lf 2007219) (lf 2007219))) (node (node (lf 172041) (lf 918839886160166976) (lf 8560199081786545356862) (lf 172041)) (node (lf 434217) (lf 8265096202707324796972) (lf 434217) (lf 434217)) (node (lf 6510288983) (lf 1103509461182251016) (lf 6510288983) (lf 6510288983)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765))) (node (node (lf 123156108116112) (lf 7527028272577902870556) (lf 123156108116112) (lf 123156108116112)) (node (lf 55531042021443) (lf 1080962874132348980) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961617) (lf 1130522264463933472) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457353) (lf 7305631310497920057364) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 8560199058696801173524) (lf 1138821)) (node (lf 55528357404707) (lf 7084360458003596869660) (lf 55528357404707) (lf 55528357404707)) (node (lf 963883583311200390) (lf 1080963973643714614) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13134604255219359170596) (lf 1130525563401519142) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 24740957888517) (lf 819740903148535836) (lf 8781650060673777647638) (lf 24740957888517)) (node (lf 8633859947400709554314) (lf 7084360464600666636328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 136347495727162) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 6124985639985762959368) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 1008905281637974068) (lf 7231979452087373643814) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 8634085125178692206632) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 9150666042126304673878) (lf 121510599237829) (lf 121510599237829)) (node (lf 991351) (lf 7231889363602151653384) (lf 991351) (lf 991351))) (node (node (lf 18143888236565) (lf 1080976070084001868) (lf 8191327260602071187536) (lf 18143888236565)) (node (lf 4094124077) (lf 8633895980591412068404) (lf 4094124077) (lf 4094124077)) (node (lf 1117015867454570708) (lf 1130491477332590612) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3490077) (lf 6272586616372495335436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3457381) (lf 6272613643467817746454) (lf 872488965)) (node (lf 774711505958748292) (lf 8633895967397272535068) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7046995977) (lf 8633995060882726027318) (lf 7046995977) (lf 7046995977)) (node (lf 16577847495) (lf 1130517868430622782) (lf 16577847495) (lf 16577847495))) (node (node (lf 7527046286980976582794) (lf 810740301231980584) (lf 8191210137324945391642) (lf 7527046286980976582794)) (node (lf 15906218125) (lf 8264961092519480180776) (lf 15906218125) (lf 15906218125)) (node (lf 13893198023) (lf 8634085138372831739968) (lf 13893198023) (lf 13893198023)) (node (lf 1080995317913600174) (lf 7010438362724686807048) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 810733704834072708) (lf 954863185621057590) (lf 8560199068592405823526) (lf 810733704834072708)) (node (lf 4228309015) (lf 8633886968994110799916) (lf 4228309015) (lf 4228309015)) (node (lf 103367511432038939215151174) (lf 137997837049864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708437736) (lf 8191237149027105013768) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 720662262378037388) (lf 1117010364392734806) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691372719) (lf 864790090541957172) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832738461) (lf 1130512368188047382) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 7453232280287582666764) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7305658333195195957270) (lf 7231862348606289805445)) (node (lf 2751782949) (lf 864776897073512476) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385855918090) (lf 1116992771199893558) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047258153) (lf 1130534361642156102) (lf 7047258153) (lf 7047258153))) (node (node (lf 927837190414745734) (lf 1053934681110429736) (lf 7674701306558673305632) (lf 927837190414745734)) (node (lf 16040452267) (lf 7822284270745919422504) (lf 16040452267) (lf 16040452267)) (node (lf 7583965201) (lf 9150548943038434689100) (lf 7583965201) (lf 7583965201)) (node (lf 1085498367919587536) (lf 7674539163777948139528) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214780949) (lf 112159514787898) (lf 8560199070791429079082) (lf 2214780949)) (node (lf 3691421737) (lf 1080958476085575724) (lf 3691421737) (lf 3691421737)) (node (lf 8191327264458147414166) (lf 1130493675550572552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640652350) (lf 8560226073697495678984) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 4362346525) (lf 136348502524004) (lf 4362346525) (lf 4362346525)) (node (lf 6644392003) (lf 954862083760619572) (lf 6644392003) (lf 6644392003)) (node (lf 1843297) (lf 1130517866014703642) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 6125012668180596998164) (lf 3375425) (lf 3375425)))) (node (node (node (lf 756683911430455428) (lf 3441021) (lf 8781505945485701529622) (lf 756683911430455428)) (node (lf 15637749925) (lf 9150593952646429409308) (lf 15637749925) (lf 15637749925)) (node (lf 1495237412451287052) (lf 1080976068271767610) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630361895557480490) (lf 5460866824533992112136) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14027071633) (lf 1080958477897957420) (lf 8560036937906308562980) (lf 14027071633)) (node (lf 16174817449) (lf 954855486019764264) (lf 16174817449) (lf 16174817449)) (node (lf 6107603027) (lf 1008922871475208276) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 7453223270889304653832) (lf 2023603) (lf 2023603))) (node (node (lf 729121) (lf 105562445135936) (lf 8781623061066245931070) (lf 729121)) (node (lf 8120705065) (lf 1008900880974168108) (lf 8120705065) (lf 8120705065)) (node (lf 6510288981) (lf 1130484879725854732) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 756690506016423964) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 8855446060660679245876) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764496) (lf 1130496975964553252) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260747) (lf 7010501419716539875348) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 8560289130689348747284) (lf 1138823)) (node (lf 55528894341157) (lf 810733700873879580) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294601) (lf 7896071254737473241142) (lf 4765294601) (lf 4765294601)) (node (lf 16040927459) (lf 1130511270018580522) (lf 16040927459) (lf 16040927459))) (node (node (lf 81000833945388945089052676) (lf 954848891969896476) (lf 7010483408616565243930) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 810740297943646248) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 7822338327135587500096) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929839) (lf 7305577260705321746440) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3557007381) (lf 1053941275965161483) (lf 8191210143922015158310) (lf 3557007381)) (node (lf 4094074917) (lf 1116985074618499112) (lf 4094074917) (lf 4094074917)) (node (lf 9003002018649834406084) (lf 1117015860944044122) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974903) (lf 7969759126551875895304) (lf 974903) (lf 974903))) (node (node (lf 18143888187405) (lf 116557561413716) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575901) (lf 918833285130829876) (lf 4362575901) (lf 4362575901)) (node (lf 52232909905995) (lf 1103489670777962516) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227941) (lf 7453178237092054122508) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 7453205264187376533526) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 954848888547131420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159817) (lf 8265096208204882935862) (lf 7047159817) (lf 7047159817)) (node (lf 1108016365787955398) (lf 1130534361105285182) (lf 1108016365787955398) (lf 1108016365787955398))) (node (node (lf 647185) (lf 864783496760524840) (lf 7969903251635556663322) (lf 647185)) (node (lf 3154468903) (lf 9150404808059149271080) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 1116998268758032448) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713640) (lf 7674521149379438624776) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 954862087519248516) (lf 100064886997046) (lf 7305766430581369323562) (lf 954862087519248516)) (node (lf 105015642841239) (lf 7084369473998944649260) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 138001460928574) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056427) (lf 7674737322161552801800) (lf 2056427) (lf 2056427))) (node (node (lf 990879889489035404) (lf 128649974726663) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105565935550638) (lf 8855301945472603127860) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338139) (lf 1130522263792844822) (lf 6510338139) (lf 6510338139)) (node (lf 3473717) (lf 7674755338759085572108) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3252619) (lf 8781397859094644441110) (lf 581639)) (node (lf 7046766631) (lf 8265060165114212745244) (lf 7046766631) (lf 7046766631)) (node (lf 129206375243971) (lf 918839882200645690) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121032745) (lf 1130531063375659082) (lf 8121032745) (lf 8121032745))) (node (node (lf 5435957261) (lf 810742500255236140) (lf 7453376406470775062560) (lf 5435957261)) (node (lf 11745468585) (lf 864783494143279144) (lf 11745468585) (lf 11745468585)) (node (lf 132506252353741) (lf 9150593979034708475980) (lf 132506252353741) (lf 132506252353741)) (node (lf 974899) (lf 7231844327605877866504) (lf 974899) (lf 974899))) (node (node (lf 2214780937) (lf 123151745236999) (lf 7969876249829001691198) (lf 2214780937)) (node (lf 532535) (lf 864785693166534700) (lf 532535) (lf 532535)) (node (lf 9076798001593970114710) (lf 1130511267736879112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 8781623031379431981064) (lf 3227907) (lf 3227907))) (node (node (lf 6509830161) (lf 1117021359777448042) (lf 6509830161) (lf 6509830161)) (node (lf 15235326147) (lf 963869282344288308) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738332016672) (lf 1130531060154433562) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3547567) (lf 7305604288900155785236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106507) (lf 3359103) (lf 8191237156723686408214) (lf 106507)) (node (lf 1400875) (lf 6641602578033813061672) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1053958868151468090) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411765419) (lf 6051162634893771505672) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 819754097556504628) (lf 7969849213937586257956) (lf 1812127763)) (node (lf 1080969475363537064) (lf 8855392010868080934952) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 14295916691) (lf 1117009263874310228) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 8781388844198808289288) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 1053947875249963072) (lf 8191246189211708604484) (lf 50031738724379)) (node (lf 34638710399019) (lf 1080958476085919788) (lf 34638710399019) (lf 34638710399019)) (node (lf 729173) (lf 1130493675819008012) (lf 729173) (lf 729173)) (node (lf 3293455) (lf 8191020978444014092300) (lf 3293455) (lf 3293455))) (node (node (lf 3422904355) (lf 6641602571436743295004) (lf 3422904355) (lf 3422904355)) (node (lf 954875284410613892) (lf 1116991671688265780) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859683) (lf 1130517866685792292) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 7453232284685629177876) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 7305793440084505690132) (lf 286725)) (node (lf 15235063971) (lf 8264916049926136627228) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 918834384642457654) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 1130507971215212582) (lf 1859779) (lf 1859779))) (node (node (lf 1269899) (lf 3506559) (lf 8191246163922941165590) (lf 1269899)) (node (lf 58827831861283) (lf 774711500924616744) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323533) (lf 123151745499194) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224435015574619766954) (lf 7453115184498247565320) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12013707411) (lf 864790093830291508) (lf 8560226089090658467876) (lf 12013707411)) (node (lf 1466419) (lf 8855401018067335692328) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 1080981565830021206) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958565) (lf 7453232278088559411208) (lf 958565) (lf 958565))) (node (node (lf 85232590957989897477251082) (lf 954875280517398604) (lf 8560262135479863541828) (lf 85232590957989897477251082)) (node (lf 32439015923739) (lf 7084369478396991160372) (lf 32439015923739) (lf 32439015923739)) (node (lf 991321) (lf 1130514566540247052) (lf 991321) (lf 991321)) (node (lf 3293463) (lf 7453160222693544607756) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3408225) (lf 7010456384819777716246) (lf 1335435)) (node (lf 99517145063587) (lf 9150395794262824747036) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973270537) (lf 8855301946572114755638) (lf 5973270537) (lf 5973270537)) (node (lf 16040927399) (lf 1130522265135022122) (lf 16040927399) (lf 16040927399))) (node (node (lf 95118293049477) (lf 85771235917852) (lf 8191075029336124031002) (lf 95118293049477)) (node (lf 1351112876580175884) (lf 9150395800859894513704) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 6375989319) (lf 8265096213702441074752) (lf 6375989319) (lf 6375989319)) (node (lf 16175194347) (lf 8559955857719852957704) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626131) (lf 1116991671687872523) (lf 7969876236634862157862) (lf 99516339626131)) (node (lf 134152566751396) (lf 7084360466799689891884) (lf 134152566751396) (lf 134152566751396)) (node (lf 1761367) (lf 1117015860944076896) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 7453340364479616499720) (lf 2023639) (lf 2023639))) (node (node (lf 88521223397525) (lf 1080980467862077524) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 98962757861428) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275482) (lf 1103509461987557396) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309863) (lf 7010483400919983849484) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 8781370837496880168982) (lf 13221568645)) (node (lf 11342766243) (lf 1053928081825677340) (lf 11342766243) (lf 11342766243)) (node (lf 1663051) (lf 9150548930943806783542) (lf 1663051) (lf 1663051)) (node (lf 1108016365385072806) (lf 1130531062973005892) (lf 1108016365385072806) (lf 1108016365385072806))) (node (node (lf 1433745) (lf 963862688562855976) (lf 7305649331493499338784) (lf 1433745)) (node (lf 7449600047) (lf 92365017006120) (lf 7449600047) (lf 7449600047)) (node (lf 7583965263) (lf 8265096220299510841420) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074449) (lf 5903651732698609958920) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546408279781031942) (lf 1053942377423388726) (lf 7453367404769078444074) (lf 84023517546408279781031942)) (node (lf 855784546461073558) (lf 9150404810258172526636) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804250415255) (lf 1130480481410842632) (lf 135804250415255) (lf 135804250415255)) (node (lf 1941725) (lf 7674755336560062316552) (lf 1941725) (lf 1941725))) (node (node (lf 2080595991) (lf 123154631262304) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047702560) (lf 918833286741590068) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 105784551419033653416149022) (lf 1130494776270176282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 7305586274501646270484) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3473785) (lf 7231979443291280621590) (lf 1122313)) (node (lf 11342766245) (lf 9150539909450900865052) (lf 11342766245) (lf 11342766245)) (node (lf 1053955576127045770) (lf 1053947873035026490) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803241) (lf 1103503968992739416) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10805715085) (lf 918828891312324652) (lf 8191327234213792120864) (lf 10805715085)) (node (lf 12953428137) (lf 918826689000734760) (lf 12953428137) (lf 12953428137)) (node (lf 1008921229322190992) (lf 9150666036628746534988) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023669) (lf 8191075019440519381000) (lf 2023669) (lf 2023669))) (node (node (lf 729111) (lf 128649974464523) (lf 7674755366246876266558) (lf 729111)) (node (lf 4362510377) (lf 918828888695078956) (lf 4362510377) (lf 4362510377)) (node (lf 5973401685) (lf 1130517864806744072) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 5682263784414951669772) (lf 3416479) (lf 3416479))) (node (node (lf 123708011454621) (lf 6715371533333206204444) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 9150548929844295155764) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 1130512368859136032) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342663) (lf 6272613642368306118676) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 8560172037099036901396) (lf 548899)) (node (lf 12013887651) (lf 9150359765465805717532) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 1008906378532044854) (lf 13893165251) (lf 13893165251)) (node (lf 55531981545509) (lf 936839989810561062) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 24740152582149) (lf 774704907143184412) (lf 8560226081394077073430) (lf 24740152582149)) (node (lf 90068884532267569981440010) (lf 9150359772062875484200) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 1117015860944044090) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 5534689829625983565832) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 963869285364187188) (lf 7453250308979743342630) (lf 14161207443)) (node (lf 3959840787) (lf 1053934678895706152) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486509076) (lf 9150593984532266614870) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007253) (lf 8560036922513145774088) (lf 2007253) (lf 2007253))) (node (node (lf 85772310036618) (lf 112159246549068) (lf 8191327255104513048646) (lf 85772310036618)) (node (lf 11584825526706189451290) (lf 819754094268170292) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930389) (lf 1130534357749841932) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293467) (lf 5903651734897633214476) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3514795) (lf 8191048005539336503318) (lf 1597603)) (node (lf 99517145063557) (lf 7822239228152575868956) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436383241) (lf 918834385582129206) (lf 5436383241) (lf 5436383241)) (node (lf 16040878279) (lf 1130511271360757822) (lf 16040878279) (lf 16040878279))) (node (node (lf 6346382602072256233604) (lf 1116978478823964700) (lf 8191102050933888303130) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 7822239234749645635624) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 8265105220901695832128) (lf 14027448519) (lf 14027448519)) (node (lf 16175194287) (lf 6051207670890045292552) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 864791193073483830) (lf 8191246172719034187814) (lf 117108525670533)) (node (lf 1499191) (lf 810742496966901804) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1117021358502264932) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164312) (lf 7453367386077380771848) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506840682645) (lf 117657073041494) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341807) (lf 7527136372163099492404) (lf 4228341807) (lf 4228341807)) (node (lf 15101304989) (lf 1130494776001740822) (lf 15101304989) (lf 15101304989)) (node (lf 3260715) (lf 7674566187574735667212) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 8781388851895389683734) (lf 11074183301)) (node (lf 12282355879) (lf 7822284264148849655836) (lf 12282355879) (lf 12282355879)) (node (lf 58829979607107) (lf 9150593966940080570422) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129454227497) (lf 1130522267014070342) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1433735) (lf 92368037249064) (lf 7453232291282698944544) (lf 1433735)) (node (lf 1958063) (lf 1080956277062320168) (lf 1958063) (lf 1958063)) (node (lf 62128917192781) (lf 9150539935839179931724) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177961) (lf 7010456377123196321800) (lf 16175177961) (lf 16175177961))) (node (node (lf 963870385950048390) (lf 1116992772206690358) (lf 8781541985277836836906) (lf 963870385950048390)) (node (lf 1107989974220062870) (lf 1008900880973905964) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976533143) (lf 1130485978969063432) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986733119) (lf 8781559980984648679432) (lf 7986733119) (lf 7986733119))) (node (node (lf 6375596055) (lf 128652189450340) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 7896161325630509187124) (lf 5033730115) (lf 5033730115)) (node (lf 15034212558) (lf 1130511268944838682) (lf 15034212558) (lf 15034212558)) (node (lf 3277119) (lf 8559964871516177481748) (lf 3277119) (lf 3277119)))) (node (node (node (lf 92918464454789) (lf 3375485) (lf 7969849206241004863510) (lf 92918464454789)) (node (lf 15637749927) (lf 1008892085149630492) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 112156226453562) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 1130531064717836382) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187977) (lf 1008900883859898412) (lf 7453232293481722200100) (lf 1187977)) (node (lf 16174817453) (lf 8855355982071061905448) (lf 16174817453) (lf 16174817453)) (node (lf 1080987069898653840) (lf 9150548947436481200212) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056439) (lf 7010501413119470108680) (lf 2056439) (lf 2056439))) (node (node (lf 729109) (lf 918839886428602432) (lf 7969930293024530235454) (lf 729109)) (node (lf 8120606761) (lf 954857685714108460) (lf 8120606761) (lf 8120606761)) (node (lf 8120901719) (lf 1130531058946473992) (lf 8120901719) (lf 8120901719)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149))) (node (node (lf 123158188531868) (lf 7822176177757792567324) (lf 123158188531868) (lf 123158188531868)) (node (lf 5704884293) (lf 1116991671688183860) (lf 5704884293) (lf 5704884293)) (node (lf 123709890961569) (lf 1130525562998865952) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490121) (lf 7453205263087864905748) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 7969930269934786052116) (lf 1204357)) (node (lf 29140078370853) (lf 7527082315773431414812) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436399685) (lf 1116992771199549494) (lf 5436399685) (lf 5436399685)) (node (lf 107598678058756990325784612) (lf 1130531060959739942) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 42333143932933) (lf 819740903416971292) (lf 6051252716781923729434) (lf 42333143932933)) (node (lf 1053937981860438154) (lf 7527082322370501181480) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1695823) (lf 1080992560946430010) (lf 1695823) (lf 1695823)) (node (lf 1080994218401956012) (lf 6272559592575707807752) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1220629) (lf 98965375451188) (lf 7305766428382346068006) (lf 1220629)) (node (lf 12282388643) (lf 8855446054063609479208) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237781) (lf 123152013983834) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147479) (lf 7305676339897124077576) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 1117004866834595916) (lf 8560262142076933308496) (lf 18143888236557)) (node (lf 4094124061) (lf 8855256909476329340980) (lf 4094124061) (lf 4094124061)) (node (lf 136354006221012) (lf 1130493676355878932) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522845) (lf 7010456379322219577356) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 7010483406417541988374) (lf 2483101701)) (node (lf 810740302977712260) (lf 9150404801462079504412) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159889) (lf 8855355989767643299894) (lf 7047159889) (lf 7047159889)) (node (lf 16577847463) (lf 1130522266477199422) (lf 16577847463) (lf 16577847463))) (node (node (lf 7527046286980775231620) (lf 819747500218302504) (lf 7453367395972985421850) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 819747497869492264) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 9150593972437638709312) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 7231799291609604079624) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 954863185889493046) (lf 7969930279830390702118) (lf 954848892909928580)) (node (lf 3691307031) (lf 8855247897879028072492) (lf 3691307031) (lf 3691307031)) (node (lf 103367511432038939215151126) (lf 137998105485324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708437720) (lf 8560172030501967134728) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 990879889489084564) (lf 1117010364661170262) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105565935550638) (lf 8265006135112823734324) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008927826794610844) (lf 1130514567211335702) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3522861) (lf 7453250294686092181516) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73735) (lf 3506545) (lf 7453232285785140805654) (lf 73735)) (node (lf 22542605918217) (lf 8633941003393546321948) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 8855491097756464660534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098345) (lf 1130517869235929162) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187857) (lf 1080956278874701864) (lf 7969849211738563002400) (lf 1187857)) (node (lf 12819226791) (lf 7896071247040891846696) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 1008918473160212556) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974965) (lf 6051252706886319079432) (lf 974965) (lf 974965))) (node (node (lf 1543675913) (lf 116557561364538) (lf 7305793463174249873470) (lf 1543675913)) (node (lf 450613) (lf 1116987273641410604) (lf 450613) (lf 450613)) (node (lf 9076798002144061571222) (lf 1130494775062216712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640521278) (lf 8781587002582412951560) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6509830173) (lf 136348770959460) (lf 6509830173) (lf 6509830173)) (node (lf 13356277955) (lf 8634031088580233429044) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 1130522264061280282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408193) (lf 6272586620770541846548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92368171745412) (lf 3473789) (lf 7305793441184017317910) (lf 92368171745412)) (node (lf 128104447385737) (lf 1116978477548732444) (lf 128104447385737) (lf 128104447385737)) (node (lf 1495239061920055308) (lf 1117004865827602490) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407546245323) (lf 5534653800828964536328) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1712273) (lf 1116987274648551468) (lf 8781397866791225835556) (lf 1712273)) (node (lf 16174620817) (lf 8265096200508301541416) (lf 16174620817) (lf 16174620817)) (node (lf 6107619411) (lf 8634085149367948017748) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 7674584199774221926408) (lf 2056419) (lf 2056419))) (node (node (lf 729097) (lf 105562176782400) (lf 8781695118660283990078) (lf 729097)) (node (lf 991297) (lf 1116987273641672748) (lf 991297) (lf 991297)) (node (lf 66526963769429) (lf 1130485979237498892) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 8633832917002489233436) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 9150593965840568942644) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976714764448) (lf 1130507971080994852) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293515) (lf 7453223277486374420500) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204359) (lf 3162463) (lf 8781650059574266019860) (lf 1204359)) (node (lf 55528357404677) (lf 8264952078723155656732) (lf 55528357404677) (lf 55528357404677)) (node (lf 5973352519) (lf 864791190053584950) (lf 5973352519) (lf 5973352519)) (node (lf 15638225095) (lf 1130512369530224682) (lf 15638225095) (lf 15638225095))) (node (node (lf 81000834017446539126980612) (lf 954848892238331932) (lf 7231844337501482516506) (lf 81000834017446539126980612)) (node (lf 33538124898341) (lf 8264952085320225423400) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449747535) (lf 8633995066380284166208) (lf 7449747535) (lf 7449747535)) (node (lf 7584210991) (lf 7453151213295266594824) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704491029) (lf 1053941278180196404) (lf 8781505954281794551846) (lf 5704491029)) (node (lf 4094074901) (lf 9150638995239772962856) (lf 4094074901) (lf 4094074901)) (node (lf 9003002018649834406036) (lf 131948912345178) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 8191120055436793167880) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478020867438799962132) (lf 1008922873824018516) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094074925) (lf 954862082686664756) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905947) (lf 1130512368053829652) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309861) (lf 7674539165976971395084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 7674566193072293806102) (lf 2483200005)) (node (lf 10846892702916925472774) (lf 963856087936090140) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12101532535098593296452) (lf 954863183272247350) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1108016365787955366) (lf 1130512371275055172) (lf 1108016365787955366) (lf 1108016365787955366))) (node (node (lf 647199) (lf 918826692289069096) (lf 8191264180520473935898) (lf 647199)) (node (lf 4228243499) (lf 864783491727310888) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 8855491103254022799424) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713616) (lf 7969669054559328321544) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1237015) (lf 1008906381149601846) (lf 7453340383171314171946) (lf 1237015)) (node (lf 100617327796375) (lf 7822239236948668891180) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 138001997799494) (lf 122610110881991) (lf 122610110881991)) (node (lf 25502318652) (lf 7969885227341442498568) (lf 25502318652) (lf 25502318652))) (node (node (lf 2214846491) (lf 128652189450330) (lf 2214846491) (lf 2214846491)) (node (lf 12819284142) (lf 9150449850652492824628) (lf 12819284142) (lf 12819284142)) (node (lf 6510338135) (lf 1130525562327777302) (lf 6510338135) (lf 6510338135)) (node (lf 3522869) (lf 5682272796012252938260) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122439) (lf 3375481) (lf 7010528442413815775254) (lf 1122439)) (node (lf 57727112241161) (lf 8633995046589074866204) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206509461699) (lf 954868679756480570) (lf 129206509461699) (lf 129206509461699)) (node (lf 13282196226605860028456) (lf 1130534361910591562) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 2214731785) (lf 819749699241558060) (lf 8560181050895361425440) (lf 2214731785)) (node (lf 12953444525) (lf 8633941009990616088616) (lf 12953444525) (lf 12953444525)) (node (lf 123709085556881) (lf 1053954470105088076) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 7305631303900850290696) (lf 811091) (lf 811091))) (node (node (lf 270359) (lf 123154631229498) (lf 8560172060188781084734) (lf 270359)) (node (lf 8120705079) (lf 8633941012189639344172) (lf 8120705079) (lf 8120705079)) (node (lf 1777753) (lf 1130512367248523272) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 8560289124092278980616) (lf 3252619) (lf 3252619))) (node (node (lf 6510092321) (lf 1117024658043895920) (lf 6510092321) (lf 6510092321)) (node (lf 13624729795) (lf 8265105214304626065460) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315872) (lf 1130534358689366042) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211591) (lf 7453178241490100633620) (lf 3211591) (lf 3211591)))) (node (node (node (lf 221195) (lf 3383707) (lf 8560172038198548529174) (lf 221195)) (node (lf 32438747504683) (lf 6715389554328785485864) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871693) (lf 1080980466318344250) (lf 130305886871693) (lf 130305886871693)) (node (lf 129207851638955) (lf 6124949611188743929864) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3422773267) (lf 98959939239943) (lf 7674728330355460833316) (lf 3422773267)) (node (lf 1080959579624636560) (lf 9150539916047970631720) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 14430134467) (lf 9150639019429028773972) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 6272640657369000624136) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 1080969472745799744) (lf 8560181070686570725444) (lf 50031738740763)) (node (lf 34638710399003) (lf 1116987273641754668) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901717) (lf 1130494775330652172) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 8559955859918876213260) (lf 3326223) (lf 3326223))) (node (node (lf 6644129827) (lf 774704901707366428) (lf 6644129827) (lf 6644129827)) (node (lf 112163408068740) (lf 8855491096656953032756) (lf 112163408068740) (lf 112163408068740)) (node (lf 7181475939) (lf 1130525563267301412) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 7453250299084138692628) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 7674728321559367811092) (lf 548869)) (node (lf 11476983971) (lf 774704904525938716) (lf 11476983971) (lf 11476983971)) (node (lf 5839118407) (lf 954863182198292534) (lf 5839118407) (lf 5839118407)) (node (lf 1859747) (lf 1130512369261789222) (lf 1859747) (lf 1859747))) (node (node (lf 1400971) (lf 100064886702087) (lf 7674755344256643710998) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 8264916056523206393896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 128649974726714) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444022773874507946) (lf 7674476113383164837896) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14161191059) (lf 918833289358835764) (lf 8781587017975575740452) (lf 14161191059)) (node (lf 3959857203) (lf 9150548923247225389096) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 1117010363385856086) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958549) (lf 7674593206973476683784) (lf 958549) (lf 958549))) (node (node (lf 85232590957989897410068490) (lf 963882479772155980) (lf 7969930297422576746566) (lf 85232590957989897410068490)) (node (lf 11584834534455804051498) (lf 7527091336166825705524) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709622509781) (lf 1130517865075179532) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195163) (lf 7674521151578461880332) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3440993) (lf 7231817313704694988822) (lf 1597579)) (node (lf 99517413499043) (lf 819740897981153308) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047012361) (lf 9150449851752004452406) (lf 7047012361) (lf 7047012361)) (node (lf 16577798343) (lf 1130525563669954602) (lf 16577798343) (lf 16577798343))) (node (node (lf 112710479093893) (lf 1053928084040663068) (lf 7453223280784909303834) (lf 112710479093893)) (node (lf 11611234469) (lf 819747495050919976) (lf 11611234469) (lf 11611234469)) (node (lf 7449731143) (lf 8634031095177303195712) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 8781316786604770230280) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108525670547) (lf 1116991672963498036) (lf 7453376409769309945894) (lf 117108525670547)) (node (lf 134152566751380) (lf 7527082324569524437036) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232775721031) (lf 9150639026026098540640) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023607) (lf 7674701293364533772296) (lf 2023607) (lf 2023607))) (node (node (lf 88521223397517) (lf 1117009264881107028) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592315) (lf 1053941275965210676) (lf 4362592315) (lf 4362592315)) (node (lf 1558295504352788506) (lf 1130534358286712852) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 7231844329804901122060) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 6272631657866327261206) (lf 10000375941)) (node (lf 11745435815) (lf 1080949679992553500) (lf 11745435815) (lf 11745435815)) (node (lf 50032947060803) (lf 1053942375477100598) (lf 50032947060803) (lf 50032947060803)) (node (lf 1908841) (lf 1130534361507938372) (lf 1908841) (lf 1908841))) (node (node (lf 1695889) (lf 92368305602600) (lf 7453223284083444187168) (lf 1695889)) (node (lf 1433771) (lf 1008898681950650408) (lf 1433771) (lf 1433771)) (node (lf 6510223437) (lf 954875277900152908) (lf 6510223437) (lf 6510223437)) (node (lf 16175194345) (lf 6051225685288554807304) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782145171) (lf 1053942377691824182) (lf 7674728333653995716650) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 864785690750566444) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122609976631495) (lf 666607519493423112) (lf 122609976631495) (lf 122609976631495)) (node (lf 137455329968348) (lf 7969903241739952013320) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 4228112411) (lf 1053965467436007520) (lf 4228112411) (lf 4228112411)) (node (lf 12953575585) (lf 8633995059783214399540) (lf 12953575585) (lf 12953575585)) (node (lf 123710025162959) (lf 765696606900404250) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440955) (lf 7453160227091591118868) (lf 3440955) (lf 3440955)))) (node (node (node (lf 139273) (lf 3506553) (lf 7305766419586253045782) (lf 139273)) (node (lf 92919941079177) (lf 963856088204754972) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 1080969471201902650) (lf 1679437) (lf 1679437)) (node (lf 136355549880488) (lf 1103509466550960216) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1187981) (lf 954857688331354156) (lf 8560262115688654241824) (lf 1187981)) (node (lf 11611218065) (lf 8265060171711282511912) (lf 11611218065) (lf 11611218065)) (node (lf 1080978823360118928) (lf 963886874530332756) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056437) (lf 8560009900915381501960) (lf 2056437) (lf 2056437))) (node (node (lf 2214764553) (lf 128652189450298) (lf 7969903271426765963326) (lf 2214764553)) (node (lf 532533) (lf 9150503889449974857772) (lf 532533) (lf 532533)) (node (lf 6510288983) (lf 1130522262853320712) (lf 6510288983) (lf 6510288983)) (node (lf 3482023) (lf 5903624713299868942348) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454609) (lf 756690503197851676) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 98962758123572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 1130514567882424352) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408201) (lf 7010483405318030360596) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 7674737328758622568468) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 6715425576528734748700) (lf 15235113123) (lf 15235113123)) (node (lf 14430036163) (lf 100062269489206) (lf 14430036163) (lf 14430036163)) (node (lf 57731139018789) (lf 1130517866820010022) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 24740957921293) (lf 810733703893778460) (lf 8191327228716233981974) (lf 24740957921293)) (node (lf 129204227498147) (lf 6715425583125804515368) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132620) (lf 128649974808634) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177933) (lf 5682263782215928414216) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 963869285632622644) (lf 7674611237864660615206) (lf 12013756563)) (node (lf 12282405043) (lf 1116985074618417192) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 1080981565830103126) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007221) (lf 8781397851398063046664) (lf 2007221) (lf 2007221))) (node (node (lf 10403070090) (lf 112159514984524) (lf 8560262136579375169606) (lf 10403070090)) (node (lf 4362575931) (lf 8264961099116549947444) (lf 4362575931) (lf 4362575931)) (node (lf 1117015867454570708) (lf 1130485979774369812) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3375389) (lf 6051225687487578062860) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 8559982887014198624278) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 8264961085922410414108) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047159877) (lf 8265060179407863906358) (lf 7047159877) (lf 7047159877)) (node (lf 16040878247) (lf 1130512370872401982) (lf 16040878247) (lf 16040878247))) (node (node (lf 7526974222789667537028) (lf 774711504212951080) (lf 7453250302382673575962) (lf 7526974222789667537028)) (node (lf 11611185293) (lf 7896026211044618059816) (lf 11611185293) (lf 11611185293)) (node (lf 14966989007) (lf 9150548936441364922432) (lf 14966989007) (lf 14966989007)) (node (lf 16040943823) (lf 6124994647185017716744) (lf 16040943823) (lf 16040943823))) (node (node (lf 117110136348821) (lf 864791193341919286) (lf 7674755353052736733222) (lf 117110136348821)) (node (lf 3691405351) (lf 8264952087519248678956) (lf 3691405351) (lf 3691405351)) (node (lf 52232641372183) (lf 1117024657037197412) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456473) (lf 7674728314962298044424) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506840682637) (lf 1008923973604081750) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341791) (lf 7822284277342989189172) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1130496975025029142) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 7453223273088327909388) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 6272640665065582018582) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 7896071240443822080028) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99739700883462732043010058) (lf 1053942375477182518) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032805) (lf 1130525565549002822) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695879) (lf 92368305684520) (lf 7453250305681208459296) (lf 1695879)) (node (lf 11745452199) (lf 1116985074618155048) (lf 11745452199) (lf 11745452199)) (node (lf 7584096337) (lf 963882476483821644) (lf 7584096337) (lf 7584096337)) (node (lf 16175177937) (lf 7305604282303086018568) (lf 16175177937) (lf 16175177937))) (node (node (lf 117659959222406) (lf 1116992772475125814) (lf 7674755355251759988778) (lf 117659959222406)) (node (lf 9076653868811560468630) (lf 94564711350316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068439) (lf 1130488177992351752) (lf 135804653068439) (lf 135804653068439)) (node (lf 7449862207) (lf 7969930263337716285448) (lf 7449862207) (lf 7449862207))) (node (node (lf 6375858207) (lf 131950455947364) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 954862083089530932) (lf 5033746499) (lf 5033746499)) (node (lf 123160269340878) (lf 1130512368456482842) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309887) (lf 5903651739295679725588) (lf 3309887) (lf 3309887)))) (node (node (node (lf 756683911430455428) (lf 3391869) (lf 8191210135125922136086) (lf 756683911430455428)) (node (lf 128104447402121) (lf 8634085118581622439964) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 1008918473160097850) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098570) (lf 1130534363252768862) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940553) (lf 94567328940076) (lf 7674593222366639472676) (lf 14026940553)) (node (lf 16174653585) (lf 9150503887250951602216) (lf 16174653585) (lf 16174653585)) (node (lf 1728595) (lf 1008922871206723668) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7231862342004387381256) (lf 2023651) (lf 2023651))) (node (node (lf 270345) (lf 954868683447631936) (lf 8191327250706466537534) (lf 270345)) (node (lf 991285) (lf 9150539918246993887276) (lf 991285) (lf 991285)) (node (lf 729175) (lf 1130534357481406472) (lf 729175) (lf 729175)) (node (lf 3244301) (lf 7010429357724455305228) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453062800) (lf 756690505345335324) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6778626117) (lf 1008905279289163828) (lf 6778626117) (lf 6778626117)) (node (lf 123709890896033) (lf 1130531060557086752) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195211) (lf 7674566191972782178324) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 8191327227616722354196) (lf 1335429)) (node (lf 55528357437477) (lf 7822230220953321111580) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973270597) (lf 7527136373262611120182) (lf 5973270597) (lf 5973270597)) (node (lf 13134604253569890156580) (lf 1130534359494672422) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 42334217805837) (lf 85771235573788) (lf 6125039693076896153626) (lf 42334217805837)) (node (lf 1053936882281627786) (lf 7822230227550390878248) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465227) (lf 1117021358502264890) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 7010429355525432049672) (lf 1957999) (lf 1957999))) (node (node (lf 1946329107) (lf 1053941275965161479) (lf 7453340380972290916390) (lf 1946329107)) (node (lf 12282388627) (lf 9150593959243499175976) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 1053965465221333082) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 7453250292487068925960) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477275) (lf 1117004867103031372) (lf 8560289168072744091736) (lf 33537319477275)) (node (lf 4362575925) (lf 9150404814656219037748) (lf 4362575925) (lf 4362575925)) (node (lf 136354476007638) (lf 1130496974890811412) (lf 136354476007638) (lf 136354476007638)) (node (lf 3178785) (lf 7231817308207136849932) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 7231844335302459260950) (lf 1409392645)) (node (lf 810742502000967812) (lf 864776894657544220) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973352457) (lf 9150503894947532996662) (lf 5973352457) (lf 5973352457)) (node (lf 16040648871) (lf 1130525565012131902) (lf 16040648871) (lf 16040648871))) (node (node (lf 253969) (lf 92368305340456) (lf 7453376403172240179226) (lf 253969)) (node (lf 1062944631225090188) (lf 8633895973994342301736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 1053947873035321408) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913489) (lf 7305586267904576503816) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087519248530) (lf 963870384875814966) (lf 8560262118987189125158) (lf 954862087519248530)) (node (lf 34638307581975) (lf 9150395803058917769260) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038389123694614) (lf 137999045009434) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121531563521933528) (lf 8781532959386884407304) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 990879889489084556) (lf 123154631229530) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12886466742) (lf 864790091213045812) (lf 12886466742) (lf 12886466742)) (node (lf 1826911) (lf 936831193717538838) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 7453340366678639755276) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3359091) (lf 7969741119849947774998) (lf 188423)) (node (lf 57727112241189) (lf 8855301932278463594524) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813212455107) (lf 9150639002936354357302) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642281) (lf 1130522267282505802) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140957193) (lf 1116985075625295912) (lf 8560145022098342395936) (lf 1140957193)) (node (lf 16040452263) (lf 864783493472190504) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 1117004865827717196) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 6125039683181291503624) (lf 974947) (lf 974947))) (node (node (lf 188437) (lf 117657073008698) (lf 7453367415764194721854) (lf 188437)) (node (lf 8120623157) (lf 7822284272944942678060) (lf 8120623157) (lf 8120623157)) (node (lf 9076770979996205891734) (lf 1130496974085505032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014103650366) (lf 8191327221019652587528) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 53330676293661) (lf 1080992562758418538) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 8855392017465150701620) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 999883787524096026) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473729) (lf 7010456383720266088468) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92368641532038) (lf 3506557) (lf 7453367393773962166294) (lf 92368641532038)) (node (lf 15637749897) (lf 9150638988642703196188) (lf 15637749897) (lf 15637749897)) (node (lf 114912724082885) (lf 1008922871206674490) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962059) (lf 5682227753418909384712) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 7453250307880231714852) (lf 1204243)) (node (lf 16174817425) (lf 954855486690852904) (lf 16174817425) (lf 16174817425)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 8191093033839028895752) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 105562445217856) (lf 7674737355146901635140) (lf 1269787)) (node (lf 991273) (lf 1008900881242652716) (lf 991273) (lf 991273)) (node (lf 6510288981) (lf 1130488178260787212) (lf 6510288981) (lf 6510288981)) (node (lf 3244303) (lf 7674512144379207122956) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 8855193845887406506012) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1053941275965554740) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714698912) (lf 1130512369127571492) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342667) (lf 7969732111551181389844) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335431) (lf 3211615) (lf 5903651740395191353366) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 810733701544968220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047094343) (lf 8265006136212335362102) (lf 7047094343) (lf 7047094343)) (node (lf 15638225063) (lf 1103492970789290026) (lf 15638225063) (lf 15638225063))) (node (node (lf 81000834017453136398098442) (lf 963856091493089308) (lf 7305631313796454940698) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 810740298614734888) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 8855355995265201438784) (lf 5302214727) (lf 5302214727)) (node (lf 7449960527) (lf 7674512142180183867400) (lf 7449960527) (lf 7449960527))) (node (node (lf 5704687637) (lf 1080962875944468532) (lf 7305793449980110340134) (lf 5704687637)) (node (lf 3557072917) (lf 9150666016837537234984) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 136347495727194) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040055) (lf 8560054936911655288840) (lf 2040055) (lf 2040055))) (node (node (lf 10478020867438799962124) (lf 1008922874092453972) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094074909) (lf 963869282075623476) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 1130514567077117972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 6051252709085342334988) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3441003) (lf 7969714098252183502870) (lf 9463472261)) (node (lf 10846928735012546469894) (lf 85767947239452) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12101532535097922191368) (lf 8634031089679745056822) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1071984269831225510) (lf 1130522266879852612) (lf 1071984269831225510) (lf 1071984269831225510))) (node (node (lf 81605370723245044590002182) (lf 954855489039663144) (lf 8560199061995336056858) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 918826688061063208) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 9150639008433912496192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317723664464) (lf 8191029983444245594120) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 3691175955) (lf 1008906381418037302) (lf 7969849217236121141290) (lf 3691175955)) (node (lf 105015642742935) (lf 819749696892747820) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 138002668888144) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056429) (lf 8191246156226359771144) (lf 2056429) (lf 2056429))) (node (node (lf 2214846487) (lf 131950724382810) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 7822338320538517733428) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 1130534358420930582) (lf 6510338127) (lf 6510338127)) (node (lf 3211577) (lf 5903633724897170210836) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1237127) (lf 3408249) (lf 7453250300183650320406) (lf 1237127)) (node (lf 2751766537) (lf 9150503880653881835548) (lf 2751766537) (lf 2751766537)) (node (lf 927853687049044106) (lf 963875879145439290) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712081641) (lf 1130525566220091472) (lf 16712081641) (lf 16712081641))) (node (node (lf 5435957257) (lf 819749699509993516) (lf 7674755349754201849888) (lf 5435957257)) (node (lf 12953444521) (lf 8855301938875533361192) (lf 12953444521) (lf 12953444521)) (node (lf 132505178579089) (lf 1080976068271964236) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 7453205256490795139080) (lf 811059) (lf 811059))) (node (node (lf 5972959255) (lf 9328951354) (lf 7453376422963449479230) (lf 5972959255)) (node (lf 450601) (lf 9150449846254446313516) (lf 450601) (lf 450601)) (node (lf 53332287348821) (lf 909801899371872264) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 8781650052977196253192) (lf 3260675) (lf 3260675))) (node (node (lf 87046201075363972919820304) (lf 1117024658312331376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 963869283015376948) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401054597152) (lf 1130494776672829472) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227975) (lf 7674539170375017906196) (lf 3227975) (lf 3227975)))) (node (node (node (lf 352267) (lf 3408255) (lf 8781532967083465801750) (lf 352267)) (node (lf 58827831877675) (lf 774711498777133096) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 1117009263874179130) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234498250) (lf 7010393326728413020168) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5570256915) (lf 98959939239947) (lf 7674737337554715590692) (lf 5570256915)) (node (lf 1080969475363537040) (lf 963862685274521640) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 14430134419) (lf 9150666041026793046100) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 7010510420318724866056) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 1116998269764829248) (lf 7969930296323065118788) (lf 50031738707987)) (node (lf 33539064422427) (lf 9150638997438796218412) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120967257) (lf 1130496974353940492) (lf 8120967257) (lf 8120967257)) (node (lf 3227925) (lf 8781316788803793485836) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 7084324429206577840156) (lf 11208532131) (lf 11208532131)) (node (lf 116561454579844) (lf 9150639001836842729524) (lf 116561454579844) (lf 116561454579844)) (node (lf 6778806339) (lf 1130531060825522212) (lf 6778806339) (lf 6778806339)) (node (lf 3178833) (lf 7305766418486741418004) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286739) (lf 3490133) (lf 7969876226739257507860) (lf 286739)) (node (lf 12013854883) (lf 8633850931400998748188) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512300269574) (lf 963870381587251254) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772442819) (lf 1103492970520854566) (lf 15772442819) (lf 15772442819))) (node (node (lf 1663115) (lf 9328607239) (lf 7969930271034297679894) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 774711501595705384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 131948912263226) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177963) (lf 7969624018563054534664) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403111059) (lf 954862086109429812) (lf 8560262117887677497380) (lf 10403111059)) (node (lf 3959873587) (lf 1008898681950912552) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 1008923970986836054) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958517) (lf 7969741112153366380552) (lf 958517) (lf 958517))) (node (node (lf 85772310036618) (lf 112159514902604) (lf 8191291226307494019142) (lf 85772310036618)) (node (lf 11584834534455804051482) (lf 7822239241346715402292) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762043093) (lf 1130525561656688652) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244315) (lf 7969669056758351577100) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3473761) (lf 7453178242589612261398) (lf 1335443)) (node (lf 99517413531813) (lf 7084369465202851627036) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352517) (lf 7822338321638029361206) (lf 5973352517) (lf 5973352517)) (node (lf 16577798311) (lf 1130531061228175402) (lf 16577798311) (lf 16577798311))) (node (node (lf 112711552835717) (lf 1080949681804935196) (lf 7453232287984164061210) (lf 112711552835717)) (node (lf 11611234445) (lf 7084369471799921393704) (lf 11611234445) (lf 11611234445)) (node (lf 7449862223) (lf 8855392024062220468288) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 5682272789415183171592) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 100059450884103) (lf 7674737338654227218470) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 7822230229749414133804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 9150666047623862812768) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 7969849198544423469064) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 1117009265149542484) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592311) (lf 1080962874132086836) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1130488178931875862) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 7305631306099873546252) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 7231862349700968775702) (lf 11074117765)) (node (lf 12282306727) (lf 1116978477548388380) (lf 12282306727) (lf 12282306727)) (node (lf 58829979623499) (lf 1116992771199811638) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 1130514570432561222) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433739) (lf 1008898684568207400) (lf 7674584212968361459744) (lf 1433739)) (node (lf 1433767) (lf 92365688094760) (lf 1433767) (lf 1433767)) (node (lf 7583965261) (lf 8634031101774372962380) (lf 7583965261) (lf 7583965261)) (node (lf 16175194321) (lf 6125012661583527231496) (lf 16175194321) (lf 16175194321))) (node (node (lf 100065692762246) (lf 1080963975187660854) (lf 7453376411968333201450) (lf 100065692762246)) (node (lf 1107989974220161174) (lf 954857684640153644) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122609976631447) (lf 1130484879457419272) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986864223) (lf 8191264170624869285896) (lf 7986864223) (lf 7986864223))) (node (node (lf 6375596059) (lf 1117015861950873696) (lf 6375596059) (lf 6375596059)) (node (lf 12953567392) (lf 8855355988668131672116) (lf 12953567392) (lf 12953567392)) (node (lf 123160269340878) (lf 1130496975293464602) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211583) (lf 7674521155976508391444) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2751602697) (lf 3187075) (lf 7453340372176197894166) (lf 2751602697)) (node (lf 128104447402149) (lf 9150548916650155622428) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921925) (lf 1116998268757737530) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 1130531064315183192) (lf 1925227) (lf 1925227))) (node (node (lf 14026940557) (lf 963864887586111532) (lf 6272640672762163413028) (lf 14026940557)) (node (lf 16174653609) (lf 918826689671823400) (lf 16174653609) (lf 16174653609)) (node (lf 8855446076609906966672) (lf 8265105231896812109908) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007267) (lf 6125057697579801018376) (lf 2007267) (lf 2007267))) (node (node (lf 270357) (lf 136348770959418) (lf 8191264200311683235902) (lf 270357)) (node (lf 8120705077) (lf 7896161321232462676012) (lf 8120705077) (lf 8120705077)) (node (lf 66526963769431) (lf 1130525561388253192) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 6051198665889813790732) (lf 3383707) (lf 3383707))) (node (node (lf 105563922071696) (lf 7084306414808068325404) (lf 105563922071696) (lf 105563922071696)) (node (lf 1613893) (lf 1053941275965472820) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 1130517866417356832) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424585) (lf 7231844334202947633172) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 7674755343157132083220) (lf 1106053)) (node (lf 1351717) (lf 810733698726395932) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 1053942375476838454) (lf 14430101703) (lf 14430101703)) (node (lf 13134604255219359170628) (lf 1130522264866586662) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 42333143965709) (lf 810733704162213916) (lf 8560262110191096102934) (lf 42333143965709)) (node (lf 783720904639398026) (lf 810740295796162600) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854107422429315212) (lf 131948912345146) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 5903624711100845686792) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 98965375369268) (lf 8560054953404329705510) (lf 14161240211)) (node (lf 12148170915) (lf 1008898682219397160) (lf 12148170915) (lf 12148170915)) (node (lf 121510330785941) (lf 1117010363385938006) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 7010528434717234380808) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1053954472319729740) (lf 8191327257303536304202) (lf 1286173)) (node (lf 4094124085) (lf 819754094939258932) (lf 4094124085) (lf 4094124085)) (node (lf 123159866687700) (lf 1130488178797658132) (lf 123159866687700) (lf 123159866687700)) (node (lf 3440925) (lf 6125012663782550487052) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3424613) (lf 6051252714582900473878) (lf 1089541)) (node (lf 810742502202319010) (lf 819740900799725596) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973254153) (lf 918834386253217846) (lf 5973254153) (lf 5973254153)) (node (lf 15235342503) (lf 1130514569895690302) (lf 15235342503) (lf 15235342503))) (node (node (lf 7527046280383705464964) (lf 810740300963545128) (lf 7453340374375221149722) (lf 7527046280383705464964)) (node (lf 15906218149) (lf 819747497198403624) (lf 15906218149) (lf 15906218149)) (node (lf 16040730831) (lf 1116998268757950528) (lf 16040730831) (lf 16040730831)) (node (lf 16040943791) (lf 6272568599774962565128) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283269) (lf 918834388870463542) (lf 7969903258232626429990) (lf 117110136283269)) (node (lf 4228309031) (lf 810742497637990444) (lf 4228309031) (lf 4228309031)) (node (lf 65426780905495) (lf 9150666053121420951658) (lf 65426780905495) (lf 65426780905495)) (node (lf 1121531563521933528) (lf 7969876220142187741192) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 121506572181645) (lf 1080981567373705302) (lf 121506572181645) (lf 121506572181645)) (node (lf 96111964126363120197550110) (lf 7896071253637961613364) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832803997) (lf 1130507970141470742) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 7231871351402665394188) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 7231871356900223533078) (lf 13221798021)) (node (lf 1384489) (lf 8265006121918684200988) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 1080963973644058678) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738601) (lf 1130531063107223622) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695919) (lf 1053934680841994280) (lf 7231979448788838760480) (lf 1695919)) (node (lf 12819226795) (lf 7527136365566029725736) (lf 12819226795) (lf 12819226795)) (node (lf 6510223377) (lf 8265105227498765598796) (lf 6510223377) (lf 6510223377)) (node (lf 16175145169) (lf 7453178234893030866952) (lf 16175145169) (lf 16175145169))) (node (node (lf 963870385950048390) (lf 105562444922938) (lf 7969903260431649685546) (lf 963870385950048390)) (node (lf 4362526773) (lf 1053936877918699564) (lf 4362526773) (lf 4362526773)) (node (lf 9076798002144061571270) (lf 1130491476527284232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652382) (lf 8191291192222633558024) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1318945) (lf 131950724382820) (lf 1318945) (lf 1318945)) (node (lf 5570650179) (lf 8265096207105371308084) (lf 5570650179) (lf 5570650179)) (node (lf 14967029966) (lf 1130514567479771162) (lf 14967029966) (lf 14967029966)) (node (lf 3350935) (lf 6051225691885624573972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 8560145016600784257046) (lf 79174032212100)) (node (lf 11342749833) (lf 8855446047466539712540) (lf 11342749833) (lf 11342749833)) (node (lf 1495239061920104516) (lf 112156897542202) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630363545429098538) (lf 1130534363923857512) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1319057) (lf 1053936880133685292) (lf 8191102056431446442020) (lf 1319057)) (node (lf 12953395345) (lf 7896161319033439420456) (lf 12953395345) (lf 12953395345)) (node (lf 5839167571) (lf 1117009263874228308) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 7305649318299359805448) (lf 2023635) (lf 2023635))) (node (node (lf 5972959241) (lf 963875882433953856) (lf 8560262132181328658494) (lf 5972959241)) (node (lf 532521) (lf 9150548925446248644652) (lf 532521) (lf 532521)) (node (lf 8120901719) (lf 1103463281961631756) (lf 8120901719) (lf 8120901719)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 123158188531856) (lf 8264898035527627112476) (lf 123158188531856) (lf 123158188531856)) (node (lf 6778691653) (lf 8634085131775761973300) (lf 6778691653) (lf 6778691653)) (node (lf 123709622460577) (lf 1130534359092019232) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244363) (lf 6272631656766815633428) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 8560262109091584475156) (lf 1597573)) (node (lf 55528894308389) (lf 7896017197248293535772) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047012421) (lf 7822284278442500816950) (lf 7047012421) (lf 7047012421)) (node (lf 13134604255219358924836) (lf 1130507971483648042) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 80999653353768227677749252) (lf 918820095219302428) (lf 6272613645666841002010) (lf 80999653353768227677749252)) (node (lf 1053937981793255562) (lf 7896017203845363302440) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465223) (lf 1117024657037197370) (lf 5436465223) (lf 5436465223)) (node (lf 7584211051) (lf 7231790284410349322248) (lf 7584211051) (lf 7584211051))) (node (node (lf 5704425491) (lf 1053941277911760948) (lf 7969849215037097885734) (lf 5704425491)) (node (lf 1482805) (lf 1080956277062664232) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 1080987063388209242) (lf 121510330671253) (lf 121510330671253)) (node (lf 974935) (lf 7674611221371986198536) (lf 974935) (lf 974935))) (node (node (lf 15944730714125) (lf 963886877818667092) (lf 8781650096957661364312) (lf 15944730714125)) (node (lf 4362575917) (lf 864790088797077556) (lf 4362575917) (lf 4362575917)) (node (lf 136354476007636) (lf 1130507970007253012) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211553) (lf 7305604284502109274124) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 7305631311597431685142) (lf 2483134469)) (node (lf 810742502202318980) (lf 918820090991296540) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047094281) (lf 7896161326730020814902) (lf 7047094281) (lf 7047094281)) (node (lf 16577519783) (lf 1130531062570352702) (lf 16577519783) (lf 16577519783))) (node (node (lf 385041) (lf 864783496492089384) (lf 7674755346455666966554) (lf 385041)) (node (lf 1433647) (lf 8855256902879259574312) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 1080969471202197568) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662138960) (lf 7453160220494521352200) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 954862087049461892) (lf 963870385144250422) (lf 8781695105466144456742) (lf 954862087049461892)) (node (lf 105015642841255) (lf 819749694074175532) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 137999716098084) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905574121688) (lf 7453376393276635529224) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 990878240020267148) (lf 9328951386) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12886466734) (lf 8633941016587685855284) (lf 12886466734) (lf 12886466734)) (node (lf 53332690034775) (lf 1130517865746268182) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 7674728317161321299980) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3391859) (lf 8191102048734865047574) (lf 319495)) (node (lf 2751782921) (lf 9150449837458353291292) (lf 2751782921) (lf 2751782921)) (node (lf 129206509478091) (lf 9150666024534118629430) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584161833) (lf 1130525565817438282) (lf 7584161833) (lf 7584161833))) (node (node (lf 2214731789) (lf 1116985075893731368) (lf 8560172043696106668064) (lf 2214731789)) (node (lf 16040583343) (lf 8265006128515753967656) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353743) (lf 1008918473428697164) (lf 132506252353743) (lf 132506252353743)) (node (lf 974931) (lf 7010483398720960593928) (lf 974931) (lf 974931))) (node (node (lf 5972877333) (lf 9328869434) (lf 7674728344649111994430) (lf 5972877333)) (node (lf 4362526761) (lf 7896071249239915102252) (lf 4362526761) (lf 4362526761)) (node (lf 9076798002144061472918) (lf 1130507969201946632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 8560262102494514708488) (lf 3195139) (lf 3195139))) (node (node (lf 4362346513) (lf 1117021359509012586) (lf 4362346513) (lf 4362346513)) (node (lf 14161584323) (lf 9150539922645040398388) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 1130525562596212762) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 7231817312605183361044) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 3539325) (lf 7674728322658879438870) (lf 1138699)) (node (lf 1044928033423917192) (lf 9150666010240467468316) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323595) (lf 116554944118842) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411962027) (lf 5903588682303826657288) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812111379) (lf 819754097288069172) (lf 7453340379872779288612) (lf 1812111379)) (node (lf 864786797510852752) (lf 8634031081983163662376) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 14295916739) (lf 1080980466318475348) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 8560027915313891016712) (lf 2056371) (lf 2056371))) (node (node (lf 50029725442067) (lf 1053947874981527616) (lf 7969885260326791331908) (lf 50029725442067)) (node (lf 11511308769138041061416) (lf 9150593961442522431532) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 8120901717) (lf 1130491476795719692) (lf 8120901717) (lf 8120901717)) (node (lf 3260687) (lf 7969660049559096819724) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 9150341751067296202780) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366530) (lf 1080962874132430900) (lf 116561924366530) (lf 116561924366530)) (node (lf 1013430876934635680) (lf 1130514568150859812) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391821) (lf 8191093040436098662420) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597575) (lf 3277151) (lf 6051225692985136201750) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 8633886960198017777692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436399625) (lf 864791190724673590) (lf 5436399625) (lf 5436399625)) (node (lf 16577847529) (lf 1130514568553513002) (lf 16577847529) (lf 16577847529))) (node (node (lf 95118293082253) (lf 85771235835932) (lf 7453205266386399789082) (lf 95118293082253)) (node (lf 1351112876580225060) (lf 8633886966795087544360) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 6375989323) (lf 9150503900445091135552) (lf 6375989323) (lf 6375989323)) (node (lf 7449960495) (lf 7969660047360073564168) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801187861) (lf 1116991671687872519) (lf 7453367402570055188518) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 6715425585324827770924) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 1117021358502264922) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 7231979435594699227144) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478020865789331144716) (lf 116557293060180) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 98962086772788) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 1130517865612050452) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 6125039685380314759180) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3457387) (lf 8191075027137100775446) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 1008892084880883740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532535098593296392) (lf 9150539923744552026166) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1108013066850189478) (lf 1130525565414785092) (lf 1108013066850189478) (lf 1108013066850189478))) (node (node (lf 1187979) (lf 954855489308098600) (lf 6125057710773940551712) (lf 1187979)) (node (lf 4228243495) (lf 954855485616898088) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 9150666030031676768320) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 8559964864919107715080) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691241495) (lf 100064618643510) (lf 8560145027595900534826) (lf 3691241495)) (node (lf 135802505322647) (lf 8633895976193365557292) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 138003608412254) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056413) (lf 8560181037701221892104) (lf 2056413) (lf 2056413))) (node (node (lf 4228128799) (lf 136348770959450) (lf 4228128799) (lf 4228128799)) (node (lf 4362592289) (lf 7896125296833490157620) (lf 4362592289) (lf 4362592289)) (node (lf 6376087639) (lf 1130491477735243802) (lf 6376087639) (lf 6376087639)) (node (lf 3277113) (lf 7010438369321756573716) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3424633) (lf 7674611229068567592982) (lf 1368199)) (node (lf 7046766629) (lf 954848889621086236) (lf 7046766629) (lf 7046766629)) (node (lf 1053955576194228362) (lf 105559156588602) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16175145129) (lf 1130531063778312272) (lf 16175145129) (lf 16175145129))) (node (node (lf 5436088337) (lf 94567328596012) (lf 7969903254934091546656) (lf 5436088337)) (node (lf 16174669993) (lf 9150449844055423057960) (lf 16174669993) (lf 16174669993)) (node (lf 132506252353681) (lf 1117004865827799116) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 7674566185375712411656) (lf 679987) (lf 679987))) (node (node (lf 188425) (lf 128649974464519) (lf 7674737351848366751806) (lf 188425)) (node (lf 8120623145) (lf 7822338316140471222316) (lf 8120623145) (lf 8120623145)) (node (lf 5973401685) (lf 1103492968507588616) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 8781695088973470040072) (lf 3293443) (lf 3293443))) (node (node (lf 106113677893777) (lf 6346436651858344083484) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 8634040095779488186420) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212121) (lf 1130496975696117792) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260743) (lf 6051252713483388846100) (lf 3260743) (lf 3260743)))) (node (node (node (lf 614411) (lf 3441023) (lf 7674737329858134196246) (lf 614411)) (node (lf 32438747488291) (lf 7084324435803647606824) (lf 32438747488291) (lf 32438747488291)) (node (lf 130306155323589) (lf 117653784674362) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234498218) (lf 7231754255613330292744) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10134659219) (lf 98965375107124) (lf 8781541981979301953572) (lf 10134659219)) (node (lf 1080969475363504272) (lf 8265105207707556298792) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 963886882651390098) (lf 117654455795798) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 9224480056518695862450) (lf 7231871349203642138632) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85231410240267290920763402) (lf 1116998270033264704) (lf 8191291225207982391364) (lf 85231410240267290920763402)) (node (lf 34638576115755) (lf 9150666019036560490540) (lf 34638576115755) (lf 34638576115755)) (node (lf 794713) (lf 1130507969470382092) (lf 794713) (lf 794713)) (node (lf 3227927) (lf 5682272791614206427148) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 7822194192156302082076) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 9150666023434607001652) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778806307) (lf 1130534359360454692) (lf 6778806307) (lf 6778806307)) (node (lf 3375445) (lf 7453340371076686266388) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p41543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c1602b823ca60702f494e9270a60321643cf52ff8e7235848fe8d5aa5fb1ce425084a51c1247f470252a180aa02f49508142a5f721ec3e052f981e217bc0f752f78dd61ce437991fd0c854bd639c808723fa117c6c084791c914bce0de81c31b7d4bc637b86eb06920eea977c8690ed54bb696691d2a3571b8439d91ab10a94bae9738752a5d31c0492192e78e7646ac43c52e59c924ad472e52e3a3d21842438c8710e754b8602380aaa5bf4b3496752dd80fa015c0fb92bd050e1e7496dc8690f4d4a7694e879ea5b3015c95e52b5896e4ad296bc6f30dd6190a96ac3ed23d54b4e0dd8193017a0264968c77110ce1da2967c081007a02aa966c05d00de4b2e39f803d007e06da944c4a925114b2625084a51c8d4b1e3ba80bca58b21643ee52c38f4620843f052c180ae016470252bf8966173a95ec1f704754aee02e806ea513020439c9288a517016c94552b9879a14b420352b7804e0a5a95ac54b0b9d4ace3ba875b0f3e08ea958c03f23a14abe8fe8e4ca55b03a495651c38082470a956c04100e14aae01f806c9823021c25480d096831ce46088b4104fa314a954c05f00e14a863bf929d90b21dd2949c07b00fa371a93cd2791b5949b604081a924d94a464218788a4f305546ca5273a36e0b4c1dd91b724ee4a4a8dbd2a11bfe38541289279254237fc70a81f300ae4a74040929124e60b241538e2900fa0ae48db83bb065608e43cf885924ce1dd40688493017946de939929d24ee37bc06d80df1ada398401e91b6a54f0b8c03851b785920edc17191b6a54b069494b52a380b601b294ed2730e7a4a7404292a2a53b49cc39e929d25470ad4950d2771bde059c0b68da51ada012c8e2529f90d21e1294ed27305921ce41528297002a009c1028e15076e493c6ff927324ee1bdc37282e3064609446c58def0e7e376c0da819313c20c740988da4a52349cc06182e9076d49ce93b9272a51b21a43b95273a4f638a49259291067a385415c81f700ae0cac6f7927324ce01f40b3817102da36947348d6d007e03fc0a4853d1cda49ac075928d00da02f41279281a5021de294dc73f0e72020404181b5114a09f444a528d9bde499c06b80db25194a469488deea53300f4038529781060622933c6f70dd6017402f834924cd4a5607f8146a52737bc19e929182b636f293dc739010a49ea947c0df1cc14a366c58d6d251700f4037528988f2117a943c5cf0a96190a942c3bb2507091c1a451e3810e478a940c2390ec31d843d1527f876e49f61698348907721bc41d527b859e0a4a11bc2c9076d08be1178015046d49e69398def24ef0b2493ac3c5076d49ce0dd81bd1bb636f4937c08324dd49c60fb8238a4df041c0c6526d808a02aa935c7390946127c934ce5123fa396a933c0cb0775499606183baa4c7017c930c2d324bf07f4126407380b601ca92ec6eb0dca1cc292dc881109f1ae43b2c765109d4966021807098cb319439552578de61bac123863aa4ab010c8db525381c201c2928c0e900d9493e041818ca49b12dc2f8524b85920eea902c57d099a194c90242098e16161c3994207840e082437f52498e161d12923c1d30bb549160bc819aa4871c443a952418e561c043b1885ca4731c3491c47678ece48fe435873aa47b133491dd2330bad48e61868324a46f1c8491252358bb648ce41187638ec621b439d5231a452176a397c7090e5d48be100802ca45b1c2427a8587025a146a915c5d7245320044378822a44f13c428252258e121cca3c7c78f100721844015223902621ec3c6522180d215b475d521f809608c290ec7090cba1c74398521b8ffe486643d88128e5f1974397521781de0bda90ac1e30bed484e3ff880b90f6202a3dbc8610f6d484617a82e101a1483e2d880a103c206d2906c71b0ad2482e0a085328dcf1bcc37391aea4130b3c147520790f221ec42452058e5613ae2eb885f10c22092270c4e1018a13aa901c7050abe13bc2814545802600a41fc41118a961514088520180b609cc03951ff8b5207a22abc3db0aad47f604384b107b6118a8fdc70d064547e607f8130a3ef47dc7a6841d1e7547de8f88f5108423ce28fac131004e08ca8f9c0c503d147c6219841b1e7d1f7e3ef88430f0147be30d86250dfd47b606480cd005947ae381861723d31cec417886110e1080610082030dfd479e03084b10821479604387391ace478e2598462a3c31c7c2e451df80b603c403751dd81d2079a8edc6d10596476625d80d0a3af16a424651d58dda1be42a944d3892a134a8e9c0e903d1474607491cf80b601ba40dc8671035473607f8132a39716a424851c98d221d1239bc7090e6d471e332871d0e65471602d80eb04de01c28e1c05b04e601c28e0c0ef05f9155e04384b108b915462ab86ef0aa146fe2f68744a37b35842ce8d668bc307a42f08744a3771c8c2a94475810e0f5423a51b9895613a28dbc05b01da01c28dac5e7095a172a8d9c05b01da01ba23ac475095211728d8c4ab082146be2d88744a35b111c2d0873b102646ae43d886aa353081414751a790ba20b6437882ca34b0a7c8d1c73b0f62214443951a18b521d128cfc4470b49319642d818790f621e2087c10f030d295652a838d0732291252aca55072631928cec4f709f200b28cdc5b709e616828ccc56b0afa32aa395c7010e55336626384cd19b1) (q (ReplayFast.packedGroup 6 0x1f046e9c3a1078d250e39c83a912852c2e0ab824f12c6369c0af93151a99258e02e9294919f1ce44b088cf1616369c94a89629b231b1c3584b0ba622258a55ac6950c85258e39c86e50dee258c1928ba492c71ce4607835102ad233e39c8c0f0662205242fc2c724bd205642f8739102a250c0ab824f0dca1bdc4678b9106460c94025931124c2370c12b91c51a99233e1b4815690bf20540ab8dc906d24cea40ac35d02ad069e437881482af1b9437b8739034a23440ab8adb10be063408081a7156a0d3c1928a9e834f069c09d86f70dd60d1c0ab81a702761bdc375927e82af055c42fc1a70e720694467815f02aa4a120abc85f034e36440e78739034a2c2c46788d1031a0624009810103c6077c588806d0b72258c2ed816102ae351a4b1c5b9104620a4437882b102a220c2d186d70ea5217e0d3813b0e72069456486f70dd60e841d489629027218442f41a79b221ce40d28ac91616233c37286f70dd6069c54f83250646012c40992dd0e660ea455a933b068e03fc92881491a9a05cc6e9853d1bae16e458881e30b0a473296ed2771b21489e3bc80bc90271ce40d28d9115922b6c1d292770e6737249378dae834f364439c81a511a2069c6d3818d002604046c6816923a2352a0d3c3171b221ce40d28b0b0dca1bac937836506da489c56d8b1b0ffe1ccc43d81a710262bdc08e84f11b1e168c07f81350b72078c58852278e0e1ce40d28b0b0dca1bac1b68b1b0e66156c0d38af7023a489a0d3c739034a2c2c2c58587162217240d34d918e720694468873f25ba36fc9379311249e06246d48d91002606e439c88cf24a6054c6a752dd82b61ce40d288cf02ce05b46cb926f250b363c6a6803f2645365e6d393111b19314e408882b11052006437880092c70d1c55a486b877a1ce4629932e8f831ce46298c62834b069437b86eb10d61f040d2886b05920eec0d2886b12c60b8c93d8dc7048e370c646c2b925b9258e0d2823710d721ac4b18dc9191a0b8c62986f70dd64cda646c9631b9221ac37b86eb0e720ea499b8b3e98a70ea439c83a51841258e937808310d61bdc3758739068e258c1718b3f0752365c0c649638dee1bac1a3886b0e72314c1738b3f16b60e944b18dae98a71bdc375834710d61b9439c8c53184232ec1d48daf0666380c13587311c6e32f43238cb498a721ac1d286f70dd60d1c37287391b5e258c64682710e6238dc6268c550c8e314a646c7390dca1bdc19183651721258e37286f70dd61ce4199834f06b6380c131826b06464ce2435c6e50dee1bac39c8b4f05c60b6463183b710d649bc1a38c0f074e36bc199834f1c062e94131832290db18ec31f84b90d6121ae6468dc8834b1bdc375886d0f8221b4164829924f61ce40d2896312be371c4358dc3057207dc14583bb0f520cac42c879f24e121ae37286f70e72098c6e0832310d62e92436c1a510da4a12997c3a7181d4a166e4873912ca0a6437286f7191a318c16e82931b8e4cbc9428dc106460a745d293351ae94cbe39c829912ca37246468c6305ba0a4c6e386f70dd6303c99782630689323637286f70dd61ce41d38c0f068a098c13583230e622e941b38c9490db1ce437b86eb24de0d1c60789650dca0634080832506a62e92435c2191919069637b86eb10da06943e0d26f2506492a0d2c1a50f8221ec4358391267d4d0638b85bb0ea54cfe69a873a90db21b46e4924f10da37249378d979b5e04040aa8d96a67b38bc2508e38a4f3020c39c9278a6731cc45fe486d875221b293cc295004e493a436c86d07420a6437b86eb0e720e9499c808324de0d1c61082dd031a0a4c0809278834b0e440d283a110da0e2c183830526724cee93780830dca1bdc3758739068e2e44192810103194ce614c87391b8e2d0604282c5052521b61d0886d07520e9499782990dca1bdc375873904c609c41a287311bb2308462a82f11682191c626532f85321b9437b86eb1b820a746ba8323265e4cde1238344a66b0a6439c8219063a32d46c7926d078d4cbe39c8c2117220f1c18e926d1b1d4a161318c49865e370a436c3a907420e441d2886d24de020c37286f70dd61ce41a382710e62063462a8101064a0db45c8486da4de020c39f86e50dee1bac39c86f5068e0c8c5c88c4518421c1c1e381cf031a062408081e3189216e439d886b10da21ec43788131046168c2ed84f10ab6146c61e41a587220e2499781a5250a35346f98d75053a09bc6e04df3807a03848e741a78b72375a0d2c2991b92355c9378daf1be635fc07092cf034e06946cb81511bc137ce14e826f1be54cbe99793339b92020c9378daf031a04040a98d96a66305646d741a7810604040d3818aa65f0b2494283b7078a4cb60b68dbea50b0b241db926f0dee1bac16e9284a6570c1c1d48386a4db038c936532982b2054c6c892a51ae11d9e3b387c0a64f1ce416b84af0d861ac243cc87b10f2490a992cdc70cd2373a991c0eb00e14c860208072a37b46f46a6531f81f24a8298ec4af01a14c6e960824f047a380298cc41f1c414c5e25d85caa62b00fc039531381c24b3a988c101249d4c3e98793111ae206446ba53118332064c6c7530f9b2236fc0cb8d76a5e74bcc6d381bb1b514c3605e928d0f4d48060209200a61705646d853098e72387c8fe8e1a8eb702f43ba875b0f3e4af2983c1f7047d) (ReplayFast.packedGroup 6 0x5e40bd873900ba05f413f8e3505ae0eec19e8e11264e095c16b83bb06560edc02987391cba037498192811cad4c0e72e807b092a4e8471282b926054e8672e844302ea1cfc39e8739010a0a4c153927705c6361c24681b508d227a213fc07b0e720e04712808516160b449e782971c22395c0f881ff057e37ec129827f264e397213fc05301ba1254959417d80ba1ce4944817d27460b5c13f9327895e364213fc05d251205f49d182d7076e16740bd807b0e7209fc3b59281810e12d406882f50d611dae7298499250109fe02e92890b3a05e49d0417d80ba4a242ce817d02f205ec03d80530e72100c25193d527ae12fc257932726f238bc06a8031010e117c2318465079202643b6876b10b221a43ac8773001a09fc05e53278de61bac16b932707760cf431f53d782f605e42ce805d2512100c25193d500f61cfc39e87392502021c25a845f08c60f54248808927ae0b5c20f9378a7af1cf439c807b02f616742519281010e12d422f873f08c60f54248805d27a14a060298e2f1ca60b5c06e83bb06560cf470482b903ee095c94080bca7ab017439c93a1095e4f2470f8e17010e117c16b86b127a7137406853a180ba1cfc39e87392742021c25a845f279e118c70b83d505ae12449e8c0e501a14e860ba873f0e7a1ce470f8e2f1ca602141678b0b05260edc7048257054e0bac93b82e3036a12344fa85f513de132c4f452898b3a05ec03d873907024a249d0808516160b4414b81f103fe4f3c72393cd095636429e7c0850e720b4414b802b096a118a9e6c0531ca638246fb80dd09320afc9b75289870216740bc817b00f6014c39c840309464f1c9e584bf01e212bc9e48e1f2512021c22f80d5006203442328099056e4cda9e5c59d0e7e1cf439c93c5010e12d422f846307aa1244071841f01a20b4471053c78946100c2ce807b00a61ce49e384bf095e4f2470f8ddf2512021c22f80db0062119496982b7277a1ac29e4c4af0de61bac39c808516160b4435886c30c7d4f1e2ce873f0e7a1ce49e28087096a117c231802b07aa1244044841f25120b4414b53c5883e394a9e1c7390d6218d43638e48a78339b42968dbca6f338d47188d7f0b3a4de2944ce251afa38842ce92891c3d4efe2128e5ea77b1b1c71047478e8e46aa9ddcdbd1c7203e41c08184a77336bc6d9938527214d4e3a69352a76f4e7470b53b58ef602f29cbc74d1cad34fe1c086690b3a167c144828b1a7e1d241cf9396a76736ec2ce8db2a76339b42ce9268a75f39443a68e4ca75b36f42508db2a74f4ca470d8635274d4eae9d582bb057a38b431a8e38a7574ca470b8e1b0c6a4d429d4c8590eb14e9e98484a11c514e7e9a8939ea6174c2c6f153a58e721ac431a86c71c9a126472452698e7249a2727c7390d62188c31a86c71c9e10dc72453a38e7238b471a91fd0b3a38ba9d0d3090b3a38929cfce17057a38e29bed37d1bbd4e260b69388a73b4e34714539b9bbe06446ca53998d9e18e29cbc1fb03f246aa9cad26127274c946ed53918cd2114a9c7c74d1cb54e363a68e24a6a30aec9a8538b88c6387a9c4c15f1b514e1e1cf91aaa70b0aec1c0800900160614225828aa70747f472b53818e8e0e0c8d5537f8a5a4a829bec1591b594b269648e51093a396a9bdc77101794de69448e2e8eb74a4c3ad8dc6a6ef0e046415375a3fa38b29b9d37305820b0c70153739c2a0afc71c52afa55e395a9b8c4631c9a0f5420c8e3e9b9710646e5536f84a64aca9b6c74d1c2d4dae20f8e2ca6d319a4642845326cb0df41c1874726c94d9e3348c84a6cb0f3c1e891aaa6c7095c11d5361892a02f29afc6691c2d4ace95980bc90af21bc42b86e0954b0e94552535d83ee0e0414c8284a6b71b3c17f534b874e4d2a9accc1b0752317a9abc381075d4d567148db91bfd4d4e3348e56a6a30b0c714534f82b237ba935c4a724d508f694e823ca69b37b43628deea6970e9460453498e9a38a29a3c8430f954d1615686cf05f54d0e14c82f6a51b003405e928d0ead4ce699c8dda9b7307fc6dc533f8a82190a99dc05d0a7a052299cc3811c511e2e0e2807b0f151f8e3e787e2854f020439c82a705251e2e1d7817f0f9a20843c55337a5a202f299ac869265f1dcc05e5329810a2c2a6dcc739010a0a9414a486b9b7221aa436c6f30dd61ce4436532387020a12970c4f30b6e168a96ec05f10bd4a5639c8395071a2e9293fc6a90de61bac39e927e8313020c39f82c705ee03940c49285a49e04040dc527f8c7212ac3684d8f858a0a5a585c73916151f0e43e886f0f85363642187aa9287020c0c4873f249e04040dc808924de4ca46c681651b51055e4a18d8f02ae093c98a8d4d24c301a40ab476f8f5a20843b7525f81ca0ab417b4d938102039415692e09617081416682969287044c4a1815706d2055c1278739122e05a40b38d4d1b7e03a403a49438dca1bdc19248cf839e0f1a40ac2c704991f063e088cf075220523e0c7c112862c2c6c98d8f24de057c6c64d9382d2250e4a18b0b1a9a351c93781551a95250e58588cf102a055c0748943049e1cfc37286f70e721bd4036804100860c9c28f8c4d172230f410b811d1b251f063e088149bd3004c01e81b903152c2e40a8b0b010604040c581a30f8136e66dc8da902de352a6dcc16102ba353a435cdb91bd205646b247c190d6))) (q (ReplayFast.packedGroup 6 0x4aca940d327058e4a0472d937927894c9e20180b70de61bac39c92811cb612ec98cc2cb0d624c26362863ea50300c415d807b038a014c05e877510b21f743b988690f4e1e1405b9385083e383a711c5e3084639a2707c0531616173c2918406961712b425d8e60806302dc01884b3010e1ce4231802b1b1e2c2a6fac053080d2c2e25984431bea4c22018c0b725022c2c01892c90936128495a8e53275a46d49e34031816e00c49948d7b1c364ad425b8dad0b9e14ec0b08e229af74ca46bd8df58b96108c20f93269af712b498c403196160b0c0e280b700624d3a0bbce05256a12dc6d585cf0a7605847074031810a01ec02980bd016e1ce41628db9054e0a4c14b8299003a07c4018844502ee391a222c73f096e173c2e580d10a7603cc07785f682ef1dcc43487570ee2219c3b4807b00a637d46c08033088900c603d8053017a1dcc43487570ee2219c3b48031006635e47048d7b079a05da6bcc05326dd00c63b988690eae1dc4433876900f6014c6fb8d79079a00c40bbc177012d4d3e161807b038a014c05e877510b21f7470f8e01269e386c95a84b727a636b29a7c053079a101c20f85231c4212b42e74b0b816e4a0472d8b0b2592125495a8e611b7a46d49a74b0b9c5202145858e1507424dcc0e2807b279a394495a84b71b7a4f4e2e780f9066a148c95053cd8846107c7348e61095a178c2e553558eea21643cf8e29010a2c2c70a83a126e6014c39c9355058a094c0f9829704720074013832b066a051c6de52819c7e4ca431a8e1b0c464a029e4ce2302c236b29ded3bd1c8e386c24a93c91c914ef6201849d092e387c9e48e52a64f38842f18e229c7f12ec2e785230b96071403d873f0de61bac39c82cb0d621b1c362863f00c24ad429d85f701de03440428e1f1c024ef46d682bf092a34fe07c8335254102de99380b702f71ce48fe8e4d0832107c71f84751cb902de0bd93271cda01ec37986eb0e72395c69f80d301b6035406e8deb1b0e397493b80811c6a0a9c71286690702258405b82c701a212ac31c82c70e7209ac3678ac905f609741568dfa816f03546c382a71c4a02dc70881f705161ea442c879f016e014c03392bc854f0b141534d3fa64e395c69f8e3526e349dc0b68dea9a7f05ec9938e6d094201ec02981c5058602f43b988690f0a1e9c9b893291c4a19a41c08d3f0516001c0bf537182f64c9c73684a100f6071402982c3017a1dcc43487a71c224dc47128669070207dc1455371a64e05ec73684a100f6071402982c3017a02143b988690eae1dc44338769264e01ec0298739058a0a9c14982971b0e0a640f88031088b4dc404b844502ef05dc006532782f64c9c9e693d3058e4f3c9ec8e3102da4f6a9e9c2c70e9a4f4a9edd3cf24ee379a9ecc73923fa107c9ebce2d24ee05b46f153d582da37729e7c0870e724f3a0bec4a902f94f4e39c91fd1ca2021c20f8e61279f12a40799289a512118a9e6c17b25ee4c9a71cd2731c714dc6018809aa64f16749939371059238ba9b8c59d02f64e3a993c17b0b3a396c9b88e1f057a49ac0e3807b00a64c9c05e80db1bca49dc9e7532782f6167472d93711c3e0af43ba88590f3e4e3c71783bb06564c9c9e68e08a6e305ec2ce8e5b24d6071c03d937101aa0a9c6c153cf8e9a38ba9e6c33d24ee4f1c9d9537180a61ce40428b0b052e38240f881ff05824dbc6fb532780a6095c938427f865e38220bdc73902f609fc04391fd096a4dc213fc2cb26f20b2c0bd8e5d04fe4c9c71293cd038a06ec71a92771bd54f360bd8e57092a037403d8053083e393431a86211c2239ac15c81f72743096c95953278e721ac40428293052e00743b5c2ed01a109fe0bd8e5d0972107c726417b85961ce4993817a82fb1ce49d0417b8e7e1cf439c876b02f6021c13f417b8e721dac358817b02fa167439f8e2f1ca60edc93b8c810bea37949e5c5d512b54f1e0ac8de49903499c908476b82f605f49e3859d038e01ec39f86eb0dea12e425a8e471c5e1dac2ac93b30a5a16e464092770be94f1e2ce8739278e1ac49e593cf1c42107c98453cb8e7238bc70f83b7010a0bac14953c782ea1cfc39c80c9096a38bc70f83b716160a4c14b8e0903fe37dc12982a724ee0b8c6c18de5036a064c4f2417d8e724c9c0be53a1810e118c00f93a0a6f312bc39c8d90a5031094713417d8e7e1cf439c817d010e12d413fd28108bd05f60be82bb26f216740e3807b00a64ecc72980dd093202f43ba88590f3e107c72386351c120cd4983417d8b3a071c03d873902fa09fc04384b5003e118a9bcc739264e4de29d0c739010e4f4c22f537980ba1cfc39e873904fe0aec9bc8087096a117c23180d127170f540728490a6f316740e3807b00a6394c06e8499017a1dd442c879f083e391c31a86211c12396412d92bc84ff16740e3807b02fa4f3c98493cb278d05f639c8e1f010a2c2c14b81f103fe4f320bdc17b02fa057c6dd417d859609fc25787390d6205f4043845f08c61374944c01f01a105f613f84af0e721ac4361817d0b3a05ec7178e5925e218d42128e4684ff05f439f873d0e7209fc04384b508be118c1ea849101124a2416b9379083e4e8a944c73d0e7209fc04384b508be1cfc940c46307aa124400f93d084ff05ec0af93b282fb167439c83812512007400c801f0196033414b938a82f7) (q (ReplayFast.packedGroup 6 0x4d8c00593269bfb1ce416586b10d8a4f8a6c4c7390932125495743cf8012107c1e79373275e4e6c39c91fd00f6071402980bd0ee621a43f68031086a36246fe9397038a01ec018877310d21e141c0818501ea01849dd8e690a8205226fec77310d21fb4018807b279a4d526c4c07b038a014c05e877510b21e7c005832f047d0f3e39c930905961ac403091fd0d8a1dac1e78dfd038a00c403d8053057e02f43b988690fda10dc72c8e27089a11a41c08d8912ae4f421e7c3cf1bfb10dc709476b8e7202143b5829287a303bc0f443cf8016071403d8053057e02f4959877304b6094c4348e591bfa1e143d393851b72389a004c41f006201ec02987390192033c249935d1c6a34e471681c723fa12e471793731c7202f43b8877310ce21a43b487850fda4d8c0028009079e0f440c2818107264f5c9c08e16a7af1ce415382931afe0a64234809aa6c74e442268e1708d20a9c6bf535d8926107c018807b00a61ce40e2935d26e602f43b988690fda4ebc8fe937726c64f349cbd391272d4f363a68e571c4a113415384691b0d4d8e20f805300624d74249807b038a4dcc05e939b0eea21643cf800b26c54dde3b988690f4e1e140e2807b24d24d549c29376a73738443a68e14a6ef1dcc43487ed0f0a071424980c5019200c403d926926aa11341c0846508ce11a40c18e451b16063c02480aca6bb071424980cf019201ec39c84b50972391c70282bf017a1dc43b9886710d21da43c287a70fda4c7c2268005270a360670d82a70526360414c809aa63f0afc06280c900f6119423384691c76360415380491c364d7405752f5897e1cfc2fa80311cda37bc9aa85d526ed37d66bf82a71c2d36a637b86eb029f0d140a640b7819a1bdc37580b7068a053a05bc1c5019e032403d8739004e03d407f8297030a06041c0939a806302dc0188da901a6036c06a80dd27c24f3416492770102379c25692f49b534f5c98f8df5016e36a42e585cf0062018c16393dd27ce0eec19e93ed0bc621aa9f6c73f1c9214ec2fb53d7a7ce4c7c6fa80b71b52172c2e780310dee1bac9ee93eb0592178c1dd83490a9605be6f1816f1c954c7e0188da9016e173c2e58df527da4f5c71c849b265212fc291807b0e7e0b1c9f383bb24ee0cac19e92f30bee14ec70d8db1057a4c7a9ebc63527ad4fb625f80b71b524f9c9f5c5cb0b9e1cfc37b86eb059249dc1dd85f70a7a0d229f3cdf5016e36a42e7803102c338b495a853b1b5e058471953e3886e38da9f0ce31236a37826fac403016e36a42e585cf006201ec02986eb0dea37d44b082c7083e4f749f08e3925924f9415e92f3017a4f9c71793e31ca54bce0ba81bb25e637849f4c33d07754f9e1e6852300a61dd442c87dd080d4f9699485cb0b9e1bac37a8e211c2e4f8e2f183bb067a15529f0c2c70e721ac43638066a7bf03949e953dda36a49dc7184df5880636a49848e3c8793172c6fa83c9079a167c9ecc73926df021c23152f5a4ce03426fac4a50b9e148c6fa4da9806202dc25b93d7006202dc256841f1c6249dc033c16d1bcd00c605b86f70dd61ce41d0803101a6036c06a80dd26de0e049e6808100ce4f1c9e992f527b246d46f28de31bba018495a8e55069a36a46f793db866a19a460753d9a78e0e842da86f70dd61ce47248e5325ca4de47068061069a0cd472a8c0f0cd239829e3c4ad096e3922033c0b70062036c06a80dd279a02040698067278e4f4e02f82c701a1019e05b84b300cd4f366c291b51aed4f1e20186f30dd64c24321536fa63246d46ef82a71aed4c666c282a71c414c2637986eb0e724c62033c03101ba035405b84ad09762c2c7298d85054e38841c086691c7a037439c8067084a2b241358e5e83f31e143d387ed03f138f620192d6806302dc01884b30b9625840438739016e12cc231801f1caa4bda69bc5e30846106471e4961810e1ce423183d5003e117c39e82c7279e034407291ca83f710d47254031816e07ec24985cf1a6e00c472392b50a764f1c6d94031816e00c40fd8d3709260e042508495089225849d082d52785258639c896512c2124c1d086f70dd63954964936f1c2a4ad419a834d181d395637986eb0e720b2c3588445261134de24985cb093a125c72991b50bc637940b78e5483f700c415d81c5016e01ec02980bd0ee621a43c287a70fda07ec69b81f91c8e4ad425b8db30b9e14ec9e3c1611ca934de0fd8031057602dc3a485cf0a464e8472781771a6e34fc9e2ce47256a36ca9d0c7490b9e39449b7853b02c239a2727c2c71c9d34de05b87490b9e148c01882bb00f6071402980bd0ee621a43d3838102ee07dc14584471a7e34dc9b75379a5ca36da69bc2cb1a6d4dbe72892b51b7934fe0e2807b1a7d34de3a48053017a1dc443387fd07421bdc3758d372502394403092b5088a0d346de833512514a0602987390d621b1c36293a11cbd34de3a485cb0ba2173c39c84d30d6610d43588e690a7639423a4c4b7097639420fdc031057601ec0e28053017a1dcc43487ed0f4e1e1405b928103f207ec2e5859f8846107c72a85e31ca507ee01882bb00f6071402980bd0ee621a43c287a70fda4a040fc80b7095a4f120fcc3810576071403d87390b3e4e14334844f051625941448465000e07d40fd81f905321d240bf818f073e02548d58d331a6e011c059532784ae) (ReplayFast.packedGroup 6 0x35049cf80bd0ee621a43f68c871a820014994803100f638140bd84ad09662c2c71d8e529a8312ec2578e5c9a73321c00282c7265200c403d80531a724e7c05e877310d21fb46a08d919c2e38c471c93cf1c7638ba6a0c07b00a602f43b988690f4e1e1464380310e7234f41c08c85083206140c1874d0e96391400380fd01f635047308475050a4e3c1cf866b235534f63a693549a7301ec39c84b5095e394c7188d3d1b223882643c005058e321c69c81c503864bcc93b8d371b5e173c2a5936a9c7b09844624d399a7200141638e3c9a73321c00282c700be00c439c841f1a72393c7348e391c6a38b48fe844525031da47174e69858e4ca402f80310e72388c2e785cb274225847348381190a255c33484451c8d39a670d854b0a764f22711c7391c9a389473691fd07024d9c72b4d3980f6014c002841f275602f43b988690fda4ca40188739250239a469c8e171c7238b48fe8e231c5d4a066438e4f000905ee018807b1cda38940bd8e3b1cad39a66438005058e4ca402f803102ea39a407780d112ae1d3499c4e698b6a1d3497a4e4b88d2261a643c005058e321c71ed27707760cf49c44e3b879a4e4269dcc830b7631fa643c41f190e071469b84b71c59321e20f8005265234ec9cf803100f6014c39c80bd0ee621a43f68c871a72385c7168e3923fa12dc7178e351c4719a49b193651909321e00293291a764e7c03d8053017a107c25f80310e7a1ce49bb874d1c460e0464286690d2e321c36886291c9a12cc7234e239c4a12dc70d4e05a65235ec7124d3b800a4ca4018807b00a61ce425d84b5097234dc20f8e2d1a76386c7268e471b230e0415d8c85017a19ac3a5877310d21e143d38183030a001c07e80fb270e0a1269bc1c5038e38d20b7c4bf0e7e073c2ea85f502dd2c1e6f082bb1bbd05be39c8c831a2a0a041d58e16800b1bdc375800505920eec1a48b07092634dc6c89309256a05ba6c8c2c924e649ac25284a125ca4f3c96492b51cad34de24984bf092e4fac6c44b07800a0b2493380310e722c1c7028d371c1a03cc9e783c901a238249398085137619a47004d37960e001416486eb0dee0eec1a4927700621bcc6c88d37250e05da69bc00500622c1c6c88d3724e5364616483b70e723642702cb07000a0b241db927700621cfc39c84bf27d617d47028ddd1c22175468a89b519021ac468b869724e5381693b817705920edc1d080310e7234dc71c8d918d623204178825711892c1e00292771b222c1c0dd8177095a379a6c8c0c9000a0b249339277083e2c1c0dd8177088a378a583c005160e49cc93b93d51a6f0b241dd832b00f6014c160806904792c1e064800505920eec19583b724ee00c403d817500a61cfc39c84bb095e05dc5838e0d1bce095c11e82b9263238840448193052606d417189ec847b08f405e4b07800a49dc25d84af0e7e17d425c80c905920edc0188739083e39347028de30baa095c6418d15160e0b8c1498b7104fa386a0bbc1c7037637aa0a7c2b924e1001639c8005029e38c40bb849307924cf471e937482ef00140a78e3102ee38d49f084ad079238f471692b5266105de002814f1c6203cc69c803100f6014c39c81c702ee0f249b98e39017a1dcc43487ed1c7a38b403091fd1c5e1da406882c526d2385a3b4c739010a4d7c4dd43c98e720b2c6c84177800a053c71886f30dd612ac2578642829f001401886f70dd61ce40a7849302ee1da41e4886b23fa4ad41a693ad27424bf419a869d188921ae24985cb2592392423a85e31c7610bc72543c98926172c20184a52592398423a8d3682ef1ce40b7926b1cda12942509383275d05be249873926120b2c35891fd0d8e397424f8e52829f0714002803100f6014c0a78e690ed24dcc05e877510b21f7471183c902ee053c0028e69038a01ec02980310ed24dcc05e877510b21f7471183c90b96173c29185b500c634fc9bc91b50bc605bc95a886a9c47172c7308e23274139a637986eb096e12ec321414f838a001403d814f1cd24e6c0e2807b000a053c734937300621ce496b840323fa4a04993838126a63212993c0610e9a3974712931f81e637f2940c1c500f6014c05e877310d21fb43d38785006239849aa926901e60e040fb9385089a255c0c1828508ca02540c782990162362a734c73926120b2c35880610d8e1dac7068e21057e07dc940414f800a053c71e93af095638fe72e874d1cc10586335874b01fa03ec9c3414f819a0714002807b00a61bdc37584b5095e12e47298e5d1c1a39241e682bf017a1dd442c87dd2572101c6db80098a46053a002c005001238fc2e7841f02c138fe25b936a9c271f6c0fdc8690fd900160048031000a124c24b849b092a1da49344005838a002425f803100f6014c39f8739000a173c2e585230ed24dcc05e877310d21e143d387ed083e07ec9d0817700c247f495a853b1a7e4ee42fb934f01de37f604282c501a107ee2e78523083e381469f8db10a7a07ea6c0c08708bd1da639c9309059601848fe84451c7e0f3e1c08956800b002425b84bb26e6001420f8e04800b01ec0e28053017a1dcc43487ed0f4e1dc44338769096612dc06780c900621ce420f87491c8e4c7c228844d0cd200146c04009806201ec0298739083e00246c483cf1c6a380c71681c723fa38bc6fe93731c7202f43b988690fda)))) (q (q (ReplayFast.packedGroup 6 0xcc0308085058a0bb622287dc81ab00c4002873905da00c406a85cf0a46172c201818926e61bac37a8b0b24de15542f289429617100c964800500a6370c6e78033079a36e42038dc10fc207cc12988210f4608ea06ac031000a1ce406a82ed810e118c01483d5249e372a06ac18908064dcc018800524c24b24585869f058a4e7403e93530106063407a926f000a321c6de93c11c2a0cd495080db01aa0bb2585c0051bb61f763a68dd68d3f1cfc3ee4033800a4e52018c00524c21ce4067803100664ca46bc8c810d3e19a45858e470956394a6bcc0cf019a062499484bd24de03240c680270dee1bcc37584031b3912f600292611ba2376c9e79324806700c425e8032961747f49e78e48897b033c064800524c21ce42568b0b09663744729818d0cd2009c14b8e208067062401880cf00664f3c71f4033800a321c0c49373019e032439c803324de06340138101052e367a019c493019e032400292610e72376c6e18dcf264a01fc6dc82a7052e37046ba81f101aa35e2018c0c90312001439c841f1af6321c6d2932926a200cc937818d0202366c9948005097e498425e862900621d6c334817b8e9a05ea6d2c005083e35ec643818926e636926bdc0cf019a032400292610e9211142598d7b0cd2391a6d2c0cf01921ce4019926f031a009c08082971b3e366e8fe8d9b1b61367e00292611a721d6c33483ac8067037424980cf0192001493080530e7237346ed91fd264a373c6dc82a7052601fc6e08d75053202f4019846925a2026a6cec63904d636461a388149b1319a46d6475b9b7a054c6d243ad9b3a36ca176cdef254a362a0c4cd9f07920b2c002873f1c0a364470283ad07920b2c0028e3d083e0624984875b00c211146c441898e720b2c358800500be18d49e992111b9a03bc17982ed03111d6e39c82cb1c0a1ac436283ad0792383400280530dee1bac9848061088a1dac9088c8710d60d349378dc31bb20afc12d875a9c7b1cfc39e80830102021c6ba848d1c96373a702c3ad0792383400286eb0dea032424984b5097612e46438e05083e37446a08e5324de063403f8db70ab203d42968c7f075638f2702c005097203247024e3d87524a8269ccd391b59383e15f8e00875b0eb46cfc00526650eb61e482cb000a1cfc6cf83ad1b2337443eec083252e063400d81011b2203421d6cd9f000a1cfc20f83ad0c6a37340419297031a4f4c0808d90875b1ce416583c91c1a367c35886c50fba0aec13c800524c2014c39f873d261247f470780830102370c6e78dd9091a1254223825b12a20eb43ad4e0f8e720f247068d9f261247f4030841f05961ac436287dd057601f400280531caa03446438d8901de02f43b888670ffa383c21b8e589c1f1b1435983c91c1a1a540029261088e134c21b8e6b0baa4d32706c00501b6035406e8de71b0a4a946e84d9f800a12e406483c91c1a107c6e8926f031a36dc08081531b3d38360028e059b9a49bc0c68db10202366e0a98d9a9b3b054c6ce4d3d866a4dfa3eec3c90fba4ca469e4d9181ca03bc0dc4d3d800a371c9378dad010606340808d3982a636521e4c4af07911f7616587390fba4c2435880610c421dac0188e208fbb36441658005019212d425d84b91a7a35ec69c8c87057e1f726c8c0d501ba4c623eec07f0926001402980bd0eea21643ee841f1ba2350493792b91b6d35ee00287391b9a340470d4d3d800a1ce46e18d011c0134e600287391b9e387c680d2b70319321e0e481cd1b7649bc6eb400580ca00124b0ce310dee1bac7068345065e3022435d34b26b105ee39c92ae80cf0e0419a8c08806310dc713400580621ce4002805f26520b1c033849302f6321c9d393c324d621ac71c84a112c203cc068869d137521ae93580311c460e0443589570889321e0bd8493058e100c24e84a312c24f3c1e492c892c3397472989610b9505ee2498497093612546c492690b9618d44b08e4680cf00141638c8700ce0714979927727ba34da033cc87000a0b1c994805f006205d439f873902f6340493b83bb067a34e49e1927326fa019c07993cf01a202044dd81b50cd2227c6f281931b0534e603384ab261534060bd8c87000a0b1c994805f0062167c9e18d391cd239146804d399c6238e407993cf25020342680d36d1c51167e9e3859f190234043a68e229a0338c42558e2c9903167c73084ab1ca11a7e71084ab1c35167e25784b91c9105ee6438005058e00c403d840302f60e841dd832b067a167c64092731a7203e434f93710b9e4f9429182bd254132061db87390d620f243628c8105e238f472f459f82f6001416383bb067a0cac93b8c87265200c403d80530b3e49cc69c869f26e212b42598e211ca60af4680469f88061bac37a85b50ab21a7a69cc17b000a0b1c1dd833d190e4ca4018807b00a636dc6d693cf057a36cc680c0bd1c7607ec3b9469f80f61ce407c852d1a021a7c950459f880601ec39f86eb0e721bd425d84af1a8217d42ac8e211b6e34ec07c852d1a020a04950417b990e00141639329006201ec0298d391c0a4e7c05e87730eea21a442c87ed0fba364469e817b0b9625846bd859f079a38ec7074d3d80f6014c0029329058e321c69c8e05273e02f402f80311a7a39161c089570e9a03440798e609c0b1ce435883c90d8a4efa69ccc87000a4ca403d80531a72) (q (ReplayFast.packedGroup 6 0x20429d848d0bee073c13f93e11c6e10cc719427f8e720e04494895712ca2544223827e80cf0f2416586f70dd60d3439f873d00ce03ac0688081091a133c71793a31c62392c6bf44cf8e720e04494895712ca25449d98447066a38220bdc6f70dd60d3425e92930dea00c42ac806702f638bc7018e2d1c6a36bc296859d066631020bdc6f50dd600c42ac930907920e040bd85d32766133c7048e471cae0cd42968c068ba7302463f8141065e36aa267c73f0e7a1ce49d9859d1c220cd4607844718060eb4246417b8dea1bac2ac849325821cfc2fa84cf276605ec07c8e091c8e395c6bc8d3c899f302469d8e11066a36ea0bdc4930b3a4ecc7088deb1a8203e419a80df181602f43b988690f0a074c0bf40678dee1bac1a680051aa6352c6ab91bd00cd02de1e482cb0dee1bac1a680050e7e1cf439c8d551c2e387c7008dad00b603ac19a80b7097203440408945127203f62468447125d02de6d686eb0dea00c470d85591c4a14b42ce8c4080131a7c0048161016e03f407584cf0d3e00240b080fd25ae4ad420180b701d6017425e873902f638bc6f093a31c721da433480d1259a1f7453481931afd167e2ea8d1482f74ad420181612526167c0bd8381256a03ac02e8739094219a44af8c8512ca16740fc80d11bd621a43b980bd01ae1f746c3459f87024ad420180eb00ba37bc9d8895701a24b343ee8a3d0326362a267c4cf01d6017437b86eb068a051c010801301a20b749284161a726055a07ec0c500121a7c39f80b701fa058496b84b7095615042f892ec81fb1bac00486f325261a7c4a180fc879f0d140a340fda5ae100c25580fd0e7e17d424984bd079e38d47088e6d1bd63974711805701be4cd40fc43cf8e7216742cf83cf1bc238e42ea86691a290f3e1c0874d190617546f740fd9c5e4e3c72b40b7800a1bcc37587391aae35846b683810cd232144a191bc80131a7c02e8005059602dc07780092612034495a8011079e03f46a643cf81de4aea07ec005237a0f3c6ab4009816e017400286f70de61bac25c80091a9a0d140a380130eb64942004c4b9097602dc077869f00ba12f400286e50dee1bac07e80091c6a38446b38381099e0ef41a28147065e03d407f878b1b420c9408c8b8081fb4b04077805d000a1bdc3758d611c5e382426780fd068a09fc3e4814710b2004c3cf9251049e49c2267d2cd23b903f61de827f26ad002625c92c1092602dc077869f097a4a4c2ce80fd10d21dcc40e80bd001205842918c490b85058602e8da88013167424983c900ba001437b86eb1ac6133c00485c281fb167425c84bb09260f243f6816101fa38c471683cd089a11a46bf83ad807a474207ec493097605843f687a70f0a167407783c90e720e049c28961075a32140c28183089a0a643a5866b01fa03ec0c7839f08d24b3c69991aa82c31e9c3c2859d000a354c6ab8d3103ee0e0414583ad030a05840c140b787920b2c02e84bd000a1cfc39e85d302ae373c6a68dd11b7e03ac06f80b72612034495a80811c7a17d46eb848d088e17544c445d387921a7c25e92931a724c2495a86210ba6384472b8deb1cba39ac02b81f7092a096406f92b28ba70f2439f92b50bea100c165805d000a174c8de93a30b3a03ac1c08e531bca4f2c06845d387921cfc95a85f50596017400285d30702355c7188de101d617544da80d08ba70f24165805d000a255c6418d3b01a215040758d650ba6358a69cc3c90d3e12f425d80b7190235e469c8deb01be35026bcce5301be379269cc3810e7e17d42ce8c8303b2133c6f34c819c62037c6f04b0b800a353c06f8d628d3f1a7c5854c498ba24bb2585c6f30dd64edc4a1d2b50c851f7601e80eb00ba4b3403882d9259d1a7e0028d5501d60174165869f01a20044037469f9c3e0f2471084951c02015c70b80051aaa12f494986f30dd6032425d84b90d3e02f406c8d7d007a494c3adc2750c7d1a7e70f8e1b079a371c712859d092a00146aa80eb25261dcc3ba886910b21fb43cf844d08ca119c2348e191afa010c057925305c61d6c98d44bd897a0aec15c8e02897b383c70b40b789724b0425d849307924a4c05e80b7078e12f434f8c491b911a7e24984b9258202f43ba88590f3e12ec34f824f0eb64af4701475b865621ac13f859d065e384234fc49309724b0405e877310d21e9c3c284bb018a0f2416582ff05ee1b1414c83ad070216667188e2d083a38da25ec49309724b0405e877510b21e7c25e93071b8512f624984b9258202f43ba88590f3e1dcc43487a70f0a12ec37b86eb068a12f412792711c063824708859d10d512f625c92c10976031416582f705320eb41c093071c050eb6142800703ee0614704859d1c2102de3bb8843103e1dcc43487850926385c70f8dc71c4238946ef859d0baa170c29180b6806312ec9844005875a057c01882d307760cf400281691b2d118e937845f8692492a1d6c031000a1bdc37582c924ee0eec1a4926f265906266c48dbc81ab16648d540338bca1552018c0052666062439f873d0e7200c406a9329058e1a7c25e8033097e021c22f846327164f4a06ac031000a1ce406a83ad010e47f42318dcd005206321d6c0d5031200c43ee869f058a020c0c6810124de1d6c1d68083031a0404937800524c219a469c475b81060634080926f0eb51f760028dcd1bb6) (ReplayFast.packedGroup 6 0x1f2c26982f705320a2499181f50ba601043348dfe89a703ac13481c500be0ef49ab832b0ba6005440a427fa6521cf4710827f1c3605bc31486d084ff03ac134932900be104c3ae416f81d609a416383c705fd02de0e29329273e0b1c02f80050e7235b46aa84a10cd20e044b28c8512be07e44348773017a062458540078d661a82001c06700120b1c39c83c9097618d435886c50b320024163873900ce12ec35886c50c6a0f240018e531c8e107472c400380120b1c39c806709761ac4362863507921a549949293016e09a407583c705ee1da41c084d30006001c3b88de6800f0f24075826900be4a6434f400387020aec14c827f038a02f43b988690f0a1e9c1449323000e000c0fa8185088e022c3b5816f0ee3378c20e934c8ed737e41568d8489a712ec44393d282df0e0415d827f038a1acc0b780bd0ee21dcc43388690ffa1e143d382892646001c0c2817f088e07542694769a6521dac710475da4b238623adc69f1bce03646bb469f81be035c6c2427f893a1254724416f857603ac13481c500be02f43bb88430f964d5c19580d5102902de0028d631ab601b620e8d6a80cf0024994929300be001439c8d3700ce355c7178e171bc238d413480eb093e16740368e39273e19a44dc827f1c5a38ec3f688690ee602f406b92991afd01b671a849f000a355c07582691bc24ca402f83c90c6a38c46408e2d02de01641e680bd0ee621a43f6844d08ce02da033c0092652019c72b8e1f07024e3c0028d6101d609a472b8de500be1cfc1e485f51ca61754036803f007a4b2c9878a3e80cf00249948067078e1d6c6f58e2507020efc34f475ba6920e043a6869f077e37ba3a5d30d0515019e69b8009058e4ca494986e50dd60f2403380eb0c6a1d2c3ad875d04d20f1c17b82ff05321b14398877f0ed2037c6ef8deb070216746448c5f06e22b0a3bfcde71cba38842ce8381077e317a3b4c0bd0ee621a43d387850ed239ac20e8e4c8ed316743b4876b9c361074713476987024c8c00381848ebb0aec5838e251c4216740b7475b858e124c24e93a48e971cfc2fa80591c3639347248de3070217544ac4067800a35541c080668e93010c8d9409b800a026a34fc73918be318c2ce866b8cd239b22e9c65f00e1133e01e91de88931ddc05e43cf86be319a176c0e125bd0a167188e2f0e7e1cf439c8d7f091a06d4234819314b5035600a8070816f496471540678e7e17d400291bd1ace358c6a785d51905002639c8009010a0b1414b801d00ce02dc6e48ddb05da0a1205bc06700121ce404282c5052e007400a800501aa02dc6ab40d580f6019c0048739010a0b1414b801d002a0a4c14c82a71b720714142837f01aa02de07586f30dd602da06ac00501aa35821bfc0f30956034206ac0051ada12846a9805701a90a1603392d6831303cc25680d081371d346b3406780121ce404282c5052e0a9c39f86f70dd61cf437a83c9091a026c25d84b900ce375c6e68dc91b9e370c6e88d75031211a41a68da70ab20cd42968c2880cf002404d84b909761cf439f82a70792123439c8085058a0a5c13c86eb0dea019c7178e311bea38d4716818908d216746d785590a5a333204dc739010a0b1414b801d0ed61ac2033c07b00ce0f2439c8009010a0b141498299052e0a9c6dc8279258200c49de82850312026c7048db31c8e394c6c18e57057e0cd407c852d01b24a8204dc0310dd61bdc1a69309018a4b0403d82a707921ce404282c5052e07c400e801505260a646dc837f01f2026c2ce92a710d5026e72e8e4d1bf6361c1e6803708d2036404d800d27521db21bfc73d0e7e12349d98db71ae611a463583a918550a1600280d51ac10626013801d0dee1bac1e740d5800a354c6b18d511a860afc01b846901b2022e99b809a80131bcc375800900ce05840e281c31a6e250c6d74067811637240e48c8700ce369a045c1c5038634dc6d78067a56a00c2004c4bd2526001437b86eb00120d34033816101aa0dfc0458d571c5e380c71c8daf01d619a4199818884ff00146ab840300c21ce49d18071007e00f4965930f14d1062607c8057000a355c20180610e72303c6228179274628c425b85cf2596148c0a1878110861e8493880fd849e01c2045c4bd011638246d98e5b00ae07dc07c83350e9a395c11f84b70b9e1e8c29188210f06050a045c6f70dd60d3425e8403070203f4075808b065e09fa045c3810e72249c4948c09181e11242ce81890cd2112c07c8e151cda1d240fb85cf0a4634fc0a187810efe210c42c875d0f561e1c006828502fe00bc0458299031e02ac6c5437f80ce4b5a1bcca25074e28d213fc3311b5505ee13a807081fb001439c8d531a964f6c6b640d580ce058400484bd000a355470b8e1f1c0236b4714805b01d6015c07c833509424b5c9c684b70b9e148c69f81430f02210c3d080d5236a377c06b8d7d007a01c48e2824f1be207cc11c40d5800a3554075805b0de61bac71080d91afa00f405bc07104ea18ea033c6f70dd600241a680050e7e1cf416583c900ce055c6e48dcf1a9a370c6e38da71ba2016c0758335016e12e4068808101fa38f205bcdc31b4e0cd40ab866b1a6a1bac37a80311b9a15646eb852d180e31043a5837906fe0352033c3c905961bdc3758009069a1cfc39e80b702f6018420184b90c42019c22285cb0b9e))) (q (ReplayFast.packedGroup 6 0x35522ccc0051aa1134e0028d4e899300146a544bd800a351a24ac0051a85118e0028d4c888b00146ab4351800a35aa1a6c2d726390c8e0b690cc85db181c01642a78d121d12144c8510f610a160b6909e84ff073485d854b0a7a42d421190b883f3120c8df414780ba051a0f8c1f1032606447b941f19f52065c7f541a5865e01ba06ac07d038a0e0406a817e831b01048e841778d22121a0b0c5e503d103561458d8d0f1102f607884e480e320843e6406f857e015c0e2935724e21e7c42c87c880630cbc19890528013000c37b86eb08c6000c16483bb00060b2493383b7001203ac018808524f607c417180d480630024001806f00620b241db807105920632038d2770e7e06d407592670dca1bdc39c92ab064a4c3c50f836913e501be00186eb0dee0d2493382ed00060b24075803d254e0eda018c6eb0dee0d24379806f256a00c4321406f8e7e000c93b81b5001203ac16483b724ce1cf40378dbf1bae371c0b08d75079212346e885f50baa11a46368a5904fa4c3c5b082e3255501be39f800324ee06d400480eb05920edc933873900de03240388deb1bbe1674334889f236e4c3c35882f1255501c639f81b501d601c42ce889f12ae064c9878d7d255609f417188e880e3032439c8e2500e206946c3406f800649dc0bb800901d6499c164807f01a2124c0378ddd1bd6377c6bb80570572167433491b7079212e43ad8de71bc602f423483cd0ef6113407ec7cf0fe901be001800905920edc933832b00de03f40c6c2f104ea21b207ec00324ce0024075873f24ee06d439e80fd25564c3c51e827d140205bc15a40fd9c0235f40c989ed04b2094471391c31be101be16480eb01a2124c93b8177076e01fc2ce84471c2238940388d8700ae0ae41e4819301ae4b4c981802f01f9002600182c9076e499c93b80050e7e35346a78d53001202146dc82a724f635440da8d43031a0b8c17582e904a2064c06889ed13ea46f434b84bb1ad900260028d5300ae353400192771a9e06ec16483b724ce0cac03f8d55057201bc0c6808101ca0024068849303f2062458580bd253a4c1a0fcc003000a49dc16486f30dd646f40fc837f0c8507e60028d671a9e1cfc39c8d630bea167a0c6c00324ee00146a78d4d05921cfc39e8739036a350c0c68193237a22940c48d63091a11a452d406f800a35546a68d4f03761cfc39c806f0cd202040648d6d036a350c0d2c6b103260bac94d888a831b00146a781570e7e1ce40da8d43032629a2037c0051aa6355415c8669001235b2036c3a5166d000e001817500de063412781a504d201b20c6c06f00be000c93780830dee1bac0c680271b2101b60379329000a35846aa806d0cd235b2038c66b1c4901be001806f00e1026e014801307f901be9378083031a4a5c0d1809b0026006c077806e83e31ce46c7409b800a352c0aa8d4680e3000c937809b02ea1bdc375834d0f82001403887331aae38bc7018de1037a07c41278275066607e493c82c505ce21b20fcc07f1c0612f470b92710cd21e8c71c882107921de47188c8126c107c600281f91aad01c6001926f0dee1bac1a6807101d607c48e741f980e607c601f80830e7e37a20b7c0412389026e02a80571b5501c60ba87c124de020c00287391aa635846a78d4b057e06fc19a80091ada19a46aa82c51a01002603f8057000a1ce416583c91ac62c2c24a80bd0eea21643cf823f03e207dc14b8d548007000c004932902c218d46e683c90c46374420e8dd8800700240018071000a02dc6ab40718012000c0b79329273e01c404d80b784d203bc02f807481370e0416381c526524a4c02f80050de61bac39c8d611ada128404d8669236a32144b281f9088a21a46ad87730f8e0f3434f80b704d618e205bc0051ac635b433484a101de0b1c05b82f705320a243d688210fe6132422740b78e722b2402f86e50dee0ef41d7832b06a2217c1918ba480e3000c07780092652017c0028d5504d24a6400493291afa00146aa8e1f00061cfc37286f70e7a02dc6f8832300e200fc96580431b2a38642478197063a11ac509416f8012000c036816f007a01c20b7c2690c4603bc163932900be1cf405b82b505f601c4008927f01a102de134805f255901b631a80051ab60f246b1862300d901c613480ef2551019e0fe82308007002402f80050de61bac1638067000602dc6ab826900e202dc71780092652385c0018e390cd200146ab80eb04d2378402f9299050902de001806700120b1c02f80050de61bac05b8d6104d201c403380b70b3200146b080eb0012000c72d93291c3e07149cf92930e7a05bc7298d790da2126c05e827f09a5166602a80592789134e0758269058e1dcc3bb886910861e9c3e5932309a64d0a13fd3291c3e00146b0805f03ea37dc02085d2816f000c0338009058e4ca4949805f0de61bac05b826904fe16643ae807180e24e640b7475d870202e4994939f0e7205bc359875d0cd232140fc886910821a823aed28f1bdd166607582692652017c6ef80d7253235f213fc00926524a4c0338003016e09a4163805f04fe01c42cc86cf02dd01c60758071002211122ccc6f30dd618e213fc00926524a4c0338003016e07149cf873d04fe0e040b786d10b3218a434fc739259202f402c895f0cd239422ccc38101d609a4163805f0ee61ddc43488430f4e) (q (ReplayFast.packedGroup 6 0x21641e2886e81ab038413a824f007a05bc077874b057207dc3d480f701aa43dc8b4803b063a0a1c0578769090e45545b0c6890c1a2fd2443c16f01de0eb46418859857234fc69d88591f6a2d8487b485983ee0944443481f81de0ae47a190b7201e05bc880803b04a2210401a82991f721da4989803d10b206b40579163090e0b241e2868d05f91d2e3a58f031aaa207a6abc3df07ba1bfa6aac0ef0e963c0c7048e0702d23fe40b9815f225e414c07f81490a82449420f8419084a44b488f91310bde1b3c0f484e1035620e623f87448e9703ac40c8838857701f415d83810e95354e075881890db16a424348399ff220e40b390ca907305bc8758ff9214e07d40758df31f6220e488a83c510d9354612b8d3c8f5307dc3d48ffe9a9f04dc2d781b490e700fc4394d4d89ea1462241c2b10905352e7d480352189351e6a380d701be3ee26a3cfa901b243726a1c24f04a2096477893451e9135067f580d71ee534fe69e8fff1f6a00d487b4d3d83ee1ea21a5cf2306963a6a69dc2511fe533366669312905707dc79187a987020cbc415828a850f07dc14c82870f524c040a7832f108243da69cc30d23f534de40c8ffa9a6b03cc9ad4c418a2e1d12443cfad10723fca1f4c6890d05001e1e28d5f0d3e0b2415c808118820344778849304a2221c0e38f4707d23d2c64692d905321e9417e87a7000d34ce3638f429a6300448e74887857207dc03e8057258e4c044434d1585961b1417d4d0180ba0342666c2e301c11eae3d5828a99131b343a245e781de138c27286cd237d07b62f381ec990f0ef43c2832b12c600c2642c5ad0e8931061e282c901ca364c02382ad1881320e1e281e699031a3c15a4c7f85920622636c1330272040c8fd4c6b8d6231263008682981303ac8e74035806a3022352c6a501a131162918148988302bc17e81ad18571a343a2485983ea0aec07b803b01aa21644204c2981fe052a1a6c05d0699302614e884096c3065c3b74b0b908e0ff2583d2b11ff529a63b3838494b70f4c2084a59867e0ce437f43e985ae476210fc3e9043d28f6300863e94631a1c3414a01896e10423c4c7890f411dbe14e876e93eb16b428d49f38956138a4dcc6c90e8925861e9853b0821257e1e983f892b300ac1fd4943840208c2493c7090e89210e9808842910f08e419583b290f714541fe48778a9247ba436c1ef10da079a43ac07d02d23fac02b817302be437c81c80ff028e052499d832b0a8243840a790d910d3071c3b08868905720ac3d44483890602ba439c0d3239d1f5e3eb873a90df07bc436c5ab036d21ae8f4861490d3128c9134867804e0424192823490c30f4c1fd485f87a60ff23b7c03703ea025c3b7828690b30a640c7931290ab0104951485181e207a2423c3d907ae1bfa159c04705661214057484585661d12421c1c709324b1a420c1f5063a0a1c10e87990f5120fe973874e9073065c1a548378fd6175a418c0f109c520be02091ce90574c040a747c785164b6c3e3482982921c9c1a2482182d23ffa1a5c0f701a90d0e1a186f10695207e0b690ca8f571eac9a383ae811701e4045481d80ae4aca11ec0570479206601f91ce81ab0aec06a481580b24c1a408c49f2571203e32291f6900f16c48ff47fd809647d20bdc06102f50dfe030837e8ff749bc96647f9886a47c2309c7030c251856381861482ff01ec0bf423980ae08e2143c07d050d060603d8180830b01ec0c2409780f2025a227c07f089d101e02c8406830701ec0c1423f80ae08fa11dc0570475050e02a8142889b01fc226445180fe114204cc0790131027603c809c8fef132c237431f8e0e0c7a283c7050a0d142e382850a8a131c1428445058e0a1412145c07d0515114e03f84528a071c1428146178e06185a307c7030c1d184638186108feb218440747e790c21f9a3f9c861105d1fb643787f68eb321643ac479990b21e623bec8590ef91f66433937a8faf1f643eb47bb8fb21eea3d9c7d90f651e4e3ec87928fd720ac41447e9905620623eec82b10211f3e41588068f9b20ac3fd47cb90561faa3c8c82b0f211f26428883e8f8321443fc47bf90a21fa23d8c85110611b8643d86e08f5b21ec41c47a78f9e211a3d1c7cf106d1e7e41088448f3720843cd478b9086207a3c4c8430f7d1d5e43487568e7721dc39d478790ea1cea3afc8730e751b8642a86e0801b1d7c00647598eb200323abc75700191e161c081c505760eba0a7c057029d0386070803d25451e0602f88148eff16bc916477b8e3e08223bcc08524111dde03091b08eeb03b48dc445d810e1172059c081016502be04080ae864f1c34193424d80be0932230c08708c119fe39c867e852f021414b428f810a0a3a148c08505210a4e04282928ee702148d44295810a0a5228dc70b0a351a0e39c8682829b01740a6407580b601d2056c081015902ae04080aa81630204058414b80ba052a0a4c05d0291148638585208a3b1c2c28e45198e16146228fc70b0a3d1a0639c86808d0b1ce4342467d8e7219f2192c70d06490ca638683288e631c2439847358e121cd2087c083021d062e041818a882301842084009888600223b8c00525fd1cbe38e872e8ed70f6c8f34769808647423aec0051ad91d6e0028d668e6700146b246e5800a358a34fc0051ac119ae0028d5a8ba700146ac459f800a) (ReplayFast.packedGroup 6 0x4349274d519d8219a475b4d4b809e00b26a3c6030e4a1bfa6a1c2b10603039405742f98602030c17c4d4184fa1a5c8a04d3f878e06ac3a24d3d8b6202a40dc4d3b9a7634f4551864b17f134f632a8647153934ee5ff8aa10c9e2fda467c3a1119d31fe63f85f69a6f28e41cc8c5a999b0cc482a455d89de1574282487f89de21fa643c4ef0aba16ec9188504990716ec9a085db0fd6220a43fc55d26821414401887e98571bc41924b618b4e1d1209cc5a70a3104d609c801302692c1e34b8750910f04040c54389871a0e2243ac6870e8920f630787f31079100638288590a150fde1fb8017080121ce3af886f8eca1af2434c0e7015d21663e7878690871c7c91248418b72176a41cc801105a183c36d850287130e941c4482b8e721d12410c7270ab1207e39383468fbf13d428e47c58ebe1f2433847a989ea146a3d0c70d0e891e662ad85f08f1b200c3e2478b83c60f1a3bec8230bad1dbe4018504869b1c341a6476d8f261cea3acc2271a711d2e1f3860e8e8f04ac28f462b8f5a48fa304c1e101a1169609683268b371a2492444cf8ade1caa24cc6730e890ebe97d878c875b07fc14841ad825a0ca2018c1ad00620ccc88a4383825a146a1a6c68b0e890d2e27885a4864736049b783d5239507360e681c3064507360e69023039642c20e6c1c9038a073481541ed81e207b2191c1c7038a41b215dc0550a5a20443ef8142850b180433e427fa44e01c41d7421f8b5606e20d6c03120cd068e0838146829f1a4424741218c021ac206ac2c918560bea05cc10d031502d608081a3031501961178231061e0c9201ac3332109001e003910b006a3c54032832281330bec06784e480cb00d478a817302be05a48a7905d1ff603fc0a48541228e03bc70f8e1d083e109420c914d22a2450c36785ef09c207a42d88838807b013443d403581d600d486681671a6d00d601e914d006a03646f98fb2807b4ac40758ffb02d605548a7905d0bde477c6f991d3002601d40f78147029209d417887270e6206dc27085ad0b2d00d60b790f503e6015c856914d04a22c1c0b790f500f603dc01d831d0ed2450c6f98fb3032e11b404c876d0efa1e643ac821f0241001e0038065000e034c01a803d1d9e427c06b928b1f3100f601a8007017202d4069874b057207dc06a803d035a1a7c6af8d5d1dba1ea406b81d9059205c40ad8e831a863d1475b808100ba03fc1a68c7f028e05247a58f4706560ce419f85230a72053c37f879d0f4217e496d878b0516170c1c1837d0b361d1a0d6c873000d00f615c876f02de034c03a91cf049e00f46a082bb01ae352a06ac035000e03546a98edd01be3d0a06acd4701a64a2c3b74035806a03549588ece81ab09fc01ac00701a61d2c15c80d51d9e3f6c0b790a500760c741288769108200d485982991f324c4c0d680e1007a0ca413a91df075a02ba06ac00701a61d2c06a927705721ea40b791df007a01d41278d3e81ab49dc003874b103e036415c87a902de03547d682511a7d03563a587a902de0a140c781ad06520352142cccd23b909fe3a5927725621ea2003c00704fe0a1413f800706961d2a176c60905d90d2e15c825702da21d2143c62b0c621bfa13fc0070e9603bc14381691fb60d2c85b827f03de17bc0b990b884ff0ae402b807d078a42bc12b817302be0cbc85c9027029e03fc3b0933b029242ec13f8541244e128c85a434b82d23f6c1a58499046e42ba24cc34b01de0ae402b807d03de095c0b9832f029e42e43b085e5217612640e6922686970ae402b807d078a42bc12b817302be0cbc85c9027029e03fc3b0933b029242ec13f8499244d0a1e003874b06960a1c11b874b000e0d2c143882101de07bc2f784cf02e64592143c2b903ee015c03e83c5050e095c0b9815f22ca419c07f896302924cec195854122ce053c434915c90431d2c003834b24ee03bc41582b900ae01f40f784cf22c6095c0b9815f22ca419c2f2882112c5133e12b84ce90570ae40fb805700fa0a1c8b1825702e6057c8b2906701fe258c99d88218656459c421814e902b03bc93681a9008a0ac415680ad18da1f1e2d69248869749dc15c8d511041001e3a582b900ae01f4003834b1d9e3b740dd876f02e2056c7a28eb701fe4cec0a381491e8e0cac2a08f370946489c3b088148f5716bc3a2476f9dba059c74d434b81d61d2c40c834a899f0ae469e434b8696427c0b38fda869705bc07582b9251607c415d876f1fe6059c86242bb9ee6059c7d440078e960ae40fb80ef000e0d2c958869f1d9e357c15d81e703de063c0d48e83237e1dbc3668ef1055e1ea416482fc869703bc0fb84cf1d9e3a6c3d5818f06960f140f785ef02d63d123d5c0ef19061ea2267c2b902de1eac7ed90a50f8e063c3b784cf1f311f1e0b590b90bde474a3d5c16f01de221c3d583c503de17b494581b68f57133c42c40078e960ae40fb800725623b3c15d82370f530ae40fb8f2310560e040e2832f06de1eaa15dc3c51e460a1e1c087c7190d001e077874b03ee015c40f82871d9e3a6c0aa816b1d6e3d1402e82bb031e0d2c1e2800710dd0aee077816103ce3d1c1e281c709320aec79142878e9603bc15c816f050e3f6c852831d0076094442080350ed20a647cc90b3007a038498981ad015e09d419483ad890e2d8485e428782de1d2c0778887075a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c27448f191361c1491d80870102009400884cd098a229c44b868d07fa122a449c49f02a2363406380bf004200440f481330776360a42cc0c9010626ac2e3885889cf3e041998fae806b24cc0a88d8d017e00940108011128a00d42738893136a227c4d5877b133207a409983fd136e074c08d83ef1fcd224e24f8087010602140038731017e0084008859d112607a409988eb11163764194827100c923ae04180811bca36b41998dd11f75224e05f801101061dec4d6889d03d2473c0e9889306664252273c0bf010a020c33384e711d61dec47389ad113a07a413e817903a6425a475c49f017e0084008808311d6222c0bc81e90266473c44983331b5923ae13e80bf004200440f481331b4a16e445044e7817e008400888e913561dec0f481331b8d00d624f81511b1a032405f8085129216c46ea8de309ce275401a88e9136a26f44c3827d0996417c199910c806b032405f84e7010e37ac47588f111c6132c2238035225937ae1838087010a09f46f5905d0666442a6f5c27d072216746d449d5819202fc2738087010a020c4e289bb000e27544c7859d099640a419990a89bc724cc4a28ddd8cba1cc26eac9490e8624cc4a28731010e021434086c50192031c043808518d5252649987091b8a25243a24d8f898e1ada4a4c9450e621b2c06380bf0cc20bea4a2c71f135616e44d6493d8102020c49c89870b3a3a9c814842b204924ce46e8932927324e47c284671f0124e6234846b20ed24ce4998150869716c41a549338a46127c6c680c9018e0eec2e68932893f127c49bc71d0e6124ce04280830fd223e41c0814120c123e68368333223123762df85bb1369224e80e816d1d4d22160a0903f02da3af242cc1790fd340ac19990aa8d331b0c274449f818e008c330824c8697032405f80870102009400883fd0912123c36484e886130ff42444151811a36344a68151127224f446e83910102020c1848893069616bc3bd81b5036e24dc0e7812d0b6e23e42b4870724690d2e184889311ba24cc49e80c9017e009400891cf069616c449784e307f213141f590770897057c796434b8e0a0e440408083036e044c185c8591b810c2649e80bf00420044041818f02f20c243bd893303d204cc0e9811b1f990c2649e88dd0722032404185c7126e4b842db87e91baa1e1a0a8c08d129a363449c81510b16067e38e922482a324cc6e1889302f202fc0108011010604cc8e7811b1d1a057c7dd40918b12210a046cdc51b1a37746c78de306c2224c49e8deb127224cc1c887010102020c0bc84f10e7648fc3c992190f5a0d2c2d1808d125e02547bf819f02a20672046c49f02f222141c8808100ee02140418dcb0b5225246d8894504fa112c7c890211b52023404881cb0dba0c2c184866f0eae1a649974dcb8b52372a6f5c9390b4e1c2c1c887010e761e4c3d9836d11f21d146f58def128a37c613e829e9bdf0e44343868912822524497864725a937ae0bc8391041e47ec1948303022636a414e819e9bd3061c3a84db1810e020401280110d1236c26f3c3f10c1d37967bf83331f1d378e6e183611279377e3e785029b1f37746ef8d8d06c2363a6f0c5b10919363e2e883910e02224c6f08d8f12661e1c3e787eb0102020c6f281cf1bc606c26f2c087010217746f285b1125e24e42788dc10a0611b423381551f0537960408083036e378e0898dc11271378604080830b5e06dc096836d11f1377e6ee83910e0236341b0873b0f2624e40bc818f0ba202fc04181e903a6066c0aa901c9bbb0d8446e4dcb8d1a372a6d8c3fd091d360e6d28d83070236c26e1c0810106370a6edc5a70b0a1ea26ecc88f053200440118083046a228c10c8fcf2126054480f4dd79fbe064c7b34db18102020c6d88d829ba3066480e4dcf9b9e084c10c88cc9b9f22c410a89129b9b09f46d44dcb810e020426c848c9b9317ec3084dc7913e26ec13e8da5810a36946e38193032e3f8a6e3cda5010202147b581911f41371606380870776000a6e1c5ab03c606d26e0c5751b7f13c42824dbd9b7a046c08c89089b7b223c08e889a9b773eec7b081931f7936e627785630a0936de38d81410ac6046c29992130a090cd613e84472276417419a910a9b6717ec13e84470ce120263dd88089a9f020401080110106353c0d84db19b5a0cd47dd901d03323dfa6d7c6190dfd36b60408083212a3f440cc8f8e9b571d7c3b286b69b530214041838b1b8a1d9a6d3c75f0f62183a6d2c081010a020c7c8909703323f4a6d0c3a9074a24b26cfc3a9127118ae315866e841b0e441064d9d8c9e191c4694d9b844e0ad26c1c081010635fe6bf8d829b2f19349204d7f9afe3f940cb8fa29b07360c84c4d958f9e14126c8c4e90919363e49985731279363601081469b1706640c88f9a9b13032405f84e89b0f13c43b7c76f10e1361642c85029b073f540cc8f929aff06440c98f6c9afb16e44ab4d7b84c6019a534caf507da2b82106c27d14d1082e105820d0dfd35e624e83cd080e384c2294d7789420f342034d7581de03426b9c2c5054a07fc1474d6d8052351c8ce813290ab03a442a487990f2216a1c1c5ab0b0a13d41c14d6b8bf618526b3c3eb07de262a6b2c6b91ac71d944314d618d0a1a2422e4d5f81e2038c7ba4d5d809604da6adc085059e03426acd1fd0aae3556344867e821b) (q (ReplayFast.packedGroup 6 0x149c79e41218c7e048432046998d32067a6f1c0cd108617326ddc1631d511a666dd86989bab37346ea81671bb3056c7454dd580ba373402d8dd19d5205547474dcd82da05a40af8fbc9b7703342e546998d32016c3ad8709019a03046dd84e3190a371e06680c109d21a342714dbb80ba016c6dd469980b61d6c384805d0b1e1c7c39886991b76030406684e909c6201c4dc46998b1e1c7c398805d00c2156402f86f918921a643214dbba112057c7a74db580c2017c02e9083066644aa41bc753106e220a6d6c7210e6136a6007801d0d2208d26d2cda506a60d744574da591660da447b4d9f8b6204ca6c1c05f00ba0c341a4493f92620fbc49f4c4980ba016c6248eb902b63b7a624c16d02be40ea52fc7e90ef91a6606680c10d31275613a8074937b09a49518015049926d62a08148847707cc160823a9357010c039499d8c021a124ccc0c503dd265e35686010c71261616993e881ef03dc0cb8180840f081c12641858b3a06120a1c1c301f2050a4aac3e30dfd25260818015061e04c211fc2b9047d07260e48142927b1e9c350493386de0d9455149298e1a4722486c3731845241e0da9311043d205e3e4881691e3110c33648999132046408e8a5e9133287408d8bd0911b23c4446811d113123c608d8119120d23ae02e814900420342473c82d0c1d06762d192230339239627a88dd8e4e1bfa44ec3ef113717ec30748858b5617d242cc3ed0c9a183a41ec7110e551fa62b886490bb30fbc41c45018db6140430a45a1873e127a2cdc7430abb06d40d98045015d127e04a875f0f8211ca1fcc6970bf620f4336434b8622049c19343098b72168214fc16d02e617720a8c087010a3122046c7f31099001e003808d12ce0d84494408d800e127c0468151053e1cc406380bf0cc2197417d429f92523634063871f23c225541dd88dd066223e20a8c19f000e02344ad849f1252363406480bf004a004414f89550e3e1dec398895302a20d2c4a883f909c626f214fc55b000e02344ad89291b1a032405f8081004a004404185230e360a7c2ae830912a616bc2e38411239e06dc8418ebd0a2a106483c455d8b6e255a184c4ef0612073c04080830a6620343fa8801034e209428285030bb2255c08983e7097e466c0db89390b622542184c081010606c40da81130b5e254c4ab84ef0aba16dc3ff880b0a650a7e2918007011a256c4948d8d019202fc00889570b8e07a48e785b7110905464a98895017e02040108011010607a4099811b1b7502364948d8d010e008400880831b86024444a8955033e162c4a9813309de046c0a08db71f763f142ce8956806b41c41979058800f36340a880351b860234048800711ce067c445808700420044041858b02662394277811b028236dc7dd8fc50b3a23a2003cdc31b1a001c048889d017e009401080110e3a228c912858b113604cc8e783fd02820fbc7e081691d65001e24f80911b86363414f8179033e020c0408de5012a008400880850b1604cc47585eb0bde17943f480070612263c4c2827d02824082184c087010200940088308800f02fc00891cf010e009404280830cce36c400383fd130a050449e429f893e02446e18087010a020c6cf829f04fa001c4dd871d244a162c6c68081004a00441fe859b0b5217a44d58987028224e22cdcdb11b1a02040108011026626ac4cc8987012a046c0a08f60853f127c6c680c7010a0eec14f44e7823636e214fd1090666416a046c0351b8605440468dc511ea22ac14f89bf11ea0e446e188ab060e05e42738dcd13b1139e2d48689249236c214fcd8d018e02040418995012a166c4df4035811a00d46e28151060e139c14f89bf11ea02040418859115616bc0db812d11270d4c4924859932a36340638081010602542cdc1791efe0cc41dd8f92853f16b414f859b13b10a7e2d689bf11ea0e44040808304fa36a414f81790e0e22ac492812d036d0a7e13e85ad137e0e4404080830ebe36a41448179115606dc096892513a6086414f44e7811a00d447a81511b1a269c38284e7112623c44ec89dd1392032405f84e9010a133442c48f1810e02143448c489127023401a81511b1a031c01182f1049a235c4d388f5004a004401189d307fa08c41f7889291c71c1418383a90419139e046803511ea05446c684e6912708544a44859860e09f4106833120bd139e4ca89a71392032406380bf01020094008808500460fe427184c507d626f48a28fb7049a0a7413190fa806b05446c680c9017e02040128011093e24cc01a88591126243438f88430e62156c1a584e307f2238c4ce89b5131213c41f5850309ce1ffc90c85a108d224e4199912091c724346c68151093e24cc42c8893004a004438f873106960fe406480bf09c623c41c888e5137a238a478c90d1b1a054424f8933006a216444980250022210c38f873106960fe406480bf09c6156c4cb89bd130e13c447849bd898a0fac4d6d121066641da4cbc983098a175c41187631b6a0ccc7054949a08e0ccc8744945842a185a486c151126600d442c889311ce26b44cb83910aea23c427889aa91e31c140408083246a1e1c0e787cf0362044c28248938102020c2d7877b036e04b41a9890c90b300d4499849f02a23634449877b10b22272449c0351266032405f88931116228444e83910e3e210c398855b11e2) (ReplayFast.packedGroup 6 0xf54092802ca28b1c5c2df92eaa2834dbc2548490a0770d9465c436386c632f2812d03b204933fe2dd8cfe8e8f16b41fa8746a25f1c043818bf8a25b13342ee512b858a0a5a3bec1e3120d069e0d3877ca24b005c119511fa49e06da88cccb706b6313a65ac1750369313665a835b189944561b28cbca21b13ec016510b8a16140c18e8500a2031c641d38750a16f42dc5d950f7848e18f287ac029002e04da874c6d50e55438627480f10369437e1b98bb4a0bb0dcc5db4e0da0ba383286ec7230a9d436638f854ea19b191431e50cb8f9e20ca862c6530e5542f65f785b9240942ee36f8504a17303c427450b786b62e3285ac6470d7142ce25a86b0a107420c41e50b18af6416a857c4cd1c8d42b62ad8842a157212c35b50a98b7248d2853c3ef0c2d429638e8638a13b1cc439b871f0b1d33962dc85bb19c9203e27e86fe8ff3203c3fc50998612486c281508981fe0d22841c3ef10722172839c04f07f941c669285b91a3d0d8e1b1836716351f5e3eb83c2a0db0fbc90150678f9e219441e50618822190a82fc55b244928fe1c7839d147d07560ea8e46a0bb0e3c1ce8a42a0b71d8c82cc85d1079414e5108393174d413e1b58adaa0770e741ca8a52a05721743954ff99ff22e5c1c98a10a0531c0c80e5027899a1af2812ca1f07322eda0cdc1d50335408e2668872a03f0814166829694730e3c1ce8a38a03b17ec3e24fff871e0e741ca8a349ff72e8c1c98a1c9ff30e641c68a0e9c1b2e941c98a1e920f16ac483486781fe219a15dcfe31c19072e0e582ba9fe703b440c4e1f897e387a711c393248926f616389bc9c2310947084e219c42388a0c2c1c7030924ce1b9893291cb1c2c4724db789de36da408c0591021380e2d88e029b6316a46d8448381ce120a0bdc0eb02f53fae00291e49fc71ce4065805d003e03349b7805f25e2000a6f7c5871bdd1dce16687729fab013c1fd4fd3a292451420c8f169f9b0fec28c4fc589760b440684fbd896636024b0c4b712c13ee6383838f0ebd3ede1cd82a184320a82442c1e311093ed608e8db89f63212c7d7c6970d713eb633089369f4f0fb43074fa3804e004c1194f9b8df618fa6b0cd610cfd3e5e37e83489a6f098c96e423f83ee08fa525cd37071a0e4c5254f93871a0e4c5264f8587e235aa7c0c39d073e2cd27bfc5a70a353d6e0b58e8a9c3f107c71f480f9c26203a3fcce131ea21fe47ab4e139c3e384a7a5c6570ca62c6211cc08d0d7107ce0f982bf04713b7e0ff82309dbb036424d808a9d8318140164c658e2231943a74e7787a61dda2b9c573248139b607480749cd71a2430384590cf939a67348e6b13f2085c5024e6b8426085450e4e6993be27c410c89e09cc303bc0f381ef05ee0bfc70bc5ab1c2d397602480aa9cb73a7c0af8fc89cb3158c2b48e578ade33d272ac043239d394e07589d49ca301d403980c5002e1042727c5b1037138c602e8e310832107c83b4e4d8b5a147a725c4131e9d392627885029c8f48cc2ee4e458bd21d1271fce3f085610c48c44e3fa2ea10dc8bd4e3d85820ae48a54e3b8b5e1ea271cc5970b2a38de2d684f50a3d38d676c8edf08263b6a718c05d00b63acc717c4131d71384620e8e109c531be437685588c83190421d4e278dfa1bc42ac4e25884210b47944e239c4645dc21c917a9c4710bc218918c9c43106421284232305387e211841f084a464a70ec1f71039386e15c92d89bff0334060847f1bfe139270ccf3f082a3cca70bc68f0e89385628a8dfa9acf002434f499f9e8611ac74249819ace26041f6899e9c27384c21a84372319384e8c284392311384620b8f2c9c1f1be437685549c1b006c00781370266382e38691ae8c831f2c432463d8c821bb431e4e098b5a1ea2703ce07213a065c7d34e07833206447cb4e058e221d3a701c691015212426ffc01f001e1a341fd4deb9baa3a3c73881931d1937566ea8e77032e3b0a6eac199032239d26dac2190c2d232e701893a8c270c74309469986de22ca09fc69900c2017402d801b001e04fc6fa88cb026e37ec4e681691b6a104c0aa8eb49b6b017402d81551d65273603089cd083e10ac80149cd80c2016c4e0ce9908263a5a4d1c05d00b63752465cdb50d3203342c385cd1195266e38b92ea919737e402e805b083e104c75e8f3102aa1454750413f9b6a1a64030805d027e232c20f842b02d2057c7e1851520e5232e6da813f0b0e37ac34c88cb099a268c4cd865d128d266e0a0899a934719744d7499b9b6a161c066805d00b6173475e48cb92760d7433088c6827f37ac02e805b003e003c6ff813f07fa232c49d899b1c0e2702465c01f001e1a641fe8e0500ba016c26689a30cc622cc45e8e071195268e02e805b1346251c4e68e0787de0ccc7594e058cba0d74701c4cd128d04fe7018698827b04fc09e928c9c0710ac00f800f07fa057c030805d1c03107c8394dff8d32017c02e8dff0856057c6fd904e9bff017c02d80611e0237ec2098efe9bf7007c00783fc9bd71a6402d87311bd637e420f841d1eb537e6030805d00b63cf40af90829bef1c7c3984de3823a142a6dacdb50d32018402d8de31eaa107c8c54db58d32378c912805d00c215443908db5086a37926dac935083636d26fac7211b0537be38f806100ba13d42aa4deb819a1c7c2e64de580c2017402d8f551d7a))) (q (ReplayFast.packedGroup 6 0xd120a7c5b1029d4efe26293be920f16e4915409f8c12034404f8906a77f0fac2b8917c90571a2c41553bd89d212429dcd3b9195132862bd8ca0a7770fbc9434ce98af233a2675c57919d54ede9db91d6a773158c65653b7864611548f1539780424e5a5b3c5770ad62d9a650c56b19414ece391863aa0ef173c2f94ce98ada33a2675c56d19d5380683b8e011d654ec62fd8858a75f0db4916467184f219c29d6c4d70b9d4eae2d58744a22b44545fe52cb88fe17da93cd27925954ea64998bba8ce3110c33843b981860ee21b1c36317f94e9e3789224a74b17ec3365289896a4a22905c5bf24154e8e38891a695fb13bc57e53a18e22365a9cfd36b23f54e76322863ea7370dcc65253998d2e359441e520b89e6482a9cbc011026e4ae29cac6930e894e4e5bf821917fd4e463d88616a15720b48555355a6aa39229c7c3ed17794bf697e923ea71b16d4442521b87de192490d538b818a173a9c4c4f109e633aa9c3c4db09aa03428cfc5af0a35205e40b919ea70b0d841b68b8ea707481459952af9f7a4aba9c0c373120118563818614a6ff1924693537d8df213dc94c537b8e461bfc760c6031d81090e30282430c7d4de6934802ca6ef0d84558537587e6147a9b9c04f07f64dc6015823098a7314c2994b3b86c22cea916c37324594db641e885d105a46f2969d2ad25a549ae9358beaa6d7088c115802c987b0d8461e53698e761eec08e831ea6cf103c32153658d1a12427c2c3f123623e129b1c6970c964d629b0c4fb1a8d4d7e1b28bd6a6bb0d8460f51b7a36e2fca9adc36118414d6638193590ec6212c35c53598d72212c416883b1b920a6c99e51a78e56469c6e4534b905a20046e4934b0a094d5e1b98c16a197432c7c25355a19635aa6f4cde910914d4e2788e4f8c920fbc2bc921a8473192c11c8dc8999f16fc66740a5814a393a944c08725112a0e10b8a82a6a3051c2aa49458ca201a49988944a69f1f2c419534d8b0e1ea2939c5b124e511c62238470a697044c1078326a693191439b529d8b5e4a7291ac57f2469297e2ba8a5ea68f1a5c99a4d038b7216ec68153458e0647a29a1c697267946ae2fd91aaa56f0d9495b533d8bf619ba99cc149069147a68f4889aa66f023435e4a5f899a297a999c3ef0fd201a42669332a66b133432487e9215520e641c93338fca1102998c8330f961102996c84707f545463819150a653432c30b53278226156c28253258aa6155425b85caa647131c237531b85aa081a3eac7650fa94c661b88aa8a61f042c0a5530d86de3292985cd630d794c2627d86fea60f12a46c0530388860f9c24352ff877e4baa97ed2190b4548ae1f584c50ae248ac72452f58fd6214a024c049036d480e1f58d8486130fac90141a78b72069c18452f389e2111c2b883eb098a140c23787c110094bc60d981b701c602ba976c6532481153e8fe854ea5cf15c462551bb92c646ea72cc57d1945395e72b8bf30ae22f5a72bc57d0aee2f3a61cc577187136460408087017e03246c8455f8abe15c42c08e5919d5157e72b85770abd395e72b8ce6a5cb104431e455f8abe342a966d2cd09214b860a48342a5bf16e45f352dda5c216dc0d352d986c22e3296bc7150e262e22969cb9506b22eea968c63f0c72091435852cf8b7616e45ec52cd88aa13a2965cb31072e2eda964ca91072e29e25edc5810ade2f6a960c0e505f54af63298bfaa57702fc0f78d4ea573020c04081b6a56f0d4c1b48aa6a56b1c543898c18a56707bc0da52ad86ca4ab2957d1fd22fd4ab61b6835318494aae0d981b701c607ba8a0d141091d4aa61a9894aa54f0d4c62552a58c8a24da950c4af09d14a7627a85870a314a6e8db835506ce307294cc63f0c764a4e25c8410a51f1984398528b8cc21cda943c219073647aa940c57d0ca6416a84cc4f1213149fe2dd85d6a48f16ec92350d989ea43628c3c6530c9a34a28bfc1470ab13d3e8bf918708323d3a59fc361167d49e61ca839b16b549ce3468926a4e30e6c50346158736086430a4cff8b7233fa542c219042e2a1286cc58721b149ae1b28cae8dbb1edc36e831ea4d31c9430286fea36f46dc6595267808a498607280aaa4b316fc2dc8d0aa4a71c8c2ca50df86da437a922c6f90dde4912502c39d07362812928c4c50bad49268d3872a9507086454152458492190a911c433085a10848ba4d078b7e341a30ac8710f6e1fcc18f92230c2948ce1a98c34a4631c8c37f522d86c22e0a911c3e70226147a275c4eb1079486e44e8ddf9bbe20ca909c4ef1a09482610c8b64a3ff15c41f78502a3ef13c46c251f587e220e28f8c095034147be07180aaa1631c1485851d38b52474a8f3c6f10c8547961ad8b54937b03ac4de51b1a36220ca8f0c57d19e1477e39283489b0b1c146c24fb58e0a3ed43c350bba1760c7a7dac7cf1f69477626c85f4a3b31c848dc51d389b217c28e2c4d90da1470e3928ddca37b193444e501d8de21cc2238c3f10e0a1e1c438901d0f9a1fcc238829d1f0925561f08954a373198c39847938e7602543c981a0a36f0d3c62551b58c1e469c41e51b18f9e142a8d4c83920b1413e1b3904ea3370d54514516789de1dba8b1c7230c7145762dd9234a2ab16e497551518bf64b8a8a7cc9514ea05e468f514d895213a28a5c71d0c8545263918642a28f021c8ce85190a36) (q (ReplayFast.packedGroup 6 0x840098029270e0fea3bcc20b0ef13ff674a8ffd084a4002a3cd29708c551d63a2847f28f9221ea3a9479110e11fc39e85a7039e14542f984ad0e1651f6644947b81e61392443c5a71caa064ca3a818f0e16221c2318744a8eb39546ed94749f87107c7e15479839e169c2fb85150b0a3954a3a511b8026446aa3bc68907f53a367ec8fdd083e3a32a3ac199032651ca1c3c307070d12f625e8744a8e705b46ec94691d193a4e1478e92a8e311941fd546f82ce37627ddcfbb02b23a326ecc1cf1b9a376288dc02907f539560758e54a2134424334911aa2270ccc889546d81da01d2166c68b2789081610282cd049951ae07582c705fd51a60838148a3f300fc8fc5467845e019ca32c30d00960c92a30c0f304d24a8aa2fc4a70936175aa2ec04f04694c163229305126e2d9280ed01d23f5516e301840d0c7d419e277856120ce1412a2cc647281b1c0c92086d525c54c163268b6294e304b491c4a6f8dfa1bc42a94a6b8e1a5032527c7390d12249a516c69721563722046c4c707da1adc046860e8f130cbc982878906ed22862c1872a9093293c4f7945d28b6286c4508a6b041e09c4178826314de3eb4538884928ca517a424c6470e2244dc85a884b109220b40c386110ea217e4197863b0e4a28b29acc24706852286535822714060bc453782cb28b21a5445088c726b20bbc53686ad01a1516ea30945aa8cb1a5434b8a6d048e1c94a31c6010c7551867d689eea8bb27bc7d68a7128ba286c69c945f86c228b2a2ecfad28b70db453846418c821caaa2cc64d1f5a29c2a2bc6970e220f1c1d0925b160d153e8f1854ea8ab013c9fb5453904621f42eb86b50e9d51460e983931c8d513e0fe824ca89720043f24c858d1a3212a24c35306ca24aaa22c353126926a64d4813e9bcb26a46f25381899a31226f2cde5027e16526f2c9a9027e4e044d480cd0b9a231c02e8de50ad2057c846538192160db44d8524386da4e026fcc4430cf9159e182838f070d14ae295836d289514ae4639445121603342e685bb1bf2231ca22890b0b7603342e6944b0ace017c02e805b0a563c242128879074251241a188f68a571c3c02e805b0e4a23dc921852b1d7a109447b944910f1490ea2492430666314aa25d445118e512c490890b0b7604fa889c3312225513620c91809353231c2dd85b91351512ea2280cd0b9a231ca2589b10b761c94065805f00ba252ca2483bb11f1512e463813f0e420d4c2dd8934a893017c02e905786620cbc82b54458e4e1c7ca229447a5522482a22c72706da0d8447b54438e4e360a4e3c5b510f124ee02f805d12231bec37683488dc30c0c37048c7918e271c1b0836d127650fc48854418cc236b2463d4411f5a231aa20d44106ba24eaa20c375138e37d41b48910a87f1c946c1419b8732066aa1ac71f286950263439408829f02a40a7512f8e0e44ba6b6c0ff0291122e0158d6c827b015409e448989161d0c2445305865e07ca961cd7725864c12a1ec7030ec550ee17482db01a150e608d876ea86f01342a28132a86b162439a44cf8e26133aa19c5e3244950c611391fa8b4705e42d1542f86220c92a16c20f0c2d50ae2b5924087870e5c1e1542987261d8a3c7c4f1023614143c78e22a84f0b2c6ba487990f220f2a12c2b505b60a5aa11c36d06ea2a52a10c0c3018a1ac2a0fc67f0ee6190aa01c0830102500aa0ec081010e123a909ce211e5e484c7ab541b828a383a9f1c1450691462e8ca918b084a3d52969d3d727c5458e20786a922c54ab64bf836512494a6e3928247253142de94d90b6a45b4b4c956922ca83349dc00146338c661bfaa0bc1e3043d4b9e392863e987330e4973525988c2359a6aec1b9036a04046ae4d19862a493a676d25919da3462a0ac0c1019a138a9d4c4fb07c94c263939308a26b441c7ab8253226924ce49993a8a7db16ec91d493392664fb2a09c37528230d84553540f8dee1d12a03c1b9036a048ca03540d861a351a1c4c27d0711502e1c68b20a8131a8c33f480f8e46203aa03c083005950163b993fea80702fc9595401a49e06d29fbc08727ed01b61d3806ca7ff18f49d9876aa5cb4ecc97253fd858a0a3a17bd3e505920bda0ffc1ff05294fee1ae83691729396e72d816902aa3aea9fcc0691e5d4a1694281b4a7ef0f540164b4b87360e3c5a542cf859e0a5a9fad3d900054fce1f0845ca7e3147c9f7c6fd064930e62be8c38a7db0db41ba8a90a7d716ec5f1538982b2423a46ec30d11b920a64148342a427105c79d4cefa712484c67753c98e4a4f5c37f4c25a7923092337c7ad0cdd4f561e993dc954b4f545528aa6a7d30d249f3c10b0dfd4f9606183b6a7c71c9c40753e1824600b29eec30f062200b29ebc31327ad150e2a185390dfd33d62c18cf4a7b716e45b953d7862a00b29eac3a707522aea612cc6707523092682c4c50bb933b62dd8d0499cb33946764cf58af215fc67a53b9898a1102650cca1277113f639384fd062a1bfa9e8c5af233a00b4092851aa79f395c1b393ce9bc302a46f052e7a5ce30fa9e7ce59195215c46594e598aee3962676cce70b7e33b29d4d3a912660da456f53cda79a0d641b78ab8a79b30941ae8adea797316c1d48c16a7930e9c1d28c1298bf317c2df8c5ca78f4adc546835915214f0639093c0a78b16ac49353c38206041437f53c1862a) (ReplayFast.packedGroup 6 0x48605f8d30811f3d9c3068f6e80f3354475740779df619a4786400d818e003403b8725077501de322807700f2003406383bb048e04f203cc0c9018e048203bc08f00ee04ec00683a100f219140e186f90ab21cc43008087137e27644d985270a5e14b47a38447132a372c4e4841d106d070e322863f001a031c1dd82470e62060678989d2827b191439880f993a6235c32589dc8127009400883fc80ef01dc047c09300f2032401280110c8a172c2e7808f0e4603dc07c85e307fa384207cc9d3027a03e207bc4f50b0a1552049c0c9004a004432280930a8e14f42e5808f13a626fc07b813d1f9a03e209ecdcb28fd03e64d389d300f2009400883ff132a0fc42108f2e81ef1d0c2d485a702a23b344ec40938192173a03bc087010a020c32280771d923c547578f1b0b3a04f203bc0870102020c3228093027a01dc7418e750b3a3a2203bc00d00f2021c010808301ee3b3c7a384a3038e051c06480c7010e01dc322832b0e4a0cf431e87d91e06096415c823d01b234ca07bc645001a04f403c802101ee111c07c814b0e4a0cf497386010e62276207cc0f9027b00840a387250e6226fa07cc3cd093a00840418523027a101a07bc07901f2003403c8021010603dc09ec7e10ec204f40a340f7879a127401080f6827b0cac19e823f1d8e167478440f9879a1274010844d0fde4b1407bcc45080d024e03c80870102009400880831d4e39cc75e8eb70b3a128c0e383cd012611343f787f1258a4a4420380f70a4a105c7458ebb10f63aca049c0871d6e020473980250022119423583fb1d650036952800c811f03242e594350b9d00de0e180f9079a1274296859d039620446bc87db253e07ec0c28181089a0a04141808f012604f2006c07900b2031c043808100ee021401180830c8a0d3c4b39483129a36341d48eb11cfa3c8c7658f0f01f20ccc1e68efd049a093c1318eeb006e07d414e800d0f360872a41c64513a61c94a418f12869f274c00880850046020c18b834f0e4a520c4b388d70466085c7758ec507023ba21a7c31713a60044011894d069e25fca42896711ae08cc1d482171dd552161718006a907091c31f86fb06895206a3f89d29e27194446b4ecd934e274c0438025002226541ff83f1088e3caa03cd2a501063b347898079290226fa449c893129952060638967076e05e46e188aa9e27020c76680851e263c841c08966a8ff19244ee40798192172c0418ecd010e01e44df4edb82b63b6aa3ec68f124d51d6924889aa8e7124424683e708860fe2a38c0e501590236324808ca84f0e7c3b154098c861dac33e4b7596ea2f5a99bc2eb000d4bbe0b480751ad12dd61f88bc8950b2a6c5f682151659084e5428b7504262c3a23cc6cf0cc9039e23c80e709521392969c1e30be547a667c85711a4547862bb91e094c7298c08e8a22a0334064368438b860a09f41c551bd8cca4eca8d4c5ad149d1eae38587aaa20b190c16983370dfd43fe29d876a85a70b4c10350fd8e160d249f488e50291258638189609be30e446f84959802a256284dd2d30059406625d9426a0230974800d3370c2d01561f5864d2351014e029805500b23ad27fec1c303763aa27f0cfe121fe126c87e4fe1892e129488241dd8baa07727ecc74303693f462dc8e0498a71c5c62987529f774fd41ea80029f4b46f42bb92489f2b376c2d385851f1f013428c438587520c1c1c24f378976060a752c60128113a6e2d7851e90db13644364e998d460a12749c19903223e3a121c7230486516c0164e91837e037c9da4e8d85a20a5a6ecc38118f935162d6852094cb198c39b4a3d8be203c42f949858b161cd24b0c64723d1221e443819703223e92443cf950332426a2e8c5d11ee110162028f688fb328f435847979fae064c7f345d19fd2064c7ec44059fa2064c7f043ab87562c643248b1c8757195c3288d2c84f7274c47a82191249027606880230499000672a80010a2a02740bf418385ae1ac20bfc15b02da05c475d415d8e162d8207dc0270261035e01283fa813b073c0008e550b4e14542fb809d0b4e14542fb85f3095a1c2ca3a409d88ea000c4c28d66812f082c147400182ce000203ccf3d0b3a3cda000c16d0b4e39544438ddb039e00042fb85f50ba201e404b8e8a80f33a744b08e99092e016406b8079077a51a499d8e8d004e004c01480f5037607743cb8795253e4bbc3ec817f01f651c404e40fb856e0a6413d8e92812f395409d8dd8800339546ed800102ea51ca000cddb1cee3954000816d1d3100061de80d7110e174472a8ddb1f7606ec0ee879725de07ec94f83ab074205b400085e31d4a0572000cd451d4211d42518e9b079a167422981810306000407d820d012d0eae1de80d7110e174472a8ddb1f7606ec0ee8797253e0eac2028e910bc6057421181591f91057674f815d1d15101620280f9030211d480085e314ca3a7c2108ea294cb108c2129016880b3a2c2128fca875701641de80d7110e174472a8ddb1f7606ec0ee8797253e1e5473b8089282e01e47528e9108ea3ff48008a65030610141d587d8a00340042128ea10b3a3a6a800d0190b3a4042752cddb0b4e178c28d84f902913a4644385d11caa3a440b68ea09d2301641de80d7037607743ca807909461f640b68e95057e0b0c74886231d493eee0e78fbb078e01740a681490762)))) (q (q (ReplayFast.packedGroup 6 0xae498f8f6a929f098430e8f7a908f211c6a5492d9f5a165248ec1bd03763d847b1890f8a7a51a2482c2751cd9240e3b4881c91ff107c2098e710ed23dba47cc41f1ce1207620b8f6e8017015c9da881d01fa002c229407d80fa38723d3c8ff1ed6386c3d287a711f21a8247fc4b700b6356c0748f65037a49bc7b048f98cce19a4474d1fd1ee5238621b8e7091bf057c7b048d9829a051c29e80131eee106c2118f75236639c2451c16f04a23d9a44fc74d1ed9225e00686b51eea0b241bf454b8a9622563a68f78806700cc2ac461f8c3e36ba2cdc68d0b35223e4478f2f083e45f2447c41308323d32445d1fb247221ee02581328fe31fc41b68365193d1fc65d5837317911fbe3e18391072e2e5a29fc53f183e0ea4630453f874e0e9460645378a7e14dc37f406d80da2ce41d48b448fc31f84770815f20791f860b98dba8fb74f5c40f47d78e4e154a3e2c7c513fe04744fc47c58232046c59347c3872a0e6c1c78b448f5f05b40af903488d71ebc807846b1ee91ebe23684671ee51b8e37186e906911e6e02192a283ab0e640ea466f8d46518a32ac65521e20984773465584ba097c785464fa0ae23e224fc3ed093d183630681db03a6279a306cad703a227ba2e8cdcd28de3742293c41f08263cca238c3ef171d101e214918487ff13d4918421d825a08720c0c0c7017e060413b43858cde23fc1c888d8843b16bc95c4019810e0214518400d801a193400680190ca6273a049c4f10236141200cc08507fe006475289ba80330e14203800d012600442938081004600640128385280e16ac1ff85d1010606c409681130e020a6410e8471072e1e1c3e787d71b822682238c0851d4a25e21ffc0930022149c0408023003200941c294070b62020c0d8812d022600341ff860d05320e4410e837312e225ac4b6847112e918361c28407801a0dcc32787c287ff004401283ff010e02144a9895712a225742bd84f107e23e1422391431b0a083c14d860d11bd0e162938d4f012508760088023080e0bc41188d388127024c3d787d7043a193c3e18385113e22544518897114a09f41c884472051193e00682eb0fde22e43278974870b0e1400687010ebe1f243e1865505e225e44b8896b12ea36cc4a746558caa1f144db895d0f36272a3e2c00d0c9e23144688db311691f0e00688ed11c2193c17888ac843b149c04987af0fae0034380808701061f843f787c5043a4c1447788e90fb6237a10ec21d010a020c4c389510f8605e40e89096843b02040418095043a1fc44b281d102f23e2a10ec081010a08740e88fa08fe302540438081088e07447d447c5913e22544518897114a222c1c685fb088e09f43e247ef810202143478d9a8fc3003432a87e11146193c44447e18a4e003404380830fc2193c46288d10fb622d23f0c087010626dc4ae89cb0fb705e40e88447213d1e6e13e879a8fb302040428d9a8faf021475247af81261ebc2938021002202140988ea503e11f0e4a8827d131d1e6e0438081010a020c04a8fb31f22111c0bc896483e3243c44789051236111c0f840938d1a021c040879b091a12242d68092870b0e641cf8393129e0e1446f479b801a372c3cd8583097e1c0432688a328a225723cdc00d0c9a270a2e8c0851d4a27120f8c0870102020c0f885d1213e06647cc45d1810e020404181f11fb5149e2e88527001a1e6c3d7c36d00191e6e48e8647122519be1c7839b11bd1956006898d0c9e22ea2e8c527001a17442e3460d8102021464045d18a4e003417885d10c9e0db448945d186da22c22e3c37306da240a293c527001a171c32689748b8f0dcc0064547871a1f5a293c407061a101c1c28d39004200441e28d7b105111363b68e22870b003417582e30709101e0068007290a0bac1c2c385119a19544e743859b3a0032185c37312590a060a48346801b4a9400689be81f3101c4b3400da54a0a04455800d1392259c1c2840701f223d400383912472044c096830a81f34a9417182eb01f1101e4e480bf0102020c4bf81ef28060e340d885af02260c2e4d3870506150e1695282811156353c95281cf124a4a940068967071e1c1c4e485b924690a06952800d1392032405f8083031e074c0f485cb0b72428c0bc89668303089c17e400d801a03240128645030250d42084181a902372c4ca818111ea021475289d9010e02041408dc3115602544df84471f6609f44b34281a90225fc0c088f51b9626540428ea513b2031c04389bf088e259c1db83a504fa44ea0c0d48105ce06020e5c68b02a1018e34891ae801b191449b840705020034031864512ce11344a683850a4a50c400388f5039625fc1d1852f13b209f4293452f810e02144ce4527810a109489c45258de21bec31c43858c8a00340318281080e11341c289d305ce51fa1c2c94d12ce031c05f800711ea25fc17e83910d2a021475289d904fa0e143e19100889b259c1868247286218f4973827711ea1a542fc8601041e27646f8827d0cde1eba203c281089a0b9c203800d0502018c00880230c8a091c11a8276889b4a94a404407a54a224a1d9c645084a38fa140d2a505010d3e6eb8fce853b3e7484981971fbd0a0e064858b0b0e171a140c00d04c2235a10ec95704fa26ea0fdc1971f3d07d670385d0801b048400641cb818e001c1d941c38de23e6a09ecc2b0e61) (q (ReplayFast.packedGroup 6 0x2e01080710016196c7b2400b81ea3df408881071ec606ec02c8f6900ae041c7b1807b0082008400d807101a2034c913879f01fa3dc40a18f7301ea3df406d800b1eda042c08480291ae235bc03e8f6b26de199c33d86a10dfe225c3128f7a81fb03d47be80db0042006c03880d101a6002c7b680591ed2041c7b1807b008212940e28f65037603f20a1c00b1eda050c0a283ba828703d47be84a101b6008400d807101a2034c0058f6d00b23da40838f630082050c15f40f59ade35c4084810b00163db411e80f51ee60a1c0c28f7081eb19d407a86fe847b01c40858109005235c46b782871ee206140e3d36f1ee5061606d8021003601c406880d300163db402c8f69020e3d8c020849d02863de40c281bb1eca071647f8d5e830b01ec11e832b11b1050e03d81c701fb08f419583ba81b7008403880591ed225ac06d40f5867e0eea038c0591ed2061403840db84ae39c2038c0591ed2036c0388f6b0926015c0838f6300f601040a18f71096e12c425c8f791ee63df40e3859d0cd24ed407e80f4828707147ba80130285071606d80711ed6124c02c8f69020e3d8c02084ad1ef2071c03e40db80163db402c80dd06823dd40e28e7101b63d941e292f90f463dda0e2c0dd1eea12ac482863c830b095c4518e7080e3041c7b18071038e06ec7bc8f65096e12b43b08f7080e3004c03884b109523dc47ba8143818a0612038c1071ec601ec020849300b23da402b93b501fa01c40138143052d061620f898682873dcc7be849300f6010402b93b501fa489c3cf866701ea16747bc84b7095a3dc47ba83cd0d42131c22740f5892600a4009845308a20f2c23283fb1edd01c62498027097212ec25a8f711ef23dcc2ce83cd04bd002e02c8f6900ae041c7b1807b008203d401381c500e20d0422492910016124c25c84bb096a4ed47b88f791ee603f42ce8185079a0e040a18452801701c41a081071ec6071402c8f6900f6042c08480410042009c6b88d6f050e187c7b88f7b04b6126c7b58297092e199c33c8f791ee6128c2ce800a89370714020802903ee0e0403e8e1b093a1e747b992db26de199c145425b84b625ac7384497852e19dc37f854d0b9d11260388341020e3d8c0e280591ed2015c03d810b021201046b88d6f0892129c24b849a894f04240858071020e3d8c0e2807b008201647b4805706821124010801b094e3de40c48f74894f35c46b784a309370a1c7b843418036008406980dd01a212bc7ba4071803600847be807101a603743c180d08287199c14b8f6a80e301c43918725029901c67be81071ec6071402c8f6900ae042c08480410052009c6b88d6f0dfe180414b8f6b03ee0e04038828b0cd23dcc8f18894822304240838029094e126c2528f791eea3dc4088877680e301ec02092db265e129425088e91ee101660838f6300f6042c08480411ae235bc0a1832b06820cf437f8f6d038a18cc7b88059048e18b43008f7d203e12947b5838111c2489c0388785077a0efc7308f6491c3407c7b580130036008406980dd01a24a8c7ba84a91ce23dcc4a7866915911e0e7ba84ad112918ce0a18109021635c46b783410c5e1bfa0a1c10b021235c46b781431ee20ae631786370dfd050e0858109004e050c126425f92da114a0a1cd6f1ae218b412f81431ce1097e2018782828735bc6b8814d0e461bfc30e8978808335c46b782b900823df40a18f610212042c31640418d2a18cc15c82b7004e097c126878304d6010212fc2c31eda097c15c414382be050a319c2b911c218cc15c82c30c6a3df2470c2b9056e0084013824d0c523dec1bf826911c23dd2020cf7b1ce201044abc4371ee918ce7b6825f867a3d844ab815f04bd18b63168632857f173c7bc42b99ed20ae47b582bf1eda0b047be82b7004e35c46b783bb24ea0a5c18a8f650cee4fa419f895292a30b047be84af12a126de077846a82f712e4165896b002200340bd8f7a9343106c7b8490581e62752481c2cb26391e8e05b81731ce11e0e13a82690c791dd615b896a84ab09540b78f6681bb037406f825e8287050c738433b8d8e13a215ec20b052d097e7b280b71ce108162d3851e811f129425384a11ee23de487f8f728083003412f8f6b056e19141bf8f7100821094738404184d20814020808e84bf0af47be80f3095e4f4a047c1431ec1010613492551ef60ceca3080411ece023c193825f153a36b41b68b188d6b0934013814a8cb703bc680446b82da3d920e4c41d1ef5050e05b815b1ec902de05b8f6908d6196c7bb81c91ee2474400b92930a823d8419981428cb724147bd8769085a3dba235c769120a3dec7b7846b085a3dda235cf7d08d63dbc4828f7b1ed239b412780e9031a3d9c047823b082e10a43d28f711eea1e8c25585ef0cb6138c3948e3888d73dbc4828f7b0d661ad47ba842d1eee17bc3ba846a8ec323fc7ba446b882e3dc20f9c4291edd050e3b48e531ede3dec0a18f6d078a4be42148f7482871da40b78e531ef6023c7b780eb02760e840e48f710286474403a8523002e09a43b58777068612242358c2e8393394c4818f7a8287394c7bd816f1ece097c075814300ea1e0c134876103e63da20a1c14303923d8c07a924e933b005c9494987a39e39c24bcc4251ef525c608493e692db199c14b496b80b603ac0684957867a254e0ad8f6092a3) (ReplayFast.packedGroup 6 0x6765ef8bf50e061a3c5f3819d176e49e48a288e9874a2e920cecbdf17ce13cc3468bc5039e1a3c59885b503c6287c1cf8095033a05e45d241c983924612470cb3107222e9246fca3d09ca17c21b1c363209e2a7c1b88bb6867712bc19d41bf838206fc43c48d9873e02548d182a291471c2438f93f30dfd227e34b90ab1135225e6f486b6912b15fc2bc856d19cd21d62d685188d431454350481d8aaa03fc9a84545809a14542a28136875f0c141c7831e874705e41c981d10746388c1d78386902f4e9c8fd48118b161cda3f1c1eb0ba11f8622388170cd9168e2df85a28fab0c1c42b47a78ae20fbc88547a58e0e15d408e87a50e0e4da23d2c6df0edd1e8e06e863a8f3f2f7c5db8ba50f3b0e949a044a18b5e06e224ec4a109391e6e98881b48f0b0fbc1f68cc88f07496c3aa47618ec24a123bac2d7076d1d862d593168d831b043a247498a7a05322dec5650b6e48ea260c57d098216f427546a78d4e27f41c689fa8d4f0e5c1c88a3489670e7c1c98b52867f12cc19f46a580c24f52234cf2d08d23caa33bc93920e9195632a867715cd1a8602690f507f91a766ab84108cf7005401381328cf3030c0f341599dda43040ac90468cef0fac53446758252048c760465b809a2c2a32ac3ef14d118ce38e928f262918b69b784888b3b0414886459b8d16249a2a6c30d14d64de2226c3930899152e0718045015914ee188814a894f190c31f86950c8a3192252d0b7236d0b1606782cb058a3582251c6870d160bf2250c2590ca9127632a825704a23bda0bdc17b0c9a492224dc02b051e0a541688e6a892f1a3c2cd446b804e004c11844658d1a4682229c4f509ee4a6a228c73910e9113e35386a488930fd472643cda8ca34e21e5c30d23f6207c116814500590e2e301840d0c710d061868d3924720d140258d7a867f0f549b742bf8b4e17da15bc3c30faa1ae2150c4c71b550a2e01480170261097e12f811b023a288212fca6102322f5212dc11b023a286212aca7702322ffa11fcb0506d22f8a11dc23b1f8e05a475c423b82aa057c74e41f79a06345a0f9c1f3207e057c77141f382da056c75e4153a1223d740a9901a83af3d547ac874d1e4d0726447842b1e75071e347869109c9071629d84b70b9905fe0bf87e083770c141ce8219071609f41508197063d06be34a8d5483130f9ca16418587222e820bdc64d0c2d050e116812f064d041e016919d07e63a6a07ec6911bc1037637d86ed068902ee8fd8329020601140d780ad0b5a04ca05bce5b02c605cc7ad407d85961b1c17e407ba3fa1222037c6890509002e005806f136e39c2005c07b1eea002c03e407b80fa01ec7bd806f1ce21b3c255814280fb01ec7bd806f1ce23dc403e80b70d9e02ec23540d389ca04448e440bb80de39c421184e90bde3dda05bc0b71ee101f67b8807b1ef601bc73880cf01ba01f469a80ba80fb01ec0378e7108d6033c06680c9078a3db40698f7d00fa3dd40c4889481eb519c69b40dd819e03340648f7b00de39c4127827104d63d9c7b480d31efa08ec3d287e3083e3dd40c484a91ef23dcc4088d77020e3d82069c06f1ce2061405dc41f1ee9002e0378e71086a3ddc46f800b136902de03e8f74811f1b1416582fe80fb01bc47c407b80f601bc738806101e901ee006806f00f603f4068407b801a01bc73880cf084a3dc41bf895680df071c037817b1ef901be03d8f751ca63dec037825b1ee101ee0378f711ca60722037c07b1ca63dec03780c509563dd43cd81f280df01bc7298f7b001a03ac9e982551ed101be7298f7b001a01bc7b480eb27a501be0378f79113e394c7bd800d059225aa037ce531ef600343ba80b71eca01bc05d81bf03763db47b188970f4d01be7298f7b001a1dd402d80eb1bfa25ac7b582c91eda0cbc0378e1b0f3a4b6c0fb80b71eca0e94145869d03ae01f2037c00b00dd01ee7298f7b001a02dc7b2805b01d6023c06e8f7500e23df403d84ab06fe0b2416f84e91eda1d347bc85e3038901ee12782691ed2394c7bd800d00b603ac05b8f65001601ec6fe896b1ed60b247b6832f077e01be03780d280f73dc4127826f1ece09a47b48e531ef6003402d808f01ba3dd40388f7d04761e943f1800b095212b47b98f791aee2044291807a811f09a47b48e531ef6016c047895105823dd47be817b047d023e7298f7b001a016c0478f7d00e205ec11f8f74811f394c7bd800d011e25ac24982691ed2015c1378f67049e02dc7b2823b2602097c96381c11ef212b448e84b71eea26847bb425f8d2a01fc7b984b10c79023e1348f69049e02dc7b282b705960b241628f7d1eda3dac0df807d011e07120e3c1c71eea3dc47298f7b04b71d2440e41c7816e3d944a980b71ca63dec0e3823f883a3dc211ec0eb00e9071e7b2800b029215040e2c1711eed06167bd86c3095e03cc4828e71028713a40b98f770bde11aa088c4e50b5213a2083c00b188903f673880f51ce20b2c7be82c91eda237c005854b029103d62128f7081b70b241e2921681a7493c7b1407b82923d82038c0f31205016633c8e8c80830f142e8400b808239c405b8f650016254a020c8df0017002c02082cb1ef9010600582c9058a0b1c7b68f6b1ed201043ce832f047d01060838f6300160b247b682c51ed60e041638f6903ee033c020802925b60a2c3338669038d))) (q (ReplayFast.packedGroup 6 0x162c5e98069092e067435e449782162ff42c48bdf0e2e01545fd85ab022e16d42638bc50a0e20343ee88830ea60e8424b878b176d125e0858bfd0b162f4c382858917be1c241de849709861d8a283c10b17fa16245ef87170b162f4c277855b022e16d429885330826141c3a983a10f1623a45db450782162ff42c48bdf0b162f4c277855b10fa20040aa85068ea3042c7d68bfc8bbf042c5fe81e3176e177c390880a8bbf045c2f285de8d771c143b7469b8e0a361a2efc10b244a2ff22d0c09117bd15862b085a1029a042c91b8bfc8b4316ac08b85e5121e4cec07f81b28ac3042c5fe856117a6169c2c59237261e30a428d4561829a2f7c2778a1f02162ff491b855b1c1a0d8a085c1170b6a1c04085891d0b42158434d45a18216247450f81cf0e02045c2da8be70d3613c45e98ba51bb6044c226410b8216160c2d0410b86e62edc48d8917022e042c2e087010b6a177c34dca1f17ce2e9470684ba8bbf045c48d891706e62edc08585c106c22e442768561028a2f9c2788bd31efe3e54098456197be13cc5f3410b86e62edc388811700aa2fec2ad85df0b4204ec29e933b17be158407f810b0d362f4c28f86db07ce4af4862885d11ce2fd234dc55b0b4204ec38881170b6a01545fd85330fba219486245a180aa2fec3298375153e0d845c881170b6a16822e0c5ab18fe1e2a2b0c56109de045c2da8dd318a5168643c83a126b112ee0bc92fc86131a443d542118b5648520abc4bb0d61045e08b805517f608440ab855b06122ff4268d30b1079084602a83090421130e8e49278892f1c1494a8ba517ce0e948a243c38ea2481c35d43638e0a50e2184c1570b162f4c2ad8117061201545fd82f3109a1f9c10d419d909a1f9c0ce430980aa2fec17981170d790bce32b8fad153d086e7d68a9f00d206760ce844082af045c10d8bb7056e287c1798bfd02ae169c2d48bd3026a046c2bc90131f5a2a7c1b183f717ea03b41f793f882af086c5db82f317fa48dc15b8a1f02ae2f4c09a811b01220c221b1ca9f00ea01a474f430997222f7c0a681410ac63f220abc2f317fa48dc5c88be702ae2f7c0a681410b7e15b4846415782ae4d32179c21b176e0adc17985830b410bce02a934904210ade2d592d284370dcc5fe8359244a1c845c84211a57a2ff20abc4f52375045e25f811717a6169c2f885f50b162ff448e811717a61c2c2d3805517f612fc2f884c7178a055c2ad858b17fa194c2c28bdf0e2e49020abc157143e0e7c3a286911661045e25f805517f6045c2f885a9098e2f1208bc4bf00aa2fec2ad88ff178a16a42fa811717be16245fe8711218a21744008363023636fc5f341178b52156c382805509de045c50f811b0a0a200c24b8b310d22253c1848bfc822f13bc38b84bf0b5217d40e7855b00aa2fec48a891903c62edc1b98bfd0e12130c26882f316622fd41f78649174a0e941e182b70fa61f4434d882d1002061c30b860f0a0e1d4c10d82110bfa045c2e0928c85e71a4470191af0ed20bcc3ad48ff80aa131c5fd4363923a287a184cbfb0236194c833419d87de2fd202acba511fe2edc0ce805517fa2e94184858b0e5d0c2650f805517fa0d8c5e28bd3026a046c1f585790a161ffc90c830917be16241fb90068613287c27785a317cd067602a8bfd06c62f140ce85ab03c6221417885f3097e2a7c2ad85890b1601a45ef8bd307d60c2440287bf088219445fa4951a3b2202a47fc38d06c62f141b98bfd0cba1c743979435130a156c5ef8bd309de480a1b1c8ff06c62ff247fc19d09b216a434688ff176e22144a7c157124d23fe40591d911f30dbc54f480b86b22e421b1d05d00ab01542d385a917a62f142bb836280ab160c02a865911f1015602a85a18e0220f44098e0d10e101560ce81e317ea17cc326855b00a9137e380905a80ab20f443187bf09be06740f1888517ea0b7c25f8bc507da01542208bd3000a057226fc68d0d1e2fd45e28b3109be23fc40582f317bd137e5fa8743033a1684380881309be287c2f9891d83c64172450cbf50b431c4432688a089bf1a3c5988497873e21c20abca1f252e055c5d2817917cd0bce2df8be685bf16a48ee419d85be13645e2819d17a60bcc90e8bfd06c701545fa419d833a4eb416f419d8e160bcc16f85e309be067427a8f95239e1ccc5b042f3a43a160c5fe42df833a0b7c368865f153e48741ba8bfc85bf48745fe819d0b6a245c48d869509760d8c16f855b18ca191417991da86c712ec34a85ab243a2ff438085b5122e246c702887d242240943b142df8d2a48745fe819d0b6a245c48d85f7203219141b18bdf05be2f4c2bb8c6486c717dc48d8917033a40643228695243a2ff42da836318c90b7e48d89170b4e17dc90e85c51aea484416f4363a43a15ac5fe42f3a4220bcc1b142df85be0d8a0cec5b5033a125c2d0921d17f916863478b310d1a2f145fa880b0b41240e1ba88f985e22a7a405c55b17be1c5c1f6864d02f620f463291b5042a216c34a86db153e202c29985310282197c20190f7172116863a186cd0bed125e0ce8bf50e061a3c598868d178a1d0c1f688f917fa23fc2fb84bf09be168450f849712062f4c482c57700a9240e98887a891ff156c2c2805517a523e63a194350b121b242fb419d8d1e16d448b891b033a17149088bb724f223a4974809117f9) (q (ReplayFast.packedGroup 6 0x387c2938f3e953f16bc290466d8cda1ada542c0c5015d0d3e8b991690cd244fa109c213150906660cc834e832306440cb81931fd9064600581911f5529de3248c96853b461c69586491a5d066614e819903223e32536c70b0abe3992535c7b31be10eae1d5864d1e96196458b4407882e101a453d183231a104c8c9426584ca4c82452c8a50d2e229a534c7270aaa383c37a86fd14bd298e381870519f129868ce851e94bf4c2484d43cf861a0d1a1b8c399072630041e78aba86af297c1ab8a2706be295a1abc35706e228ca52fc9e313ee0d6c4f3493987c229aa33bc9390cee3e0c2369084947f1a5c8b84a3d97e60ebc6454a3587260e3c5114a3186e60db45dc4a1f997e0d945ff4a1986da2fda0decffd1d8606f47534a1182be055474a49fd9f7e05a475849fb844e0ca24eac0851f89272e36780f31a2a12bc069466d88ce19b24e2c38f13f526ee4dd85630af6310a4ddcc370ade30fa4dbcb4306a62cd24dad26f0361268692781b0930f03cc274476d8b52136424680e512d9066e3b6819a930b1bf427b84f926d616924bcc6f10df618ea4b6c48d1cba121a4abc0a90d2245023f0c4f302f21f8248bc91710b9254e1008232834f19340d340d78022035a4a8c4cd03a9243e1b9890e929f193456c493d8d5e0a123edc0c727ae1f6a48dc04f10bd0de648d8378923b0884114802c92370e9448d47db8e4e49f43ed491b8752289a48cc4f50271245e4008dbe922b298c08d811917ad243e1b28ba8920f0d945f94903814e0fd49de48e991d2288c1b98a1091d30db41b28a5691cf23a447348ff91fe2b741b48bb891ff0dbc1b28aa091f318741a442f385e632c40e88a6c9013142c40483ae91d30dbc1b28a9c91cf2ed41b48ad891bb437c46e48e186da2fb246eccb906ca2fe215ec6f10dd21bdc37e82bc9143414c1c7839d14890426084814a911f28fc50d8a3f07262e82441c38f0ec521be3858c8490db194c3204867899a131c6694527883a149a1ffc70b07fd216610e92ba867703cc19d484d8e72166a1c5c72307151fbe14c87ee80fb03cc03e48378b5a4dd2413c08127bd09a6134946a904b1a3443642cd8e720b32409c20328b9202e391945a8a9706a42a547e78d0e3a623eec4f51f291f4e39c86eb0de618fc25c91fd0306000a3e8ce2d00061ce48fe448b804a122a3cfc31527d11d4638e90608da70b0496146b38e2e482a319c5af228d177e00988668bbb1c3446e45c78b8e4ab22edc58319d5158618992688a670f4c1ee851e8a63012c91745078052051a265c5a90bed1306025823488471bbc7cb41c98392223c211841b082a3cb20e4c1c9098210bc2138f38898345d421a8f28839307248bb44978256049476042f383a6076c52941a78e0221c492087f30daa216202ac57d24a2208c412882d102643a442c400580aa2ff4002905c821712fc35e4055800a2edc0d39025252a01544708bef02162fec939868f178a1eac5f3890717a5042e02a8bef099a1584179810b00aa2fbc08bc1170bad10fe08b85dc85e719245fa421b8b7620da0d3cbf50e061d8c0d38bd310fa01545f780050ef61e7a0d3cbf507de1c0c085875f1b0a1ec436d84ef0c1e2f7c3228df6822f21bc413410b8ada42b45ef400580aa2fbc0028bdf0aca045c5fd810b17fa01545f7800517be05962dd87172409042e0028bdf00aa2fbc2dd811717f6042c5e284cb0bae209c3b28165172236b432286bc82cb00145ef811717f601545f785bb02162f1426585d71f5a2a7c41287f5104620b490686db0a61042e0028bdf17ce13cc02a8bef0e2e16ec08b8bfb0e3a48942c784cd17ea069c41b870308860e842de8003087d0016260800517fa045c5fd8be70e22015485e400585e6086c50f810b0ef62f4c002853317e9001602a8bef022e2fec26687090b62141c3f28823088217740028165092e1002283c05517de1fa45fa410b978a141c5fe82f300aa2fbc08b8bfb0996176c2da810b0bae1b54411882d1f4e2fd22edcbc50a0e2ff402a8bef022e2fec2658be70b72138491591910b0e2f4a283c05517de045c5fd84cb0a0e21943f592df0bad141e08b85da887f1c2c2d6849684372f9c0c7805517de16e410d810b174a383436986d70975086e08b8bfb00aa2fbc10d8bfd0e22481210dc11717f601545f782f31f5a141c54f8825099a01a43f3843f0436100c86c8bd285e7045c1798bfa8bb72fec38890c48a0f01545f781d3022e44b45fd411797ea141c90e8bfd287a045a2d0c4c50985158602a92df17dd14ce1f383ef253a2f4a298cbf50ca23e9a283c2eb11c1130e7d383ed2661130602a857f17dd125e8e488e08217015408585230b91045e42e88a08217045c0858bdf092e37dc4818bfc892f2edc085849706e625445fe449791f22eda08bc10b0c8a1acc02a8bef122a246432e8bfd0afa20f443287eb10f2319416184eb0982176c49e8e9082172fd45ef8bfb0e46042c08b8bd284130f9c998411780aa2fbc902820917f9042e5fd805514be2fba02ac751092e2e440858bfd00aa045c6d69237012217942c58561026a394c2e8449782162ff42d085230ac22a7c02a8a1f02162ff408b85b51b6e05045e985a70b16488431989ab0a4106760448cb480ab042c5fe871d022e50cc02a8bfb0ea22a7c0858bfd0cae177c2d585f70ab6) (ReplayFast.packedGroup 6 0x56c76a416189060aec0b0832d03c61b8c267448382c20cb415d8fe3099e1c2c2d7874503c6006c007848328011c6e6a181b8865b033415d88af05e2261c267832d02c2017c02e805b06da0d8437183c5068623dc465812d04751b8e02e805b02fe268c28a8782899f0aec45782f1019a018402d84cf02c20cb415d81e300ba016c00d800f134605fc09b8593288637ec4b48361127d0cb60b082bb00ba016c19686e30e3604b4409859303c605fa38dc32d02c20aec02e805b016e268c0f185948dc70cb44d882bb115e0bc44ed81611fc60334060805d00b6006c0078de5288e24842d581e30f161b8c38d874502fe0e8409b85150e2e1e0c25f84e507861a2434b89d68f0725a4030805b189230dc209842b1db50cb615d88af05e2276c066806100be017400d800f065a511c4908343084624ec3938bc50e360e841e285550b6a04dc64585150b0a1e0c4b4898708523122196c16105760cb44d2881303c637ec4b483ef13a1204e15d88af05e20334030805b099f261c6ad432d82c20aec45782f1019a0e0c09689871325058615d88af05e2033402e805b0036003c19684cf1122276c0b08813026605fc2c288c7130e4e02454c57d28b1224645782bb099e0cb4a2182f1019a017402d801b001e0584099881302fe16144c383611ae1204e196801b001e133c0b0813309ea0304030805d03d21c8c01941618182017402d8325016e268c0b08d16899f003c00d81311122003c00d813106da0aec02f805d06c2268c45988f6865b133c454805d00be0aec007801b065a04c44d183c5068622bc1788c64899f23cc15d832d1bca003c00d81311346017402d80b70bd63f8c385874500be156c45488af05c6133c37c851f1026236c13b8be711a923ce02e800f00360cb4098805b0b2602da267c8a900ba017c15d800f00360cb409889a3078a0d0c02d80b70ab622bc17180cd0196018400f801d11e61bbc14789471ac24e7434a8d65099d251e46a89018ca64e62479c8a9065a017402f82bb001e006c09889a300b602dc6f285eb1fc61c2c3a2855b115e0bc406680cb00c2147c46d86b111aa43349cc48db803e003ca3b48d586da0012454c00f00360cb4098889192421c6e15d805f00ba268c1e2834325510cb6457806100be0cb4194832504e2070a196d43f065914a60af815b1dc90cb61968bb7115e0aec17182f106c2224446d8935128e15bc1cf92ec865b006c0078133115e0aec1718fe300c2017c02e88f3115226c44a5839f028235dc2b685a70f420cb41e285290e360cbc82a8c4520a11c6e294805d12ee3114835452980be017402d89011d590cb615d871b028222bc17880cd0182018402f805d00b605fc28a8c2b186e25cc27285e302da366c0f98ead1d6a35244eb89d10a520cb48d548af999223544578d7a91670f141a148af91660aec02f805d00b622bca2183430b2a334a459ccc911aa0aec02f805d00b622bc1b088b31a72510c1a183c502fe34c42d38592915f332445788d49b5f017402d80b6899f0d8426789349b3b3f8c6e387c72829366e7f18d878d12360e2d487a09af70d844594c3780c2017402d8e311c0230dc83f48af86da22ba4c9c8c71fc6017402d823b099a13144ed886f132535de060805d00b6379409681e917a535c64658c489adf509c42e4d5f8b6a2f126adcdfb1aa3165c0e449cd80c2016c4e6900d200a106474e4901865e2402664c37519920da4a1f89208fab13bc3ea4cc986ba33225efcbdf064d169609685a50dfa3a6a6a5c12d0b4a1bf428d4d319fc6003c00e8d310f4134d692583c69a67097412b90ee9a630abc1184d1780c2017471344bb872612ea675c68d0f41339e007801d04651b8e02f805d0dc5334e1e2817e99930dd44a54cb582660c9a645c06100be1a548a44c85827e16d42958de5237232065e28da498ff2ff415d800f003a0bac1184c6586c2251a622c05d0832107c0b48c2b0a2a37fc7e34c3788563ad2615c06100ba016c4b485ef1c012ff617882ba97f7078c0984bf58dfa3dfa5f7c12d1d352f9e322939897bf1bf428f4a9f825a2a7a5e2c06100be01742118820925704b49f78e9a916f1c148b342bb916e50fc15d469982be420215dc69905760dcc1ac894a916f1a64495924312411a6645b869892ef018402f805d12ed1a6649b82bb0cc21a624bec58b1bde379234cc3590d3125ee7f1801b001e4f140994977a2264192480c05f00ba016c77e83331d610aee15d89011257512445bc0cb00be01741db834285770aec45b943f06ba24aa4b9c06100ba016c7548419206d25a602e805b0ad71ebc759844b82b63b6215dc56b0196030417e89fb0ad6030406582fd08961a4415d444b92e615ac4bd80cd0182018402e805b003e003c4b484e507f60fb4263844b1c010aee7f187c7057525be2d385f08ad725f45e2856b12fa360c921456b92fa033402f805b003e1bb438787250e4624ac4b7835f0ad622dc32f92e504ee25cc351820f0c9a469c4bb4bd38b2a05fa5e2c361125525f64be871d1bba25f2024c04d009128165028b2f073e28725dcca09073a2cca5dbc7130e2a24d25dac3910726282a293c5271ea251348c44bab809e01925d2d10f04ae3c725d0c6fb0de21bdc37e863f263614925c8c2670c850b4633e868305a2025a598c0cf07752b9e1f6817a8a4f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29f66cd839b071e29f2629c6e50852174a32ccc530cb2345c1758d770e4a00343228d39079a11aca3389730c761aa44634da5861a34e4a338d709b3b3a9433782eb0ee5366e547839114f12a0e5418a989af703142e54d778c9a017e394837500bd28ee1cc8a3a9aeb1c2c460894699cb3394702448b802e122a6b8c3491acb0c340a480ff0649339e0978ce69ac716bc37c84970a35357e1cc86a68cb3345c1b986588bd31d0c2f486d09abb1be431785589ab71a348e24d318fba34c24a7cf8f0a35196632c894e9a931f742c28d3187f6246268dc6f90a924b9a68bcc5305e2346c12387251a2d346e32690de9a2f0c34686c2370689314e3268c528a6b13cc2df84ba8277100c09d85349a0b08dc9fa4c538ca6314c3938729001a19141d582471016091c6428a1892fb222c33d814512f9314e3298d0d0ade1c9439483ab048e0db45fb830d18a6346a673c12700590d8e277836298a716fc279834506920e8409d8c528f471c9416482cb0f4533261b98ad899170db45ee400f824a003a642c30d24724224642479f8f3e4ce2642c8f31a7130e672b83551871320643c88630b6a1d94085888498ff13ec4b84c659182032a624c9770a35311693281e8985713d46154c378b0a2462615cddb0b0a46ea608c39f287930261c8943c97fb1a347054bfb84fa4d0a427c697109d1d9e0bc8767265517060f18dc30b820ada5f3c5a912512f7e35686af01a1265e356899709620a125e2c51306492ede105829494d71c0c6d34a69809e2302530c219075d297e17782dd01a1276e27a897093af147c5ef84f909ee08b4112802c93ab0b6417280d093a3057c0aa8ea28c33188c30c90fc939b03140f3499f82c21a12233c67702be006e00d899f08ce11b474149b19eae057c84749af8a66070a4d4cc0904ed269672a82769347068c9554993825a4fba229c6f908a5262e4b582768ed31da46f9821e930b19ec193400f801e29824c0c00f13a925f60078a6892f7003c52f4531801e14c24bbc00f13092476007891c8fb7003c3ed4497801e125a2e0c00f0b810f2e00783ca8b3b003c2ce4973801e3b024b8c00f26f519d600786748a9b003c2a6444f801e113a4b4c00f1821211e00788469297003ca2a4071801e01c2083c00f020d251e00793c88487003c121409d801e027249fc00f287524ee00793f6926b003ca034931801e4f42490c00f27b9242e007938691ef003c9eb409f801e027a479c00f26d518ce00786328917003c24548cb801e35d2304c00f0c11231e007921081a3003c068402d801e00b2460c00f233922f680190090a5a3f02234c89b07ce11a2457c58f246d22463b586428f1b191c1f8878d0f05223634889268f1b1b5436b8ddf0c1d1e0e8fa902a8dc71804a0f46df8af60d8a1c3c5b1149d024e0bc80930f1a0e1a176c2ed1b9114ae91b93272471133e34880a9056911a6701814f01e64532176ca6b10690aee36f820c836f1bfc0b0c00f05d904fe007939e819b1a348e540cb87e621d2060c00f02524f82030d0c50ca6358c6c7405f96320db454e405d9db2059c0ad8e971ada3aca02dc97102910076300868b0d0a1dcc8a5401b88d239fa007c00f0576058400e8061003637d419488170b1631b400fd24b0f15006e03081610036003c00f805b0b16179409b89a280b7018415d805d00b6006c00780b717f605fa00fc061003e003c00d82bb00be0adc0988dae80bf0584390801d00be016c39682771b49007e03081610036003c912858b026e268c007806102c2006c2c581370576007c0f185ef111a0ff44e6406182c20aec03080cb1bea03041dd83c681830584030801d23f604fc2da8d17102e0ca40608e150b1e24ac0f4406182c214ac3988161019a030400f801b001e018433184e91bca37bc09b83fd11ed01860b0813f0b6a32046f2401d82c206dc3c1801d012224d41ae8fad118100764658783036e22440b0806100ba006c00788c7027e16d426786450dc637ec457871f0ab2345c2768325022604cc4798c37003a260445e850502b6242a45ec16112620d747d688bc92172244107880510021ec441186171a0a262a00ec8cb003606dc3c186e3001e058409f85b5099e22bc68b832502661c247f1801d00c609c411848f382c23f8c06680c109d249cca0a46e3899e231c0b080c100ba016c6f78d9d126a0d7437188c103d2198c09689af11b7133411d44cf82c2030484e87311b3a1bc42678324919706dc3c188cb02c202446f7800f003604dc6fd80cd0182321427488f691975114485478382c248dc6fa897d0f06236c465478382c237d409f8d5f1bc906de0b081b7033d133e09688f2836f1e0c0b0858b099e36747f180c1124204b42d7892b064a1e84159810d036d248606088f383d21b8a267c7830a4605846f2897d099d1e0e3c18523115d1e0e63f88f302c237ec49087091fc60334060800f003a08c40698783186e0aec00d800f03c604cc0aa89cc92430584138873091ef27340aa8c3691e71c740b048db82c20aec7f1800f278a16ac0f18d5d1b52350a465c1611bf6003c00d81370e123f8c06680c1003a22344e68ce717fa034c11a48b388324482457c9a902c122460b088138ab6067a267c161244a1bc439b9237099e09c46d244cf82c20c941388d310e86169c4bd44839d7e05b4820432d9d5a) (q (ReplayFast.packedGroup 6 0xc34445403780fe00da3f7c26120211e26380928081eb09c407a4779a4f61de20eec1c103b91c5612887888ce3133c338814e8e274ebc053c583014e1fbc6508d39041e1c4c38a8dd3123223bc9d188ed0722257248cc2470e4a3214138880a91df23bc1c88964814f1c540538ca11ba624644c9936d06c22cf41c88c0c93272cec1c883611809246659f839106c2303a053c7ef0e2a029c096821d1d120c9437b82f10d261eaa486c12d043a3a247134901809a31b23f7cca10e2a029c1788a0912021dba3eacc29285e052a3b7c76f073e0e44521476f969e0e4c503471585c6029a370cf9314761f52053c583014d19060968e3a814f029c6508dd30dc22d6c3b786410e2a34e491c8b4d041e044c6e491a710661b5c6ca47159942029c3f787151942029c3708dd316b61dbc3208fa516991dbe538812d13261fbc74d871507ce51d45a646e1814e1a9c65046418c822d541c88c5a8c830e5c1c68b4688d339c469c40a78e52029c74c8cf50eb20dcc9ae83731d32190405387591942374c173846910ba1cac36b8715121a4d5c7278c2088d3374c41685d914a64ec42348c98814f160c370876f05ce1d64053476f8eb2089c3918ddb09ea0d2c0978585103a0ed448c840d081e0fec7dd86910fb2379a370cca11ba61dbc3538b5b0e261b842ad8b67169304b44c9919e968b30041c98a268fab3e4c62e47138e4a0c3412392390692048c0a446e1969a1c4c395885b10ba1fbc353870128ea469c2fd83e7041e16945a487d50722316c3708c5c8fab1c048f28b570faa2d125a4c6a70e2651d41f391a7041e16942fd872b10b621743f78701072e0e348f28b490dc313bc370934a96b7301c5ad839118c5301e1cb838d169d1dbe173876e8e271c4c38a92b5071a301a529cc79071a3292524ce7518b20e4c5244a519936318c1c98a528edf1d6474c876f014f029c3888ca11ba61cac42d818714a23a549cc8c3d0f0631c41c68c9c987b31ec1c68ca694a3374c3888a51187a1e0c6264e959d2a446274cc641044e06b274ac53f160d29461b08c308c831d643888ca11ba6294474c86411f4a292a320c2e71d2a190274ccc9b26b519062c1864099370e641c68a428c83374c3888ca114aa294474c94310c8239d464d46418df61bc46e9872b10c61d941f68d8f098e190434a84030c8609ac2924e99a732295273ac399071a28da660ce450921309e1f783ed184e050466042d98e461bec73a8920814f1a4411389fb28620c3c74b8c6d014e0b6415a4e97899e0b6616c82969d2b1a44a1886f70f8d3a4e37d86f10dfa0f9485986429d231c340a1932c9d1325dc41b8e549d070fbc613476f8e521dba634c3ef07da31a270ac70d09ea376c3ee812712e118163028e14831306244954e77818e0eda73ac40d0c8539c61868725048e0d24386814526c223ca72dc58309bd379e38686a512e10cfe8fe833f0ab132862c18dd309bd312610e812d189130ee67388f3065128be2068e3e887f133421f4a29861e339c22489209377396c920476f99420d6c4dd46df8e0221c43f9876310ba1cac36a86d70e2a1b7c9ab8de70ede046c51446df8e2a1b5c61d86df145d399622a92d089f31bf427c8e5d89ee04fa72dc37325692b2e550838f15953186964839b072a29fa5b3c72916ce0e5c6504a5194a229041cc8c6096a30914522c15722fd28265a88a45072228225a8c393073e2d42528c38d07262942713c5ab03c6395417182ef0052005c057940096433734180c2ad0601283e0a58c2909f23dfa4fccb2113f20e445074e059c4e2c7a3b3c3930ecd191e32393849a0f30a40bf4cff895e1ac25d0c6fd0de2081c4bc4b5999fe341a374cfff1ff110163748ba083f7101474981fb21292d365a68b5893cf38144f3839713bd395e72b839d0736277a72bc9e1073e29e265ac02b0052005c1188cb49cab37841158223166d38fe37e831126a137868fd832902522482597cde117460e445974b39818a231a59bc92101820c923f7c7ef072e0e3459b47ef98020e4459c47c38f861fbca058b229c630d841b98a269c5b47ec192887b88d621ea4c2c30f13092c861cf83931641389e1cd839f1419388e6ed828b1a61387e34887c6921b0d844864e11a71617d26fac36106da2e4a6e9cdd31be9276e38589da87670ecc7088f2908523ce270ec3732821383e1b08e0e9c37248470acce70649383e1b68a8c9c0f376c6988de9881a20726e9cdd30c9a37a26e9c2f11ba5370609a800a97732ee46e0839f144138161cf839914fd37fe3688e770c7937f61cf839b141d37ee1c8827d1b0a1b6c3154df58ca6193432c8de4969b0e341cb8b4c9bdf071c2fa4cdd87d633726f4c65906c20dcc60f4de586c2313a647c8e3191d37861c7839b1699375e4b9863a9ba70dd41b08dd29bab1aa4207863c9ba719643268ab29ba34f0c0994abb871e2aea6e6c047009606e26e3c3d32531370618b839b177136ee5998391174d36ce1b68aa09b5f0dd45494d5fa8424a826adc36d1ab510960fa8425083a375474e4d5b86e62eb2355c7250d56092c31d48f186ea279a3b6cd5b0d1a23c43b64b5996b20e4463048f18d2a23c2664c37519911a9e3538d5f07260e7c5a24da98056369e00b82309b37004c0574d1389ea1562683cd071a2535de5f6836b161d345e580836b17b9) (ReplayFast.packedGroup 6 0x4ca73fcc6d0651316e7ab91830856464c62d814d2712439273cc42b0eee464a6b8cd71005e1ca42ed85931ba638ee5d289b09b4f030c0f44d71834a00ba160d04b208a19a482441a58e52029c332402f805e0b046b88329022631b42c985db174a005c026803f008a26c490983ab0ed61ddc17181a49b0725e40e1840b0d6135c60b7802f174a176c2c982c102fe02dc089804b026600a41fe89b10756089c93692130ed61ddc0d24ba58faa0c346384b5b8c0618f485983e49123073431f47af8956261a160c7af065231b4022803f009a005c69c87d5005e176c2c982c105c6044ca4291fb0df61bc4135807103921dac0d2c4670912332c6718b5b034901c603887770c851d368f98c5b0e991ebe13882c08e9b10440e446bb8faa05fa34ec30d0e4a35c2249cb6d190a2dea22fd31506510b06017866484c318940e6cd5723da1a720d2cccb0d762972080c5930bb61cca017cfad1a0600bc49b40b587fa0eca03bc0b51c76096403b40b584c2095c5d291370cd244c201ccef11df219a477440379dde3bcc2098eec805f00e440b83bd23f60c3c1948d391f5a163c3ea8c6d009a011401786230c423a3404583c70bde179405a82cb2166122406c801b006e014c12881a51551014e0298f0481b33a0432a8100811734e402bc2d7077500be1de832918da0114026802f002e34e43ea88170b1e47ec18786fb0de21bdc37e8fad0e1a0c5c16983c701de17bc2f280b50f02073432187510ed6033c24982bd05f60a6422f848900ee39d400d8ea71cf6015c06c8655011609441608ef888bf0ca4636804d008a122469c91fb061e1e043ea87af0caa057c83c90630e9a41f2169c2d308bd00de7558ec51dde3bc473c8ee9006e3bd23d7c25d04ae43cc873866921d5117e59887508203057c70040398e3a48942c78fad0072188c1658101078e03bc2f590b31a2a359c15787a082033eb401c83c50c461c7422f83210201117e638845e8073364c38e92250b1e00e41e380ef0bde17ac08487a1055e0bec7168693058e1bec1908bab11221222084c71d0de61bdc0018c710ed60f3c69b914a80731c741648e3d00720bec71680c50df60c3c6d3875080730f1401c8325020304242e84039854a08b415782990e3a38f41e28d930e1a0c840998c71005204041fe80390ed6186c6b393c280731c74912858f0e1a452c3798e451b06118401c8e810caa1eba71ec3c50e1a498c30e833d247201fc9e181bd89a6056c26440539dfe104c780403980a639fc0de8ea700ee39d400d8413007238f476e8f409d0b17bc2f587450646000a740c257116722cc215841f223922ce45991269cff39fc74284131d013ab678c8f590cd23d1203bc0771e053aa61398527865200fc63643b38766149a03cc07902b60ccc76a4ea79e223cd43348f2a9cfb057c74f8e00834b069473e841322263ad273ece0106623c7a225c44b1c0139ee73c8e7b0e2a39f20d2cfd31da23c140d28f249d3f10ac20c907e9d3305a40af8fc29d2b013402783289d1305a40af8fc3047539d67a98f430cd23c5a71dcf491e3a19a47af4e27899a045a70cce211c31381e2b68b0494b717c43fc84b714b526ce2b689b2813303cc04c4dfd8d2649842444de78dca174c209866a9b2b34843248d899a1e16fc68e4d219a2216fc6904d87905e473c0978328912f1a5c44b4d659aca09c41a591fb1a721bf437d830f290a30ec1f28477260d359628a92390d26001c6aec515168f0fcc5a34d0b8afe15b46854d4b89c236246a3c5ad09f221d428d83f3024e34264bb813e9a074c549908328994b13840e44c45819e329230cc71d126e3eb4a1081e9078e311430c924a994b031417d49499a6e1e048fd8949065118663868d3924720f34186848b1aca0d24112850d024e18648f684110c3a44120fbcd0303ed31166d28c451a6930b626384cd18593286266870328a1327637d83e48c0b1bec301860499372bb42238b0c8c5709f43154c99898e130a610c069184131de08d8c8496d731dc13e8b6a990b0fbc8d8889c94cf342c0e98a668d7712cc35d4b5b89de343c32483ef16b63ec263dc27d16d931e62628ce283ef34242df81f698e347ec192804b239918be317834881270e4c0494c6387de4ca48364c21898e308201ec04d007a00a40994c5d85c619923b7ccfb0c8a199469582e30edd316e8f990b8920324041944c4d8e0a1d7c3d883ef0c1e1b6c6c24c3d899a51423b7c3ef0e0a1dbc3af8d850f621b6c3074c2187d6046c220944b0a15303e8e992bf10493036416883b11364c0c9d24c0789b24edc8e94b459a8e25cc4a34abb95762a4226dd26d0156136c2fb438982f20e224c9c99316892d9e05f80c705fd2d6e416880116af183c36d850896ab021404082b4969f0d7c5674b4d8d2e363a5a3c977064906260c481ac8e270dcc1b0871306ea2a9a59fc40d167b165c9a84b3b8de2165c71f4a63a2560ad2529ce0301fa089449d4a439c0624ec07e4a3b80d24ee2514c72309ea16147034a09899a335a338c3e70ce1281e38693aa93270e641c68a2492ef1bf451447a3858e1e8a0eec6ed1ab90156326805481eb0bac07a40df81be07724b2c3911bf9257639c8d86819b136406649198b5e352a477c21d12ed23b639f928491171c0453141098672042241bc4f7106d1536386854c80ff))) (q (ReplayFast.packedGroup 6 0xabc175802f05c6199438e922500de14542888ce9064901be6c9802f05d60abc17482e30cca1c74912858b00de122416d82250b9211f412687d51ace249c30c85130da60f14233823b0eba054c3278c310d2e30ca3aec1f710ce133466746d38faa174223ec71d244a0bac91c869d024e144c286861d0c52188c0c5892707ca118c001927709a612543ae8ce703262292037c4e109d216b424780c91ab900be386802f0e7201bc23e91fb1d720ca223ec16f00dd024e79d8ebb1eb23d547a2852d06661b4a038c60107ee0ff41ea868907d224f4147406f812600bc171806f1a72261448091fb06521bc437d93fd18da005c19d94851f5a164c2ed9213039209ac038433b8ed64a4c342406f933e164c049899d290a09c4131822b05ba0bbc1788ba5005e180419d806f12ba0dfc0688bdf0c7a4ffc142840b0e863ada037c59300de47cc3fc8411005204cc05b433b933e11f2037c4e1067625a4037499f9f5a024a4cec09304e2098c5d28dad0686164c669491b8ed61884342487b87ee24ec1f4469989ca12bc4b480c9133d0dfe272837f095e18f22f0c41f0d31024e681809283af33646718cfd277e349a049c09303ae178401791fb0de23672169d3fd1d49075e1698985012600bc34382eb23f61b149fe81d68bc3024c0178d731d490b4e049802f0d0e0bac362887b064a35cc0ebc6fb0cfd024e0eb80930bc1075e332809383ae261469c802f102e47ec194858f0df631b400880930bd607944268bdf01b21dac9fe868481b31e048a5409383ae40740178901065231b40228017102e163c4ae91fb0df61bf4396855b174a261469c87390e1a0f1c3c083a105a618844e586ad08ba014c06c80370036094455e8aa915c627a40498ae08d9b094478446819e62392c79e462d9d0630ba0ebc1d7126e17862ed8593075638ea1e7c67f0d02021c0b041d783ae00bc6b986650e3a2e9491283c501de163c39685eb079e213469b8d150c02452c3b5868483af199438691c7174a00bc0eb891b1a69075e39687390e1a08b43008dd10ba100be01782f103ad16ce958832883af340c01782f1005e18b469c898505d61e040eb447d8b2616ca0ebc62d03ae407401782f5130a0a542ed85930bc211f43fc86cd07ee0f4c34692931bfd1b363fc876b086e195434684890da226740554437a30645f421b8f2e88fb1ccc38686c7191211f490989790d99178689a86511ba632446958b7b04fa01a478c45b3974a05fa0ebc62d1d0a205c2ed8ebd196a00bc5d2832918da005c93689010e6634e438682f5078a1b2c36286cf0e8a252429385e10b6616a4198846103ae119c12b8aa8809b01346e84a87809a0ff24efca871512277c63b8a80996b18b469c802f078e47ec19486c512921bc437d8c6d002e190c59884108c5b00bc31682f126411b3665a87768c5b00bc178862d199a3af476086cd1d861d0c716830f0462005c75b87f89d871b343168ebd1d8200bc3688e2d061e08c400b8851a5261fe2366c02f0d9a33343168ec10e6e176c399870d10a13b0649b85929d7b0bac0174eb7882249348f94ea987ee0722428d1bf10a13a16017865d0b2518b6666802f05e20bac3658ba51d0a21ec05b45b3a3e618b42d94e858b26163c2f58e2d19d31bdc4934ccd999a2e942e84ccd805e0bc419082eb1c591f864bc86951ba62c6458289f716362b345768b0d0bf61f824a1c4d90d9a39149838d6691671dac94986311ace355a2f4c63d0bd217d425b823100561042198c3311e0d11f623e83f68edf012c4a14331a24610ac8994035a2120cc401a86692099149e2938333065e41aa293cccd222d117e7839129083e44ca045c333065e418c75882570ca900be017808b19d21dbc22f8ba51166164c14e8eb70a4d22ce39886f105de20bc8fd476f81163aa422fc08b08be05bc045410999f60fac670408b805e0424674808b0b263a12294c5ef0765120e2948482821300bc674808b034a1dba029c8b300a5022e7d6802f19d2022c08487371d0b0a7471d41098cca067c045ce850212164c1948c6d002e47ec37887310df634e42c7808b078e07944a48ebc9d0b04241948c6d008a005c8fd86f7120234e45d2802f0b1e2f9c04583c70bde1184760408b8212164c1948c6d002e47ec37886fb0dee1bf469c870d01160b4a084c59302123a1439886f11c593a162c981090e5a246c69b858f1c5a1bec1878231002e3a141e381e51d7b0bec68a80cf0ea13a1637d86f70dfa164c386805705a5246e91c83cd0cf608c2084c593126e08b42c9872d1d7a34dc0848ec307fa246c1ec80570c8504262c9858f0e1a0f1c2f58d93055e1d147428109096a5062761c593005e1cb475e8ba50b1e1c3476185eb0bde3b1419286f717ce2cc44228d811d813b162c78ec30bde17ac2c9802f0e5a3af469b822d174a1c34099802900ae2cc43a8936f0de62f9c4228ec09d87164c3968ebd1a6e08b45d28d93055e17442c98ba5005e163c09980290e1a015c598875126de1bcc5f38e451d8330c41ae8ae988ce2ba2618c46718613af65d2830d0d3a38f41a34eb3a6e20ff26b8c4911b0100be386802f0e52374c2c985db1ae23acc5d28eb723f60ca437b8eb98de21bec01f8dd09d6f09cc0c690e502b6423a759cd031ae13abe1e987f89d4f013c1fb83fd17ce4dc2746c029002e) (q (ReplayFast.packedGroup 6 0x47ec2d386f70f420ca40978d3900720eb44a482f104d60a421d6c02f008200048fd86fd0272162c2d386f7061e34e43ea870d0bde178c3c08c8904d626120e6cd2103e505e63248d8903e5019662b8c5518861c5c34b83c280030004178806480ef19dc52e8c7316ca335413e81792041019601c8001005e010403b80bb009e169c9b9806509b6073203bc0410fc234dc000802f0b4e1c3403b81390dde1bd437c84f702ba4a6435f89b90c863adc2fb40778002010401c802f0b4e4fc409787e10faa1c346c98076865f380474f847680ef36a4066846105c20eb469b89430b1603342d38d6702ba1b0436585e9078a01dc57488510062326c01a8dd3065e0d3a0e6c68d180d02b62338ce0800300e43f08007005e01040e6804f0a1e169c4ce822305de351c70d80ad0d260f543d08495000600041e284d2933b143c2d3870d26e6471c40883ab06a21e8423f8a5a8fc31f844b4c2470d391f8601c8619a8ce1a72287c5a70a2a48e419280070dee357430c41cd805e010401c87e1027213dc37786f9244a169c37a87a1039a143c69b92988a1f199434994851a8d073609c86ef244a1be437a85a727e20c84093812f0e1a1e7c0fe88c1039a143c909858313651f86017899f044601042d393f1025e25a4a428e1b133a1f84286803904c60b745ad876b1bfa359c3d0499f933a00bc3f080410b4e162c01c8d93114901de03b835d186122961d583510f421a4c4528488933b00bc4b487e10082162c2f785e301e600e41e382c905f61f544c2c0a7090636540f949698fc200bc02080391b2625a42d383b30ed6122434987a118a60d424b4c039008217bc1e380f305920bec459c2630d391f8601780410b161d3613886648a1f1994133869c808300e4017870d008234e48fd83290dee0c3c003812f1c36143c3a6851507a6145c3d086cb19121fe23a6c04123f61bdc017850f10de34e418787d50e9a205c32788b305e21e0424e87e1136122ce0208d39007247ec187850f0e9a00bc194812f000e386c36781c90816231a428c46715511d3690e85948a1f00bc02091fb061e0ca409780391a72001c70d86f70a1e145c1f986198d261e82287c039008247ec18782950dfa34e4017850f102e21d432784e103921dac30c874d04ee10dc31a8c5b053a10c4756474d8082143c40b802f0c9e47ec37e887509c234e40e4876b065204bc01c80b30faa0694314817f078a149c368c4671869186633283ab086e3d5c21591928a1f16547d68618889738d4287844a8c3301048fd86fd0df600bc1878329025e00e469c80071c361c3437b85130e8a0b0430c876b1bf91866020802f0b2a47ec1878d390df61bdc30c80d88a1f056c23bce2f1d690b06270898708ee12ac1f2404185820bc402042c1808200bc16085950c9e1ccc437803926e6143c020802f05821654327803908fa04bc03382311b52080c94c86ef0a321d0c35dc6bb10a21b4235dc7772425143e020802f05821654327873310de00e46d48fd5058200e401780410b2a193c39986cf08fa04bc118870d0d961e8428786258402178631281c8858348740204291914a37f2020c039005e01040cf864f0582352c1484093812617840af90868523088c1158733033e1c3416e826304e20a4434e94850faa13e46a38e1b13621a4c6c1832518820a743868b5b0ed622cc7568431086d0b06020819f0c9e00e4160804f033e0eac33280670d3a1f544d842c1808200e4017847d025e08c4033802b0d3a1d3435d406f817e031c17d4041805e00e42ca8fad01761c746c9806f0d260b04020832d87a20f1a020d2390faa0102160c12f0a2608c403389270056496205dc04f0a2a0192037c5ad0e1a4fc4097850d046200ac100873d228100e6017806f065204bc8fd830f0dee0bac69c82e30072169c5f382c10b16317437d86f105b61e046c19298807300bc0378329025e0bac8fd82e301761d0c348803905831bf469c88170a32199406b86a5080900e603791fb061e34e401782e30f020b6c194812f05d6145401c80870ed63a4c70d403985d200e40f483c685531c0c3b3403980de47ec01780bb05c634e459883c50652165480e8515055204bc3489471061e1e0417584e10faa00e4160832d0822009449f432d8df61bf41f2892108ce22ea160c25100d20cb201cc96915d22614310803902be0b024c2ce7d006d25a61e280691d56056c76940bba3f60c3ca1291fb061e0ca409780811c361bdc1758d3905c60b6c174878128e202ec6c1888d0cc922963b583b290cf160c703424d8b2a4974126475d8b5a0fcc6c88e1a849b165439889270de22f12037c02f00de0934175822d044a021c70d870d07aa230409c858b05c631741d58351055e2d82126c06f005e089411680871c360f541758d9305b60894116808711821dac171824d24720c9472687811d261182126c2e905b60abc11280870c0a1dac171870d19ce42cc12684e10eba471c31c863d0e4a34da3aec4430b2a144c49387710ba6104c372424d8b5a4b320a9c51707e63644673406f845a089401782e30e1a0bac15782db05d201bc49b83ab06a22d840a9875d24720c9412686f10df6371c202475d855e1c346204153926e16541d5835102a61b4e62d864f8b06342a23ed3ef0a39054e017870d24720c34245812723da23ac0f4817e80df) (ReplayFast.packedGroup 6 0x6ae0008a9f0bb60194270825900ca13843868001153e176c39981ab0e8a19944b480650cca0004a428e550c0600ac0e4876b0c420b8c9fe81fa8357000454f85db00ca16ac27081ab04b310dc12c842908563d5a12ccf4d0862464a0d5c0650e9a06aa032c06504b2487400085930b2a0cc410e8d5c866304b42d781e30366446c927425980ca000412c92250dd61bc49398325025a0fda12cc06500020964198812d12320dfc28d433180ca176c1fb873319d509660328001049b16bc2d883f680cb11d41268065243a1dac00085930b2a087409685a50a66078c41289d7282e3734542841080cb093423a921d0002164c2ca890d043a04b42d28e9b03c6275c37786f50df213dc6e687a100ce019494c424d85d6143c12689690c310936288850f08ea000423b87371256176c39987a10d1a0bac2e0800709f20bc421b8d371b5219541988259049913e634684f88a2311dc00087371256176c909450f88ea000423b87371256176c39987a10d1a1c3469c91fb061e322421b82f10caa1e0424e44f9967227ca23bc475000224ac2e088950e661b2c3d04475800216bc2d5858f05e211d417581ab000216bc2d588950e8636a435d447585e211d491c87d5016d11d60d580010b5e1cfc386812302520bac3678da9046213fc31241ab9a72000419487d5035605fa1bfc6f509ee013c43783fa84a71a8c371424da306484c73c8f5683f71a1434940418332094c0fd4035a11610ac83d402f9e42104c7924001805e00046c382ef1a05000601a82f1006a0004017804105c6093474a837f069634e48fd8329290a0c3c352892127fa145416e82ef07e61a643fc44219b2a462c210817302c63ad222dc9b102e6058c75f43ad9d2a021c1ea8e1a86ff00d417782dd04c6088c1268e95008200bc1d694851c360f4c1f981c306fe0c9428a87f8875b22cc01a424d806a01041718001005e093469c91fb065209dca4286fd061e04bc16e82ef1c360f0c3b583ac8787180439c870d07ca18dc31a80970d09093601a822304560104000802f05de0934043876b1c360eb622d845909ca0eca126c03505de0b74131822304560004017869d290a13e470d860707ca102c0684041806a00041268e95008234e48fd94850de21a94300826b05de0cce5ef8642865f31445198c4b18ae3284609424d806a00040178601008234e48fd94850dfa09346a381390a3213843a181c90ed61884142424da3f60c3c194812f1a72521470d86f10dfa1ce428987a10d1609ac9fe891b01330f943398642808309c401a4039865e3a240aa89c1047500d600080351a7247ec37886fb0072252434386a3281100e60178035065234e43ea8001007240741d580410a2a252424e88671361010601a8d39000200e480e83ab23f61bf4017804102721b4a020c0351a7201040038001007240748fd86fb0de216544a4863b1a6a07945ef4041806a34e40008039203a0eac39c802f0e1a1a2c5b0824d0da500e6332802f065204bc8fd830f0df61bc437e8d390e721c3440b89490b161454289884d124e001c70d80390ed61884342828f0ef2369c1e340398df61bf41f28673229500d6000802f0e1a00d422880390a2e0c94188830f12961f9a01cc035005e000439c868702ba00e42ca847d025e0bac76f8ea48073487401ac001005e00d404c80390082001c199804f01764dcc1d5846b1b523b7c4ae868902c21a0c19d864f08ea0eb2020c02f013200e4199804f00021ce4386868b044a01045b0824d07561d74192864f01ae138435283ad9c263d5a199c7310e6e1bc428a83248073026401780350faa000419983ab075a001c2358da9078625742d393f1025e3b7c0b0833b00710f0e6d485950c9e11f47ab8601025e388476f833a875b1ce4386868b16c2093432789b086670264000802f10221cc439b91a909c21bc43768325025e144c4268edf1b520cec1d94099806a000439c802f013219940cf83330a22166a04cc665006a026400083339a6e18046d48c450ea20a4669a80ef1a29026601780350faa000439c870d0d162d8433291a9124e180438e819f1a6e144ca04862109c2172419780531cfa0ccc34081f7185a08ea020c02f0a2a1ce4386868b044a2d841d581530c9e13841fd8f5707a6384a01ac0350c3100e604c83b2806b0c341e6923900021ce4017870d044a18040e5848b1ae9000601780390082169c0008d3923f60ca400386f7061e04bc3d08e1b006a0fcc34982f1000234e4194802f0072001c8fd80350082169c37b87a1025e0c3c70d83f30d260f4c37d86f112921014032c6bf0c8500d6020802f0b4e00048fd86f70f420a441d682770d960b7401a90b3000247ec14880350ed61bec8f3403580ca0eb41488001008200bc2d391fb0dee1e8413b86cb00720ca40978dfc8063122403b807900620ccc01a407989121b42032c29100020eb4020802f0b4e47ec37b87a104ee1b2c37e81390b1600e418782951a721f5425f85ef1aca0f1c3b586210742029c0328079055334ac53a8c950552347a03cc07902be05b481c90310cd2410a1d6c02f008200048fd85a70dee1e8469c870d075a0b8436086cb17410eb601c8041000234e401791fb0dfa04e41d6858b0dee0ca42d38d35102a22940208001005e47ec37e81390b1619921d6c5ef1a690a4601780410002)))) (q (q (ReplayFast.packedGroup 6 0xb8437b91fb1b261cfc375873d0e721bd46d480b528ce359c0be84610a9e02ec248415380f6054c06b44058e7e1cf439c80031f7635c20a9c5f300f61bdc8fd81118de61ce41318d6704e247f497340d78cca124a004c69f1a6e002203dc0010e1a01ec38f877b0e6217cc91c83cd061a10ca053c35d181501ee05382eb00f6029c06b869100021c9c18683cd24721c340a98b0b080a02040888d90880b1c9c30d851082a30544210415380f634e4053822501ae1a44000830d247216b44728153283a1812088c087017e03240888488814f01ec06b80a710de0bc405ac30d1c59029e03d80d7061a0f3469c80010e1a029c03382310cca477c68d8560814f34e4107830d000239c40108081010e02fc064800d09d201fc24482b307ce029c4e991eb176a12cc523407b80f60bac00380b50002103c463407b816a101406b87af0a2e01ec19483251b260c44257848907b623cc23a407b81ae101405a87af00f6145e0088081010e217c244407b816a101406b80010e1a1c8c20789870c32187c6c9804b0642145c1128421161601ea30fd1fb095e11d633284748c33000439184050e1a0b7417192670c3247ec32d827108e9186600080d7016a1c8c202870d0dfa1bec25780970912165c10885a58c42356228bc3211c59143e6228986816b1014287870d0022009405f80c9290a001c99b80d30cca02d2287c001080a145c19291fb009619ec287451796760002154c2a918a9143e391859d0a2d055e0ab84f8880b035c00085ad19d610142d2840d0a1d169630c80068a1f18144bb83fe895b10342d2440581ae12b42d68ceb000213d438687230a1e08043328405064a0ffc0978605046218663488d908a1f143c8fd44ad81ae52146a38d5d1c72049c09785ad19d6000427a85a50c0a0f9422c8455095a261c13583b2895b1c8ca4284f509f20b7452240d780021c342f99239079a0c3439380d70ef636b4219cdd118e223e206bc001095a13842f98d3924720f34219861901ae1c9c30dc30d0e1a3744638862e81af0c34393870d1aae13d4093853101ae199415c91df0a820842219c61b0be648e425684e10cca10ca30dc5f3095a186669c820f061a00041238e7123be003463882b3014e27744ec89d319b228b2236c72909c218642a6806906ba39ec2368f1f1dfe1c54776454d8a9a097412b90ec8c331ca427086550356455c87d8715224111b6236862c8be70f4469a42918e3e0a4439845e992c61562219c3b308661fe22d2c60507fe0c441878c3a8b370fdc1d9454d9de60944782449da3f6127418787808a2f165c40e437f8b2e33d41bf450f8cca1012256c00105e20bac2568d3924720c342878e2c8a230c34386859712f9143e393870d09ea1dba27cc72312e6190a257ce950d4912b617a81e91a6912ae4b1942f028d124e1d5835088f3190467a873288ef3abc1fe4439887211d62cb821088bf17dc2f980f3191212b4272437f8cca0dfa21cc4f517dd043608681b0886f19ac6f385d3082e11e41a84435a55e00a423044338a2a50da218c2c7040d01060208dea885b186c29b42598ff2257c108c21104b210e421684331e5910be9098e211c4a3862017c42f005e1064215915e885f455c78f841f22a500d601a8ebe88431ce430082c8877715e457d437f89c20dfa15bc1f51bd61064443800b056e064c7eb437f87ee0962164c80f18fe00b215bcfe708323fa2159c7390c020ffa108c259042210bc2138f5084233ccc21a9180835706ac26284cd15d506ae58984c715c906362c1857f162901960c685b280030004032816f06510006032800102524c5417791ce812734e41dd40658002024c10885b10566163c0f18065064a04340d940658002019404981ab04220acc2c78129056e048c3c582c91b860dfc3908dad04e2242c5298da486ff000404982110566007c2c742b78f160b246e185b1149e37848fd802b059e133c086920f1f5a0bea159c21d1aba24aa108c00104220acc2d581e306522c84a0b42b3800204a40d582110b56078c159830125090ace0f191fb0dee4f146a1810d1fb1084600080930b1e16bc096892b035a0c9488d86f70f4208440ef82b3223d08462d7812d064a1bdc3d0892b1d2a1c6a0d5c093000216543c5859314e2492a049c19f000206ac10882c10b82193c39982b7009e0ff4012802907ae153404943319ada26c2049c2b70356000410882c10b82193c3ea804f07fa0f4c0498065136217248c584210ca607da160c21d025a2d1a15bc1ab1d2a000448c80930bb61ccc10883fd07a61fe423f8e0a842306ac00081a5849a0fdc06b8959025a2464534851a81270194332800103560f9c2e0864f042225a43ea8e95290a351c42f8e5507ae0f641ea81a504ce093c399870d016e0c8430f85c9235e11fc049845e834b1ccc0bf91fb0de20ca40898665290a351c44585b10c8a1e843488689034a0adc13583c50c86149c34a8c1318aa37ec61f42b789262df2108c00103560194126866518920fda0fdc4e10052039c22a924f21c106ae00085c100022a7c2ed81ab04b201940008a9f0bb606ac3d79212835700040d58a9f0bb61ccc70585b11252019433289690faa001c72a81fb03921dac24480b7035205fa0fdc6030cca261c16084ab095e1bbc37e8b9123f506ae000806503560adc10884ad28f5) (q (ReplayFast.packedGroup 6 0x1c9c0268a71061a0f34386807b0eb22c2c0458087017e03240a780d308be210c6d6855b03960274386830d085a021c040801b0c3a17742a184ed08ce26444c789831c9e263200dc0c9018e021c04080850e4e0d141a48e810a7a0f1400d86811c6a1ac44c4898f0baa39d204ec8bb119a23447c288be8117001c1868001009a1c3403d936102a501ee0038001009a29c418683cd1a721c3403d80230462022c1388dac81171c9c58580bf019213a42cb81c9014e1c9c1338877069101ee00383cd061a0004393804d14e21c345859239024634e4045876f00ce1be41a485430a9248dc03d408b800e11a4000407b8b2e025c2174007809a007c000804d000e1bdc19291fb1b8a01ec0a98d370de61bac37a840d22924c5c2f4407b8002013400386f7064a04b4029921d0002013400386f7064a04b40298df723f61cfc375873d0e721bd469a84ab0352002419f843504e2143c24840538b2e11e2003c00705d60004088804d000e1c3403184e10efe0fdc06c8d8d02fa073ca4280bf0192031c04e80811bee1914421855b077a0c5c1e281ab041e0abc69f843700a6100c03d89411386273c26689ac80a702fc06480c7013a021c04083f700a639f4045801b125d06ae1fb846c82fb001c06c8001009a1c3408880631b1a020404280830efe0fdc2708df7108606c47ec82b5064210b404940d9809a0004088877f000e1c3403183f702a60b8c0158029002e25cc20680d9275212d449f41539bc208941168b368223001c171804d0e1a018c1bf81ad055e1eaa05dc0290e462cfa053c4770421025e38680b50cc901ee1d98617269e06aa003c04d0002054c148807b05e20bd404b832502523acc0038df70b2e1c3421c842f13e616c4644400782a6001c03d82f11b52013404b83250182080c14881291d66000438686cf0d9634fc1e2896302fe1c3429b8092812f001c03d88c70df600048b1815300f60bc4235804d000e0c846d48921008e231c0a3800116620f1c0e78bab0dfa1c3417086f1012e1bec148820f0d9e1b143658e0b0cfe10d4992855b0c8a00e420180a7017604442338c6f185e336c4718b628223119c66240bb8176185c41987cb0fd610ec21e84c5108201a457140bb8caa05f40ee40a7822210fc05380bb0bb2185c3f28833087a1f3c2258e4905da2dc203dc00702a60a4469b804d00021c3403d8325024604a41a082311d66143c101845f108637dc2a1853709f234540ef809288bf199421c4341809a0c94094812300021c3405acc7f1ca901ee0a9845f000e0a4403d850f06422eac1878231008e122469b86f10df60c441a084031ae6083c000837f10861cc42ad85410c8a18843428d35039e10dc0d587e50f9620b442986170222409c05a445f82a61bc41908007052201ec2878bab009a000422f87310871117e0a98d370df60c441908007052201ec2878bab061e08c402383411ae61692053c0a71589112e0348b10816b2de405a8c4e887f31d45b482ed19e506ae21d843d00d206aa21bc3b3086e10fc66e8cf6886f33c41f58cd687671e1446d80ba868301341d98665229634540ef89a080f70c44378804d00023954138873100f50a4602685af025a24ac1928e9505820c44180911e83bb0fb41f78b5e82fb31a41f683ef042a0bb46634153809a47ec37886fd065204a409180071bc206b4000870d00f6054c218829105b1054e02691fb0002001c0d68de10652048c7d6807a822312242338cd681770fb41f78cc2816b33dc6478d2880f71bc437e8b3e809b000403d8091009a02d405d875902a502ee05a804d0dee47ec03d8001012202ec08880d6816b013437b91fb000201ec04880b5044e054e17580d681ef258c01940b580f6013437b91fb064a00043758739001247f405a804d0e7247f437b91fb064a012c000807b012203dc1788eb3086d03de39c91fd0de61bac06b82dd04e242cc31c40b592c603da026c001009a1c9c186807b02a60f1405a8341186e2f9c7484153809a01ec000870d02a602d6393830d079a48e469c870d00fe374463880210692098c0ee80b50b8a24fa0a9c5850b4e30dc0be92cb0e89013603d804d00020bc417580071a6a231c2e28c2b095638b437e86f1081e00ca049ce7d08950136000807b0122013404982270cca08b45f3870d055e2d8469a87a10e1a46fc2f582588127024c192831102a60f14204c1470ba1054e003809308120c9437d804d00f6000469b81528813000403d832505de0b74026831111e6492c37886fd078e034425584090065024e049804d0642001c03d80011c2a38b2049c007009a492c13882dd00f60bbc0258001078e258c06885c5185604cc01483fd081e14a42a8404d80f6117c5f3809300020244386804d078a05f433283ab07ee127432a90d702da3cca026c07b23f61bc41e386fd00020ca44b1803308be2f9c38680930df6024433283ab093a1184026865520f6057c79944618b0a30dc1e98d3088bf117c1e28d3488bf47ec38680930de21bf421886fb00f600040a9c091078e03bc17d82cb2379024e049815288672dec3248b7e81270b74049417d8b0a169c22f415385ba0ca48fd807b05de521437886fd00020f1c4b18033081e034203dc00100f61bac37b91fb0be6054c3bd873118e2207c1a482671c79054e2f9807b0002054c17580bb85e2) (ReplayFast.packedGroup 6 0x1454289804d0b0e50c40008311029607ac2e4817c809b50c437d86f10dee1bf400081eb0b2a24a420684e103ee024a004c00103d600240268329064a0c440a382d2809b03ac02640b399ea0ed40f58c251e4e05b4869404d800207ac19f4009862e00040f58009009a0ca4192847d04561bf4378831112420f4c9a8814b05a5013600480eb024e00040f5814702fd002600086a7009a07ac13482230456386c0148009106e02cc0c981470ba2068e07680068327000419286f1237216540c9827304ca202a0c9c1eb0ba21654014820f03464cec2a08242801309a4111822b1c3600a40268071000207ac28a851300124c4c05980ab0d1a13740a3848723fa024a004c2690642088c1158e1b009a00040f5870d00123fcc0c981ab0b2a0d0638e91b8835700a463f4193876a1114a3c84d3092a064c1bc400984d20c84111822b1c3600a44608001076a01c4389870d0012001c1398265018a1014302837f10162242004c515064200a400081eb0e1a06ac04983db07be00241bf86fe835714541da814b0a821dec0d5426980020ed402680710e2607ac19491fb069604bc28a86f1124246e42ca8269000e03b40a38c2506810e8e6398c3519aa0e8c64f43419242197c20681dd065e10742149152865f41a40ad90d084d347ec37891b90652145437d86f70a261434000870d1912499c2ca83b50e2607ac9b28c2503ee0b12026c07100020ed402682230456386c0148269000e37cc139826501da0314a108405028e0d044bc83b50e264a2c4ed864f0a4e0cba1a0c269000e0134111822b1c3601c4132827328420dfc0148dd684d30134111822b1c3609a400081eb0a0e05fa134c04d044608ac00081eb04d217441a0837f8e3a494a1a0c04d06420004111822b118201c43898001076a1c3430286ff088a3eb4612404d800207ac19491fb06961bf4378830f18760134075817f1bd230a2026d1fb00e20c3c1a58c3b065204bc0268007284224b416cc2d904da0e2a026d1fb061e0d2c0268c3a83ef150421a83e4809b0ca48fd80010dfa258c28a86fb03ee13843d7804d130d07de28a81eb0126102c20685cb0b2a05f633083b503e60b1424181f70c9214fa038c00103d601c44fd80eb02fa0c5c19fc96302fd0c5e7d68596858b0b140b6815b1d610b16819815f1dad05f603894310dfa0c3c4fd812f1c361bc40758001062207ac0be8de9029605fa075c0eb000d05f603889fb0d161ce428987a08207163c2cb871f237101c6081822b00e204440be82230e1a0c5c945817d0002040c111822b00e2044463881eb058a05bc5e943178842163a088c9210936044215ac663213901c603882b525150b46835815b21a50ad60818071045605f4111870d0b1e029c15a82d085c31c0c97142b5800208ac01481330fc609cc84e40a78bbe051a038c0710cbe3a9430087e70d465012038c00103d61ce4081817d0456088c03884e1056a0b4c2cb870d0c0237440b785e1014d0b4e0b785d0858b1c3416282d192421082162c4fb01750ad663885df0dfa1bc44908b3f029506c639c87c682fb040c111822b1c3623040be81b0852300a40a58bd2836300040b78029029607ac2e880290296181c39c81eb0e1a0c8437f871d17a505f60008103044608ac70d81eb02fa0c9413485d1000e03142e581b084d3141c70d4243876a07ac86c82431afe38c4519835914ad090e12183e70a7e0de421291ea84870ed415b8379005d05f638683210841040e8fd830f05a605f41948c6d007e00040f581031852163c0bf410382fa0ca4636803f002e00048fd830f0df61bc437e81030486030c062828f028e4c942e58d610b2e156431a866104ed090e12180cf05f9090e16280d082fb47ec194830f19ce1bec37886fd0e721c340be868705a211642ab825282fb47ec1948103061e339c09786fd02fa030c062828f028e172c08881b1000207ac121896b02fd090e0978ce70b2a1454270800103d619844d483c30ed609a404941dda0de056c86a41b18de21034689417d8652361c8fd830f19ce00040f5817d0362361c194800103d630a4496817e8363000420683b523f61bc419487390e1a38fc2c385130a2a1d1434484e103573094017417d9b0e0ca4394817d0b2a341a0bec00123f60c3c1948ce70df61bc437e87390e1a12b471f85130a2a1d1404c824505f9044637d80d3124103d62338c7314ba332c3c78cd481b312c4342407780ee119c0a08cd081a711641f4409d91823742045c6070d0901ee2ce82430e4610845a8838a809b11541f2401b96fe34bc64b8c5711c633f2003c82f239e00fc1944001800e05bc00040078002354c1944001800201340038d39079a006c0f18dc30b561e2c1d8928501ca0c04068890b0b8a221200dc001000e1c9c0268a71061a0f3469c801b00a6210c6d6827100f60bac07a86cf1d660d242a08de680f7001c69c8001009a29c400d80531b5a48e409183cd04e21cfc03d8225055a022c8f6893524ee4fd2045c40d011623b41ea9418811719ac39f86f30ba64ea420981fb0dc901ee39c8c451b52019c9b78d668037006c175800700021c9c00d83cd061a1c3491c8d3900f60bc4033876f1a360d2203dc001000e1c9c00d9239061a0f3469c870d00f608c4033876f06921524362924480f70bc400dc0072472044c69c820f0002))) (q (ReplayFast.packedGroup 6 0x138427186c301da10ba108c1c904ea0742106c009010e39541ea892b0b1e1bc400480871caa0f5449583e100523eb459e41f7a3c247a203ec07d0c7907b6a3d825883bb0e6450541d183ba488c0e89181083645ea0eec8a7080e45f420e917683a3109c20a9188831709d44de8978827f16342af85c919da45b2078c53f184a04fc0c5864d07de142c40287cf0f62219439586d50c1d02b605680f119f101de3898c2500ed062e6128577027f4f2c1d283a71809042630191fd1cc901de6488c511a560c1c03b40f5a2b244f408480ad16d603c61f583ef19bd02b61f683ef1995029e4718d2a80ef32441068b7a80e3062c5b6406d8bbe052a026c39f072e295a018c1d303a232ca00cc019089e0f3a004c001001200c40038df300ca01ac1dc80ed009a03c473f822704e6099403684cb07ed01b639b8e7f014e1a9c03680ad00e214fc61285db00ed01c673f80a700e201b42c18c2481e300240188065000e03b415f804d8062001c035804d1cfe089c0188007000201ac0268e7f04ca09cc07683b91be601940048fad0b26156c038ce7f014e01c4056880b07f902b603691cb184a1a2438940718d4e0fdc056806d865e0774214906302b6433a026c031000e03b400480650b0a169c708403d92e60f92018c009000200c40088021017e03240f3804d0266169c01e858b012241da01ec031000202fc0f38d8d02fe002401880110042000405f81e7009a04cc2d380c90b0a173c01e8def0fb100f601880110042000405f81e7009a04cc00485850b4e031c03882fc8063000401e803113f6258c0bf89cd0cf2232a018c03106520c941158921007a02dc188817d029500c60188e8d007a2a1c945800100623a3401e83b500121c3407a806d139a17b425581ed01e24fd43a2813f0bb61ddc21786c909ca05e43898c25047504fe386813e8357459489e866922e104fe53791d5101e04fa0c5ccfb041a31f207ac03d042201b432f818a80db0cfc01ec03100020024386855b007a50c411389fb0dee31b44808017008a01b40e789cd0cf217bc2f584ab0e8a24a417284a326de1c4c7d680f480db3eb44fd94310dee0b9c000800917ce156c03683b512c60b12036c53f184a193436f8a5514961e34524403d80620004004806d007a0ca4192822304560c440168fad095647bc2f586fd0e1a1bc42f7859300661a941da81ab02f207dc3898c248357156c35383b5015a1034017403d9f5a0024036803124da17ac2f78001076a1c340d581790e26309401e81f7891247f401741ab801201b4018870d0bd617bc00089cd24da258c0e7855b07ee062c22887131b0203d20c5c0010cf24702036c06d064a0c4420441798e720a9a036cfad006200f400083b502f2258c03680090b521c3439c86891c8a499c24841798062258c2ad80010d4e0ed416280ad8a7e309403bc64d0dbd00c600080090e1a169c0189431044e27ec17386fd0dee1bc437d830f025e339c03b851901961a9440e8a0f102e02b44e685e70ff209ac32186950ff219141da81ab0a7e309438885830e56149c43189930eca069c85a8c32815b0024018807713f650c437e86f1025e169c28c86a5103a062a03bc03113f6044ca1886f7000200242d385850b1614546148077139a17bc49487a10a961a2c3898d8108ce0e8c52e40778002162c4fd858518520ed403b806d8e2601b203bd4310dee169c1a64031801200c403b8bf5064901de01880090b4e00041da870d024e04bc0bc851900ee0fec1ea80ad000627344b18a290b9e07dc148892714ca1a4a148c71304d30ed4121cc25039b073411dd06b02be3c9a0fbc45111bd06ae0d581cd82c605cc75841aba2d63c9c20f91608317283c0bf41798dfa3972056c031067d01de1f98d08806300242d38001076a1c342ad85850b1600c4194832527e2083c115831112420f9c1e9814b0ba217bc03b84510e2602b203bc6a7076a01dc056cc2500f3284411d8e991d6101de388817b1bca194c4dd40318012162c2c285a700020ed40938515185200c433c85ef031649b40bc871305263094389802f0ed601e42448077015905e638680010cf211448e040318012162c2c285a7006201c6000870d08a21c4c1da8c2900db309416240318012161461485150a1a049c2c580010d4e01c41078223064223cc03682950062178c38983b5055207340bc82c522a214fa018c0010e2630a41da870d01260f6c1ef800303161bfc15486310572499c018406d824e01c44798321000200242c5858518521454286812f0226156c386873902c21bfc387819301260f9425f84590d4e0ed4162837900da14fc3818d97093e0e8a0c9c7390dfe0f6c3188d730d0901c6004858b0b0a1454286812f024e47ec490807123f61bdc38686f1176e00043898c29076a062c0c984bf0bc607340bc86bd10960b141bc806d182214fa0c9c713055230a404983db24ce37f48eb807700f101c6097830f124216146148515024e169c088807101e602ce27280cf051e1a62038c0930816173c2fa40098002002405f8e77000e363406481eb0b960b140f98da11afa256a026cd8d0ba1002600080710e260024a1886f101d601340c992250165064e18b804d801250c437880eb061e27ec00081eb19ce0134912829102fb1bc4517404d801227eca18830f19ce03ac173807113f6) (q (ReplayFast.packedGroup 6 0x94206807a807b00240198325024647ec115822328621c8c00c8383012216ac0008273007a02140128081010e02fc06380c9126a0ff404b86210a5e1c4c00d4097812209cc08980f70df22e4463586b10d121a64017403d876a1c3421080970e26309422240338012006439180330122000401e8e55017602fc00381810c6a14bc38980ae807b002400c87230dfa00cc188838b081a05f440582d5148a00f400b80250dee1c34088868908b2391407e403d881a0e2c37b83830b561c341fb8499034900ce0198001003202443228009070616ac01e8e55257214bc089871313b2269c4e98579190900f6019800100320244004838306221bec37e83b50e46009400b840d02fa0b645c8832901ee00f47358713184a051c162403d822602441fb802f0bc617a2017c3b5005d00ce39180190012188431180bb002e009418886f70dfa1c8c1c1870d0132040c0198e0b249e3f64242847b0079040e188814681770c3c37e85ab1caa00440408d8d006624d204cc3f70df61bdc37e87230b56069425a8d8101321d12017c0f1005d02be0068087010a0ed44ec8c25069d006e04283b513b223d44b389dd184a350200cc0090002006c72a80850022008400c94030e860f3c38985b110b23eb44ec89bf132a272497989a6814f2d4c1c68b5c8037006c17380010012006c0818019027e02bc3898c25076a029c1e983d900520e2c31e85250c7247ec1bf826502960732053c02b052a000438983b512560ad461280a70716157c2c69159017644f2057c6870c0e02bc33e943107b6149209fc65f003502ee1f7806a815f005c014802b0d0e4ff41e7406b99f631ec63e4065844e3a5a00dc01900d60e2c0328009000239ac38983b51f5a3094057810907a6053c495855f0b1a006c053864922dd02be31e852504c647ea035c0650012000400c8e6b0e260ed43308c2500d604241e9840d029e24ac2af858d0936029c0d5915907de33ea035c001001200640328e6b0e26198461283b50e1a01ac16083d507ae000c705806308fe126c00d80af0abe16340d5916b099a3492057c661017501ae3308603125601ac9d4813e80d719842d88017005200940fd813f005e09b427c406580ca0f7c1e980091256042400c8001076a1034270806b0e263eb42af858d015d04f678f815f20c502be61281d722d501ae00b8029005602ba032c009027a00041da81ef00060194386824c80cb01ac00c80091256180c0f68064849b09341fb812d13f64e520d2c6fd193901ae00480190cc2180c03583f7034a099c0d641ef80320f8c0f6800907aa0f8c00c806a827b005c014802b003200240008607027a02be33e808b0e861a2c14780c3015e493c95941a5802e00a4012806b09f216540d2413d827a006430381ed8cc2429209ec01900120f54303806b925601ac032c0650c7101ae270892b00ca190c1368d5080cb1bc439191fb0b1a01aa00cc0010012006408480650b62500c72a83d3125607bc0008713076a10347d68c25027d01960048019021200041da80651caa02146c6863528061d0c3ec813d0e263eb44ec89bf132a23d44b38335129904f6a018085018e12e43a187e718d50196004801902120f4c49580650fce0d040008713184a0ed4206813e80cb3eb409e800900320f4c495863507ba005c00083b50212000c25c870d0b2e26a40f6850700ca0b4c1908286827b188400c4109810e0f6c72a401980020ed400480190212000c5fe813c847745848b5841d22dd029e6488c5116f6029c67c42118ebe10046c287b10a0104f67d6813c83df1a242d8941d029e395430381a38936034a09ec001076a04240018009003216c438681791c161c4ca108c25027a121400480190b620004a0181ef1caa06d4014924e827b00244958001280607bc72a80290c064ea40a385910abe0b42084c0190012042409e92730dd646e209ec009000200640438e5508b21c4c1ea892b184a042434683b50b2e33d47198e0a8213002400080871caa11643898029096a1ac4a1082d5034604f4330871d021104f600083b5184a04f470541a3a49e11ec0f78fd8827b1bdc3e9844504e647ea081ca6523721bc4192812d0205006600c8009034608441fb812d02790846495909c8347198400c40f992560f940568e55001a456a035c4e1034a096200cc06b05ce006400480eb16920fdc652406b8012006403580f916920fdc21781a303a103e65a486c307ee072400380c5042101ae03580f8841b0b2c17e40f9801200645a484e107ee0742035c00900322d2410684e11d5209cc003832923f602fc061806b2842048c37e86fb061e3954147887b07c90066000820d0012006472a823b044e06b42cb4019810a004401080bf018e032442c8d8d280616443a18c6b262e03e43898e29003103e607c89be847708ec00b820d0c061f9c354800100121c4c612865f076a165c1bf812d035a16bc31f89a304ca01e44348831037108ee3018001002e00a401283b5041a000c004859706fe1654270812d035a16bc47789db134615642da823b0386099403c853f184a3a2432689d11d7d08ee2ad83b52402099c03c84a71849083600480871caa0f5449584b5041a163c108420d8e1a12d400480871caa0834391823a84b3072413981d08477255439c8d80841b00240438e55041a0f5425a82118422) (ReplayFast.packedGroup 6 0x4f3a14acbdb06d604fa149d01f057a0a5c0138828852316bc009812b223d0a3e6cd877c850f078c2d5855c84e70dd453e426d93f225941ce89c484d70b2401686fd081a1562134d01f059e0d12133c57b2845098e002838f19250986002838f159106160c28b2c84b3131c2394253942a50a45cd424d873a0e3c51242458af6090e121839d073627fa121cb27073e285210ec21d142508ee2be822714060e6c50d4227873e089a115c005073a49c40024227873a2cb2111c21d2336284a10ec39f073a2c92105c20b27f908363f687f683ff00040d241fb8d0e094a0fcc569248d06de39c81b683df048c186870d044a03044238939029d07b62d8817883cf1a2c0a841e18a860d220eec13f160a15a458a41d78c0250220e8d3cd03630dcca0941ad993e32f42238cae8357011c18041a383460dd455941a386be068a0d2c375000e38720d1c3611565066e2788afc8327050c8fd82251c35062e1ba9376827f16042b78afe800f001c09f830d00021c8c1238d0c830304bc4ed417f8b62255a0bec649189904fe4b48006817b02f452b839318cd04e62c5923682230fbc41c41099216475a07cc57f187903de2638a08805f169c017896e81eb1c0c43540f185462d4a005c8870f2e002a073cb7d268a2dea05ec399071a291a05dc45d0d0502de016859d01fe154a053c011014d02d60978c6519cd02be2c180ae816708dc00140af8cb2137a056c5db0b260cc2053c02507fa507204cc161034600b204bc2650905022e1db881e805f4e2c017407d8d6e01ee25f8c0c80f31a240d84071997a29d4038819b1a4901360268b5d009a0772018c03114ad01de2d38139129e2182032c51500c901c665e839914e901b628d87a90dde4df202cc059014d01967468a86807b156c6a6864e806700cc0b3815b1f7d00ce7f28155206500be0f385f6803307342f782c4801300241d483a718b1002660183a51829001e004800100321c3400383b5007a00bc2328dcb0dd61bdc0018e5523720c941ea812d0b26303a017c02f044e00640048007007a01b42d5870d08a207fc00083b50e263eb46128033025a24ac3b4801a807b000400480190b561c3400384510e26024461283b5007a1a342328dcb09b2000c2228e5508aa37cc191403d80020064048802f001216ac386800708a21c4c612838304560ed41fb80ad007a0c940918e2b0e1a197c8ad800d016900f611582270b560c44190924f25e100be00083b5001200642d5870d000e114438991fb035a1bf437b86f11c2e11948dc8bb7184a00bc019c3f70b26176c07a402f801200642d5800723f61bdc0d686f12372222c000870d08a21c4c61284651c2e0c0c37e83b5086a01dc03891fb0dfa1bc48dc86fb035a000438983f707de197c07c915b081a003472a401b942227f2003c0010012001ca1880970012001c192812d006650c48fd806d00020ed47d6870d005e1c4c612801b08060f743e885db0b260a1c15c852700f5006e0008fad001200bc3898c25000e47eca18801b064a04b4019806d007901661c8839718cd00f61da85db0b2608ec7f981cc805f180c00391fb0e1a00bc1ee8192805f180c00d8009000e0c940968123006650c48fd822b04463eb401782650c7a1abc147859310f63fcc0e8402f8c06006c0048007064a04b409191fb0456088ca188001005e00f43b9887b085d00f603e8d7310f60962017c009000e0c940968fad0066164a00dc009000e0c940968033286247ec0368001076a3eb413982670bb6164c29382690e26006c1858e54803700940048019000e00cca1891fb00da09cc7d68325025a176c2c9817f03c21c34115812304461ccc1308bdf1cd602cc754400780363eb40048001000e395401780c9018e1c4c35880ae805f031c05f81cb05f9001e1888033029600647d680090b56001c194802f0a66164c13780b6805f001c194801b00323eb401980090386099403c83290386099429282d5004a0c440a586ad0079001e00b8025062200cc0a5801b00323eb4004812d0642001c2058593135218d41228609031605fa003c01b0a4a070c16a802f001233fca10830f000e04b40009421041a01942cd402f803614940e182d5001204b40128311006600647d686ad0c12052c2c980eb02fd006e0198009003216ac0008661005e395400880bf018e032410e80070822164c1fe81c909ca36c44ab87130d62006a017c661062200041da80330012052c017810907a618a4310892b0bb6164c293805900f70ed43898c2518aa28fc62b4059861e1bec378940901161a2c9fe402f8066198437d86f100320024017832904e62e4402c8079800200243898c2513f60c440a580170dee0ed400c85ab0e1a493c88f81b325e207e403c40598622052c01286ad0d5e00f630485d0805f0c44019814b0002198437d86f1076a002400c85ab022604b42c9803d0c8609b40178713048500be73583f7005e069407384a9017a500201ec6610066002409685930622052c00083b5007a1c4ca108c25000e073201ec6230012198432280330032000412786670622052c096832102260c3c2d5870d02f20ed42c985db11160fdc0d280f100b2445c89e916122b241ac87c8c8d082602b4613829b10e63792019c00900021c34019943123f60c94111822b024600f403d80979caa02fc06382fc80f7))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc41f684c7041e088411486170f6220b4431884b0d6e1a5441e8905169a156c6ad88d51c461a2c319828480ab0b8c02a420d826220da02ac00700aa0a5c19a8d5b0cbe001c32c8a310fd2416202ac65f00a9022e0a2808a836323dc9f14055800e015419a857d0cb228c441e807906b6218a085c6e9115101560038729066a1fc432f80070cb2018429180551461029614f844080ab0fb402a84c50afa1c4441e85b9113e21b442e8d79041901f60d3820f0e520cd40d887f080c30b8c173807d000e160c184806106ae1964518883d2732218c46a876502160a3203ec65f000e1ca42c1865906ae0c240308691107a218c3b2885d0b8e02a42d88a310e4a091c03e88d503ae1a5435786ad0d6e182425f831701490c26171858306ae018413a87290b2a1ccc3488007066a0c246ad865f000e19645188725048e4cd43f4869510ba075c39588d50dae486a030c2e3000e1ca43f8865f000e0fb42c1865914621c9412384c70e22227c03088d50d2a1a2c0eb43639ada477a1abc2e3000e0d3a03ec69700f90d3e2c186590dd2137a0eac0070e52160c4748659066a13340ea878909d616ec1a742ab9abe42cc24440d38b5a034c1f984590556123a1aad15100090d064878b96866b0dcc1a04241804e0c4c1209338851b36c407e845713a9029606580071a9e34f405281251262247414684ce862f16c424886a1043d028634491d70cfa0fa40508980801f0884114800f12390b56000823b8c9a08ea15ac0cb126108ee0d282d5055208ec2e082f10ab637d41b68363098e134211dc2d50b0608ec41e885d10c6219441687ed0f7e1fac1b682b506c50b7e43886dd05c10b5618b82d500f237d446a8583273101ee34b8b07112e01ec43e42d5834a0b540f1878b0b820e842ad8335138e0b7a19ac1a505aa17042ad878b074237d4640883c85ab0b5418bc2f105510b560d282a90b624e5c6fa831706ae20f443187650d12297c85a86e705a90c5e6fa835727322352052c12b01490b5622b82d486171754109428f80564492121c287051e493a0d2c64d048606949d782438b060004154824306aa0c2c002939905e237d2121c00104850c2e19a807906160c5a1bcc9ed07262b0a1b8c57721050d6e42788d486af1ca461c42438e22090c920430b800e0b8c185883d10ba09b4a1e424d8e0608648d24243849a090a19ac335000e0d5c000835a86af19343948335000e069c107837906ae0dc496a435b86fe0d6c5a7437fa63230521bcc00106690d9e4168fb0866b0db419a836386c22e121afc95928b90cd638881a7041e07fe1f6858302f506c638883ed0afa05ea0d3c33503fe437c0d88d39034d0d3e5d7839d1499069e0ff86e9066a069a1a6c37306ea2b3a0d3c1ff0e52069c3f8434b922e20f21a0c36d1765069e2c181a6867f0dcc47843359a7206c2190c3f10a110b5634a867c84a718044a341b183fe094c0d84259812a3eda129c1ff0e52089e003922c83ff0dd40ff421d942a0e4c5cd41ff83fe087411382d31a7227841c98a8e848b2f041b58ae4843b089c10e81ff1a72091432c857d09bd09161ba836d153507fe11381ff0551090e5c08393141908ee1b692d8844f08ec32c8227000e4e1211dc227000e0b4472d422785c60db4178821d044e001c11d8581000e087438087870f9a093c1de8bc110922cb45f8809517820fb412c41a182e205ac0d042279ba64e84121839d071e089c51b4243907a2174003870105aa089e9d0821d077a0b8c41e88650fd6218c3df885d0fda20b4003824f056a089a111c7010e56217412991f505a908761b682231a720874190824500be196419a871106ea0cbc1218aa1152620f415e885d10c6001441d87650bf60b04a3a4335844634e410e805f06420c1c121424586da017c32c8243060e1c041ba832f14f227846b7883c8487508c1ba857b15421e34549421d85c60db41118d3904da088c69c8659043a1c043c384df0f2215bc0b8816b177e285c8f88b28843b088c32c8d39060e0874502836d21622f4210ec2231a720c1c19083351772090c122878d04390cd60578222866309b4057432f86ea15bc54b4323905a1d2a10ec36d04390c8611182eb0cb234e41368e5a860f1614711422380020c1c11186471be90c1e183831780020aa2183c307000e0c5a183c007270a0db41118307065e001c19082bd000a25841f38c3725ae0c8c9204321800e0c8426f432f800e37d218bc2e3062d0c1e17180070e220c2c18342d185a23fea191c96107ce30dc1b0836d0ade2e22190c70106c205c41b6816b141a2c7c3c98b84862f0d841b68e0486170d841b6857b170d0c1e9c284df04860d841b687831709088e1758dd303fe088c154c3751c1d088e00393850b06001c41e885d105a0aa438585a708a2088c26f42a98552137a0c2cb4b0309034e30380d2819713dc0654301800e36ea17ec56306c5007600e828484571c24536421b8e2e086a113c2271091088e11593b104450b960118081272e1d0c53142d98efa0ac49d542d5942650a45cc42d3873a0e3c4f242d1873a0e3c52042bd8e160af2167c70b0b5e20aa160c6970cd90afe1f58a3a857b1ce43458b60856b15f492884c507da4ec42dc85bb08de35e421d42a98bb2090a153cd8f26461a546fc429ba3320d9c5ed425b8a16392412d42978e52) (q (ReplayFast.packedGroup 6 0x1c3401e80210102021c73b8b670006029c05a85ad1b3d02d6644848c814f003c69c80070e22083c03ec1ff069900f60078d39005e196401e807d14e2029c705816f06a1029e00787111a72083c0038659014e0d3203ec03d001e1c443948d39044a083c91c804b061a00bc32c807d016a04cc6388e8d020a02ec1e583a119ea165c43c85b50fad02ee0f587290abe16448d382f321c902d60f587291a720894107923900960c3438686591c3602d41f9855b234e0bcc6f690d701d6165477287271aae106486d407d807a003c3888d39041e001c32c834d00fa029e2c1831a80fb003c003803d1a720894107923900960c34386802f0cb2386c093807d0ab604fc39380eb06a2355c4238e1880fb1c4432c91a714a2503201ec00f1a72089491c804b0e7200f45388123166e382c00786590e521ce4186870d1a7248e402581612612157c41e885b030e1c44003834d0f060c5c34a8ce480c31ce4129403d801e1c4469c82252472012c089830d0e1a196401e84210e52157c0309240807b003c39c8d39044a48e4025830d0e1a122c70d400f805e196400782eb007a01f414b80a70b82370c2ad893f273223543458725132d029e03e80a72846003c17582970cb202ec46a857b273102ee03e800f05d2029c09a802f007a196405d85a910564bbc6d140bba84615ec0ca40a7805e003c175807d052e00f432c82bd11aa029c34881a7041e02de1b38dc8814f0af446a870b05d60a5c5b0835128ae079403a407d85c6003a01ec00f0cb20b8c01e807d0d22091203ec00f05c6088c00782e3007a099c01782eb052e1c9432c939911aa265c49f403d801e0b8c03e85af05d60a5c32c8729059e23542fd8697273242d401e8323109501f600782e3014e01f413394230cb2420a053c691055e069a03ec00f05c6088c385802f001e0bac171829705d21c9432c871101a613d403e81a70b5a01d41a88561014e23549cc884f0d2e156c440874f1c12032c4a785b5016d029e2d687250c02265c48180ba80fb13d438587250cb20a3c3fe816f054a029c1a8855b0ac24e6411988d5089201f2069c02f001e0bac17182970e4a196414a883d2732218c46a87650c0242d434a82850ed618e205dc4f50e1613f41068946814f1c2c3d487df09ea1cfc027895280fb18044cb80ba80ef0fbc57c400f805e196439489330b8e003c03e8247014e1f741148d5b05ce269413b857707de28c47208e431be6460c03b86910b52330203ec00f0e52171c499802f0cb20cd4123828114621334053822904ee00fc35e884b0fd2356c229844900f9029e123880b135223dc110891c80fb01f42d78729126600bc229870b066a1964123857d001e1c9c1408a31099a171c3f884e107da397c8c991810ac2446c4d28545014d01f63948933005e114c123807d01a609dc4d4803f0891034e19a82811462083c085400f8e5224cc0178659048e160c0078d5b0b260fbc8c189a5045241cc42f860325cd003e32c802f0b061ca4499824703aa171c22985a70456083c1a782910fe21a4438891a702f623541f380d3001d0a4601787291266075412384530456083c2c1871115cd08ae4d28277135200fc10241d58e5224cc01786590e060cd414d8281146216541158e67099a464c270806303a90a0639482e71265029e385891d135e211a051c0a3052100be1848001005d01562d581e3055a1e6a017c309061a029c017829f0d1e015401280871cee372c40f80031a92281c638405580aa029c184802f053e34e4112830d0e1a08b40f38711041e48e432c8101050216ac0918b370cea10341b884d914850dc61fb834d27520c6c9838fbd0f310a06186815d98e23a3440f87db076d04063478d39044a30dc0ae83ad016500be18487290e1a029c14f868f01d600bc5388101275500be18487291a7248e401785930bb60a32017c3090e4a0a0414f80a70e2234e4112822d041e015470d802f07e60ab4066402f869a2b9c2ad86cf005d0a0618680211cee0a021adc725061a31c48ef834704964f9417f43178e721a2c49c8284844701ec5aa41958e220db411140a78612000418b872706120c348fd8225041e48e402587290e1a0a7c34780550cb21c440ca815119ea165c075831b051a1ccc1a685b1014e07ba18dd1a70f064e6a0cac30d23f6083c025870d0cb229c4093833f02a203ac0ca818111ca39dc30e80dc832b07aca3c84d305e606548a84317861200043948055053e0c2418d83170b22157c18691fb041e48e43888725051a03ac39981ef15ce0d321abc12314850c6e1869239018e0bac6b683b70686189c1a3431786120c348fd92390096089470d8a710e1a0154394813f091616540758732827f0dd409f4309853e015439482eb12650a7e02a87290cc90916133883d10ba200441694230e221e0c1229241063236ba14bc3751b650a36186870d0e4a31c403f91df020a187413287330dfd0916a1182450ae6184436d8505063636ba03dc023002208ca030ca4b20ce1b8202ac65f05c6091c02a8061000e196451880770d2201ec1b88d5a80f71c442d487290b8e1c9c32c85850fba032c47b82b3068a23541d0807a844305148ef4077800e1ca42e386590fe2131c1f68221034e241444f8d5b11aa161461b84f50fba01dc3458959223624ec86e893d0b8a027a110c0070e52) (ReplayFast.packedGroup 6 0x19144d2404980f200f402485af020e1c942d782410b2a01b2024c079001e00f411080d305c60122111c1671c8d012627082470e4a16bc385869304460124a078348809313d4385926f028a0ce40248b450dca0bbc3fd42238d26091c39283450dee1eaa03cc079044508a65f98b77043228f2111c03d001e00bc10ec727048e0872017c02f044104ae1e391f314bd01262d7812b00923a6a110c5c919da1384069864f0b2a464210ec60105de297c5ef9366841b4f0497040a7800e029a0d8c2f10f160b8c16e877d14be04ec48588851e6e12dc39282470c861be43738497090a0812083c24709ea1d1c385800705de0b748e781b10ac2041c03641b18de6359c8fe81b0820f13d43a3870b0ac2041c3508497128e10341f281b1a1664522083c4f50e8e1c9c41b81b1020d07fe34480c508ae13544b640a18d121b9c16e8a5f1216115c050888483870af403c813a83771724676919482770bbc12141058e421c2437c86fd0f3d029626680a4807b510401e40b38aca48f2046d0cb064100f60078007007a07fc007800707de49ac2bc91f6807b00f4082808d1bb613d4393870b048e03fc32f8dd5101608ac6828530811b003c0038105007a04ec88a8c3707ce1f746ed85850b4e003c0038a1f0d2e17ec27a870b01fe04c4324808d07f21fc4221806d0166158209dc03d0b4e1c2c228800f000e287c082803d0fba13d42c2870b0e06091c0308601019610348a486490fe21a5415041058e4a0904123800f000e041401e8703027644540dd865f24d616fc27991ad0fe2114c11582e7046a012c22441bb8e2e1c0c50f8697107e16fc935413b801e001c0828717048e1c94381860124d621c42df84f3228a1fd441f83a10d2a0d0c09d8642830f243c633410597c60d94656406d819624c41fa812b0a4100f6007800700da1c0c01e810510e21fcc401800f000e00bc88a82e7030e2eec3d38ca8830f1c0c4878365074a2f5c59a82bb23fd00f601e8105001e001c01784f505ce4454036870310e248fc39d87b725f61ecc0c3834117760e940ed8546830f17ec1b28c6716ba0c1430a81bb0b5e23a2082c007001e287c03684cd0c921c0c439406d920e32ca01ec06d001e001c381923f030e083401e406d820a1654327865f001e1c0c03685af0b9233b40f590e300620efc4cd8a6680db114c3928241048e01b40ea851901fe4ce401683d3038508361b28ca91f6a32b20ffd35f195107664fa83fb0a390416003800f143e1924327810503b20d946268bd683b305f46544105800e003c50f86490b2a1c9412082470e0607640ea88c10a32146c07f81ff026103fe18a80ff020907fe15a8d631262034c1e98ab51b5507662d680d310e50756009894f0dfa4ce20dfc70323d621c418e87f310062d5a0d3c4c72001065651c821c830b28d45d4839d148d055e0ab8b3507222ea20abc39b071e2d4a04cc099005a09ac206815682c313342eb92f50d6d00be3928247005d04fe38b85bb25fe4572099c70308020c74108410b8c92042626687e910961af2073c4cd1459034e66c8c791a4d01c68a78070816b4d1406980e6815f08643058fa7179100f65f98bbb17c61e745d4400f801e00f40088023016a08c469c80af007902d601e8007015f003c1c280ae807b00f400080b50212042c01e855b0b821c0c1b6817102d615ec50a8bcd089a2e6a05ac10b007a003c32c8133016a0dd409f4133801e19640998109007a042c00787290b820bbc16e80d10486242c44285c50b25042601e810b001e1c2c2d381610ab617040c2822f034e032c0ca872709ea1f746ed84db11ee04c403080ff0a9e1f6c2aa834902121cf415c419586da0cba0c2c10b007a05842ad85c10e06029c1b6817102d615bc50b8bd9089a2e720b0c10b007a003c32c837502c204fc05ac6590f160e841d880b502f74e3443c416186da042c01e800f0cb21c0c099865905e20bbc41e824310ba01e43b1800527320c02085c03d0002042a09fce5709bd04ce13684de8217160c0078659021609cc26f410b807a003c085871106da2cb459585b905e24e0a085c36d0cb220f443287eb10b6061c42e803d077a003c19584df181206145cf88fb11fa3f44420945f0b7207640df8879058609fa082c24723bd034e94380048177086405640b581e6034426b82fa815b1c0c16f403d801e196401e8007016a0dcc1ba89e7015a42c456840ad801e00f400380b506ea279c1b980ad061a1c3432c80bb0e4e13d43ee8ddb186e049c1f381b7268a2b6a05dc00f06e600f40038375016a279c388865928562b4a05ac03d000e1964538923902260dcc1ba8ad115aa15ec1a540ad807a001c0078659015a0cfc1b980b510ba20f41ba858115ad02d63818375284e29fa056c03d000e1964538923902260dcc72c883d10ba20041ba8ad11b7e2b52053c7270fba376c0988315028a4a0a01ec583001e196441e803d10b901f641688010a06142c36d8612807b1f0ca1e402f8cbe19ba007c00f000200bc01e800f000e029c6e58b66805f01f40078d39044a083c91c804b061a1c34017865901d60d44056897b0bf218443d888630b0620f2056c729015901f60078d39044a48e4025830d0e1a00bc32c8127118203ac1a88b44807b003c000800f1a72083c0038711007a1a4403e403d801e34e491c804b000e))) (q (ReplayFast.packedGroup 6 0x3c40ef8c4501b64f4c06e80ae81e348dc2c780e7808a00bc2d780f1078e0ec417d80e501ce06d2078c02f008a1dec05040e7a49e04940dc403f81b600fa028d2371b5a1c84384831511f200ea022d21d005e36b472983d1008a039c078801d04da191402840f1826a084c734821504ba074c3e28e8e81cf0114017801d1b5a48dc136855b0c8a1dec078805186d20d52022c3d11b5a48dc00e8709008a00bc09a8c451ca609b4117855b0c8a163c07f85990ba205142a083c70762060c19e80b51a0213e42fc80e500a20f9c5354045805e31146d692371ca6156c3bd898701ce4a5c1e383b105f60394022828b00ca35b4208809281cf00bc07340ff93be39a410c8a9518ee0012078c2131cd2074c07840458b9208bc02240e7842639a40e980e681e31c0c1098215042e4574594401da43a007201bc16d006d01262c783f7005e29f432a856b009202d2073c26d0e06084c8548a8281b334cc77a4045833201144f785b913d902860ef83c5007f083462293d2803b1ce4017822f246e36b43908709007e0e1c270860101421dec00e8e53015e0f1c05a80d901ce016c04440e787ee19540ac40d987ee08bc109856b0caa1e14266854c815f036c0ef83431a2a4cfa00ec0a10c0200fc1c387391b5a00bc3118629003a31149e988a303be0cdc1e340a18e1248dc39c8601007e1c842c787ab0142041487e820d0ef20ec405781df01ca34647ec40af8c022f7c06880d90c85028639c803f246e163c3d587090c0200ec0178c45104e4f4c0ef924f1fb1022685f82571da5016e0ad816d1d5500fe38492370e721804390803f01e21c2491b87390c0200fc01783d11b5a311439093fd00b602bc31080e7078d016e05083c6807f1ce43908709007e1dcc082820a807f1c84300802f0e7248dc2c78c450e12016c1e88dad1ca6143c1e3803f011218842e88065012503c6189824903c1039e05a84230b96208205ac53914b102be30086431ab21a12050cdad0e421c2401f40898c02075c3a886430e8602161458532807f180439c86230c5235543429105188a4fca01dc027002600a427e8d750b1d00be0078007005e00440108fad124a171c4b3803b1b8622ac098811905c6020400880850046020c13d823503323fbc7e78381078a3fc201dc00f005e3eb44b389c9000e171c17180070b8e249413d803b05e2277201dc38f001a1c0c01f80ac805f00bc003800f007651040c3838d071e2eea03cc649190900f632480e680770b8c0178fad000e003c0ab402f807a0bc401e802f000e003c3818fad0076078c3c585ab05de0b8c1d0923f0e764bec3d687b300f2044ca0b81b3011205d4057812b0142090a057c31d0ace03c203cc2e30e06001c91f87ad10e21edc3c387cf0b82156c03c812b0386028408380ae80f30b8c381923f25f621c43db87870f9e01e45a98a77017501e6177878b074217042ad82e30ace0ebc0ba8219050e02845b981b11b7e2db2035c7b90f6a0a2497d82a3033a159a01dc03d05c63eb4003800f0e0600ec91f87ad025601ac12a8119148e29d45fd8a0a80d7003c0038fad00761c0c43887b700d601e408a843280f31c0c43887b7015e0fbc05a406b9f5a003c017803b0e06001c91f87ad10e21edc05380ff00f201ac08ac219075e29da03cc703247e1eb405d806b800a2ffc5fd8ba880773eb4007803d005e0ef4003824f0e060cac39c8079022624546ed870b10e21c9412386010fe609043cf86fd040a0f9ca2e89a50c8a01ac535831d007617f42ff8923123e0ddc51187bd022a1d5a03ccfad02d6003c003870310e21edc057857900f105ae7d6800f005e001c38180a710e21edc0b58a2317522f8c29a8bea82d71ce4123870b014e1804392879f06061c0c18f821901ff2dcc5058b530a6a2dba035c7390e4a091c30090fd0dfa029c12080070c2e0f9c102828b05de4ff419d8332805f00f4178803d05c600ba01fc16702d642ba017c02f007e001c00787031f5a48fc3d680ff00d60474095c00517fe2ea45fd8b3480d701ac67e934319f503fe38188710f6e1e1c3e7800701fe02ba083c50b16ea0fc490490ba81ff33d4065c3ef0a1502be5eb8c7d14c22db2017c03d043a00ba04cc31527c501e61f78400809317e4535402f807e003c02485c9115e157c2c88ced1cc607b40174049915e16442af8007026a24542e48ced202901167fb81691de900fe7d6803d05e201e401e800f009200fc05784f5048e1c9438582e302560ec406591df12221bdc189831501320fd422480450556190c2078a5e81971c0c43887b7015e13d41238725000e051419c80cb1c6e21d4089813123f201140258541045209dc15586450c8617e417090232725032e123800707ce0fd405a89db0c8a1f4c92b40af8e4a090412385ad0b2a032c0ea88c1005a03fc0ec403f85c6088406984e10e0648fc3d6876310fa091c0038107007e1cfc09583a1076209144888253015e19149bf829d14ee4ecc34a823284a71b542fd90710ea509161d0870b09ea158412381070e0648fc3d6876310fa001c52c85f9015e19149bf829d14ee08cc34a863d0a82103c3ef84c1131508ce3aa933d04fa4f6a057c703247e1eb43b1884b10e21fcc05a82e1015e4e4c5be82c116c900fe34984f50e16001c28f80ff026200fc3728744820f001c1f3835f016a) (q (ReplayFast.packedGroup 6 0x1cc432292250b16156c04883ef2436096c7068805109a1ec42d485eb0c2e0fdc12e8e5300b902be00e8721244a162c39880910e121c0c06f80b70efa0b6472980a9035616641fb8217271e174a035c721244a00bc2c5809100d60c3406e406b8e421cc432292250b16156c048802f01fa041403580af042a037c2788c6307de03c46ef8db4822b09e40d786b881bf0da406f40fd8e42489439886450b16156c048826d0e06313405bc0b706d22f3205bc369142a2e6c29a8bca812f007439092250e6200bc322858b0122025c07e8d39041e041c1668115016e2be208ac19b0a56042e40287b1214d02de01780b715ed041e39092250002162c1ad40fd8e424894186858b0122037605a8e2c812f007439092250b16156c01780fd01ba0b3408388ff015e025c278921b000a0d9456d41078e4248942c587310e121df416c8e53015219541fb85d281bb007439087310c8a48942c5855b012200bc38180dd0e0631341698379152e278429a8a8e81fb1c843988645244a162c2ad802f01fa041404b8c61189904163c5877d07624b0207ec02f0e42489439886450b16156c0488e570e06313406ecaf113d62bbc29a8abe815f02bc1b4836f176102be56a83651531025e07e8a9480ef21fc1df8c86809316ec713403d9a720c340f58c71012e0d2200ed1c30e1201dc00e8d39044a08b418680dd084248e40248001015e00f43908731020a044c0178645238e156c1b78c851961037601e80af00ee34e4000820f00921c842c787350c8a0dbc06e410586de328a01ed1c3003a01dc02480af115e1c8439887091a720894116830d084248e40178001041e044c32291c70ab600f40828c8506de32ea082c645266500f601e80db86de329a01ec03d261902be017801d009201dc0578d39044a08b4107923902260c343848af307de15e428588050f6235ac58881e70b1e1cbc06d40afa386007403b802f009200040578105247234e411682250b3a03ac1ad86750bba076c2698999217206a493b8404820b03ac69c9239061a1c84384858f0afe1cd4399828d03de196c0a984e11aae072207ec36515a101de3908ddd00ed037e1b78bac80ef012400e802f1b5a48dc322855b00ee037c0828369179e0fbc2ec80690fca05f4220888f097e131c5e08691070e02a42d894730009037e0178dad0c8a48dc2ad807706d248dc2ad8dad0c8a037c5ea83ef00d2313445085d90fca110415f84bf178e03f4221909917d1037e6d68645246e156c06f84cd26660654034810707ce0fb45de8387029e02a42d88e0302fe115485c9284820f227c22080050fca1f2c3458601070e1fb442982a7177903ce1f787e90fca1fbc220407780ee2a6c5798ac5023a0fbc1c7840080ef01dc54a810b154101de0798af900ee2b2c09940f381be0e3c0858abe80930124538800103d600740758709061a050c0c984f70e4248e409381b71a72083c015848b28f2134c13487310ef60bcc2cf86450b9245441be875b0782317a024d1c3009103c61b78bae80931c8482f801d01ce00bc02488ff01e21dec01788ff009203cc1b78369099a2ebc5cb821b06f64b745d840f3805e23fc024870306d20dbc5d784cd27d903c6390905f005e1c0c3bd80f115222a5c547838d027d03c60788395157503c63c387eb06ca2b4c266927e81cf00bc6d692370c8a156c07380f301e204161b48bf081e303cc0178dad0c8a48dc2ad877b01ce1c0c1b48be100d216ec07888a10b5e213413185fb0b422f1c44680ff02de17243ad40ff909a02a4267928505b649dc14940f3805e36b432292370ab6039c079810501fe223c2d7884d06d202dc00240ffa2a247ac1b4800507da03fa082c703041e085c12e8105111e16bc42680050bf63ec464c882d10762f04338889a820b1d8c4398fb1098e001407fd1a9178103ce3bd802f1b5a191491b855b01ce0da49678e2681cf1dec38180e716262c0c56580f081cf039c0798a9b158a0e3c8a891eb16220fb48d48ae481e71dec38180f3152e2a3c01e80f1072609844f085af109903ce38180f30d16408c01e826081e7172406f838f05a62b043d580a30b7601cc3ad40f18b761c5c8ae88cf25d5039e38180e715362b147dc88830f821d947d88b110d1646a43008ae507da0a9a073c77b01be0c6454b8a8f1532133410d837b25b9037e381902281bb328c6318caa81b72bcc57f8b130c92318a05ac30d1a7248e4094812300ce4ce2057cad102162b7200ec7211bba0072035c36f06d22c8a00ec01d005e0be2024c04906de0da45d9404995360d9456b404580d60eba00ec001243a007201bc22f0b1e17243d584d30dca1664185875a803b011400e802f045e36b43229237077a1c2407380af078e394c62283b10d620bec07980e5006e22bc024805b0b32148c0c7855b0a7a15044da833d016a3f8408980d90a9a02242fc80df038217543088795106620d440d87cf0f66170c6df8b6918ea37c467940498426085410b8b33164e4d1c0024037805e0f1c1d882fb01ca03cc62286b11b5a48dc729822f115e012402d8541136a1a8401b90c71da6107c8614049a46e36b4729802f00921744350856b07de2a5410c8a80809348dc6d68e53078e191439087090a8226d419e86a121ea190c379936f0912012202dc05b1da6057c81740af808a00bc6d692370e42) (ReplayFast.packedGroup 6 0xbc00e893300420bac022802100c2003c00e802f15462cd410a8ba900de00740078bd7005e2a8c39281fb080615e41f780690bb21f9421e4061801e0074017804515462cd410a8ba900c201be176800480c301842d3870b08a20082030c00f003a00bc0228aa30ca20074017893300420bac00e8045001e2fcc0308bd70aea055c6264061801e0074017804515462cd410a80210e1601842d7815708a20d52030c00f003a288c7c0802f15462cd410a8355003a003c5118f810e1600bc5f98739287a208c0fc823f0e4a3a9427a820a808b0084017801d1266003c030806f06d20bac0ab8a8b0432021c57d811d008a0bac322807b163601f4566407b85d601ea043c2eb1516191403d8b1b159a09f403e82f5168201d42cf886f048501f6545827d0bf608644fb8119075e1ee414487c904b21db4576407b8c8a1c9475287730cdd01162d581e3008a1e2a030c021005e0074499800f00c20bac1b48b15151601ac57d406f80de00bc00e893305d60082037c061005e0074007836915164eec57d4061805e00744998021001e0bac1b4870b151601844fb85af08a22b3458d827d07360932030c2190e0604641cd873b0f760ebc5664025873602ea010c02f003a24cc0078025004234ec03085c100de2f5c09a89150cca15e480b406f804a00bc00e893300c21704007802117fe34ec03782bd000a3ec4511870328522ea2037c06100420094007801d17fe00bc5518b35042a24cc0ab85c1144634ec38188d9179208542d3870326c621cc8f58005097e0f9c0ff85f1186e173a030c00f003a00845ff802f154634ec037806117ae15d4999406d8b7212ea030c00f003a00840178aa300de2ffc0368d3b0cca15fc03093eb1c4d01b6007801d00422ffc0178aa300de34ec59a821500da2f5c2ba9363000a18040ab807c80db1c2c007801d00422ffc0178aa3166a085469d8025010e16bc5d482ed000a1ce403d84f50ac2146403683e701a6400203dc021001e00740178aa3166a34ec10a822f004a01ea043caa3166a01bc3818a23073e408a010c369004101ee332864f220d0086012802f003a24cc007870300f600842e089f7073a021c57d83ef075606fa043c5c10102376c183931501ae387a040c9f7160a2b3429a8b0c80430074017800f162a2c740c6802080f70074017800f004a24cc1178a8b04320e6c03d8afb023a1e9458a85c1026a0eec7fa407b805e003c00e8025126601ec2e080811bb61f740398131075619940a2845a81032a2c11783ab04321994433910680f70074017800f151608641178025003a00bc1d58665031a441a012c02f003a24cc0078025010201ec3258097010e2f5c051866507de01a405282e900ea035c6b482d8814b04d448a900b13563a8a051c00f003a020403d8087166a0854017822f0c9619943d18069188a25ac77b40978102003c00e807b0c9600bc012855b0b4e19940438069012e0af400285fb0d2e3ec464c8bc90d22387c60683c91cdd025e325822f166a085411e8ef6810f0da4040c55b005e00740078aa301022bec08e83ab07de2c346df91f70107201418c9390808b2b341d0804481030074017800f163a2a8c01287030e16169c2c283ab0cca2c14040882b159a2c6c38b83050bf63ec442b84f316190206017801d1266003c1178aa3151608640408157010502060f1823d01024322041caa3151627dc08c80ba810305b477b4025803a00942cb407d97ae1c0c108943d234a2dd4425811480d708641cd87a4804b156c017801d001e0eac3328595004a01bc03d806b00c300740078369099a13d4385870317d616e40b0923b0d2a1a5c1c5800500c2028c0c2407b86d22ffa035c00f005e007433283ab004a01ac037c36917e501ae117836917fe2cd403484cd042a3bdca369102804b0074017855b001e2a8c58e8b1500432c3426687030b7248ec1c78acc803b00740178025004101761db8346804b36b400080248043007401787210e620084012c65d16cd00868e180210e42489400e8dc300d6162c041855b012202dc02e80f08043487400e808700fa004401283fd010202fc06484e9091200bc010813700d601ec03781cb05ca07a41b481f080df0074017806e81070da4484407d805e007403e87211bba2d9a03ecdad0cba007401780e700dd01ae00e80bf005e004495180c901020094010808311620d9445c923700d602440a48dc30b16230c44481351b7a10441fe88bf056e0fbc2f288bc80d7007401788b106ca22e445a838f246e156c0068703119201ac45f811d07de01f440487e51046373c05288ad05d6234a035c8c9246e156c05f80112546032406382830ef6231446188eb0b6e07cc0e7915c803b1c84398865d0e4200743988645244a162c2ad802f012e01ac05792390226041c69c82cd041e036c08580ca81b7000498680db0d2e08e2057c01d012e01ac39092250b16156c39880910e1200bc05780df11fe03c43be82d91ca602a41fb87850ba503c605b825f0a0a1ffc90c836917d22f845d385a31441037e00e8091012e01ac05780b70e42489439886450ab6037c07882cd24360da400240f18dd2313206fc01d0122025c03580af016e1c84912858b0e621c2402e877d05b2394c05483f701bb0fbc2e940b789e213bc1b48bd880bb01ac39087310c8a48942ad8c4d0e42)))) (q (q (ReplayFast.packedGroup 6 0x1e1c3e785791b7e3472026c04d1f5a055a026c00d009a3eb45fc404d801a01347d68d0f1f6a33e2026c02f009a070c0d8404d827244bc006813914e6343c64885351a3901160298b18805f00bc028802f009a0bc40224055962e0dac5fb4045805e01140068a18805f00340178053005e00345fc802f001a2c6402a802f00b3003481d4055805e011400682f11a59014e1b48bf8808b0114029800d11c1014e022802f001a348a028c00d00bd013600690de808b00bc897800d165e13343c487870fd615fc2eb85b91a3900de00688e6805f0034017944111cd00be7d68037005e4c5407080731cda004c4d0402f801a36b432292371f5a487400e8b2f005e004401b804d0b1e08bc02283c7188a143c1d880d101ca0144018854d0baa00840e287610a7a24448a44051878e003419e8d7b06d207cc2dc8be4809b408c58b4045a43a00340178011246e2cbc7d6801d0ab6073c0228e4706d213345fb4045a15e2c5a01bc00d005e004490e8fad003a48dc2ad804506d228745fb80f9174500be7d6802f006e4c540708e6d094100de91b8fad243a161c01785af0a1e02841e383b105f600dc01180e50e7a0144a00403b953a2c5c5808707099a16f4584402fa43a3eb41968c45076225ac00692370ab648742c38dad1f5a2d6462285cd003a0114117870900421d6c1e8861d0076003462281490b9a00ba022ca9d158e2c5c4f88707187900c6044825104ba3b52017cb5903e5008e9378d6d0365008606c8d330d9900765f68369161d0046382870717a1003e49d848c801b003c017801d004200c469c820f001a008c0088231039627646e4882d1096235c02289dd05d60dbc4bf4045801a3eba018c03100420c3400e870d005e003c3928045009a29c469c9239024604a433a805302a608940f39361081a0154134924f02de167c231805904960d1416b864280b30edc001844507aa03746ec4053a47204a469c8725061a019c1a2800105ed0136022803100420074017804d00a634e41169239061a31c40008e8d0fb6022c03f4053a4720c3470a93150002040406b404d808a00c4010830d005e38b4392830d1bb6385427a87dd0566161498a8d391b52019c2a78d66808b1c940188021061a0074017800f00a601145388d39247204a405a820f044a044c1b1826519de01640308081009a0d5c0f784d901ad0136038804c80c32c1458d8afb161a158c1f7935480b348e402a8d38808b1c94010830d00c248e41b1824b008a31c402e4045804201bc69c820f061a48e41b182650496018400e800f00a600c4386802f0326122c06b80bd008a02042fd807700b201ec1f685d280f70f9c07a407787e6497c066406f80420c34017806f1c5901c6046805880df0084186802f247234e41b1812f00cd014e392803100420c34386802f0e7218043cf824b0492014c91c80b501820c5c356809e80a7008418687250e721c34300879f04921c3418686ff079a027491c404d86de32a2018c021009a34e4112822d247201dc2ce807100c20c3438680530c8a00c409180c10cea25c41c591630d560ab436383b7080900c60188021061a01dc0268d39045a48e4030815c80a700c4010830d00ee013469c822d0e1a089491c859d003a01bc091897102de014a037c021061a01dc038804d0d1e34e4116870d044a0544107801d00c200bc007806f010202f48a8403180420c3403b804d1a7208b491c801d00c200bc0078a71014607ac03984d30c1a0dbc018406f80de454458d4077803a003c010804d247234e4112807b0b220c341b182650abe00bc030811300ee172467680691ea901ee538809680df2b7c1cc89f680b30dbc64f404d80b21914038806100420c34017806f1b5201ec393804d2472030410181fd068a1aac1db404d80c201bc0178021061a38b400e800f009a01ec107802f00fa008418682b30e061cec3d9923f25f602941b78086814b2b7c4fb8acd16360e24586408798ce37c465e407d814a2a2a02cc071003a0084030830d005e003c03e8727010e34e491c820f0252019c76f834507423a9402c943d05c221f4129408780c201f400e8021061a00bc007806f1c5a083c02682b322a2021a03ec021005e01f40574077962a2b7c57d8077160902be00e802f001e1c0c02680af009a18343818b1503ba457458240af86de32cc65680310ad24572052c36f16b901c60308021061a00740178071014a34e491c804b015e0c343868d3902a64d840b780d6815f019c11882030e4e0d143ba91bc814b007401783ab00e200740108061005e48e41ad8d3900960c3409389db0cca01cc1a840a3824e0602038c01d005e0eac03840979a720c341b182650e1a339c2e48ced0eb6122a038c06100420c3400e802f001e01c45388d39247216442af8113012e01f40a9872506c609942e48ced03761d6c31181ef12720c5c8cb918f0d2e06b41b78b1a80fb1c9405a4071804201f491c8061061a0074017800f06c634e4132872524720c34386807106a2122c0c9803c80e302f469c8225041e48e4089870306b6188c673831722a201c204bccbf1a4e33f403b8d10810f2c6c040c36f197901f6037807b8e4a00bc2358021061a4ce4033804b24720082037cd39004101860008021803a00bc007802111ae0da449240458e060202010c01d005e003c0228aa30ca2) (q (ReplayFast.packedGroup 6 0x16a404391cb091e13549ec80791b320fbc02e40878e7a1d0403c4065802650d401b8081008e016417788191bb6007c6f9806500fe0034043809505c626da03ac013286a00dc040804700b20bbc00f808905c601d2044c013286a00dc040804700b2007c17182f10b5250d4006808b06a6315c6288a5f0b8a07fc6158c4701123152045c2f1286a2fe45ff8a5f0b5200342e281ff18562fac0028089a6a6018203cc5a9001a05e4232857901120d4c0028bff00f22fe2044cc5518ae01e46284075801a26dc03f80b1010e025403280751bb6058c0b989631ce5021e0069233179101d600680651bb616144b18e8702be3e1a032c9151b81016600682a927f600341548058806f004ca1a8001008d004e03a8001002500d600687808027020449b8075010e0d4c1ae8aa300260b8c59a4013810e020449b835317c6007c03f801317ae36dc5f185bf17d5004e14c8089003e01d449b808706a602045f1856d17f205041ae8aa3001a0bbc1788bff00ca499c98980ab006e004c1fa814b0c9200d2032c937010e0d4c040807506ba2a8c1788bff17f22f8c0a0800d011601945078649211d019649b808706a6020403a835d15460bc45ff82ef17f22f8c0a0801f00fe0034324814d00ca3f2c0b481971d7e40b413789bd021e08aa032c01f00ca206401a85ef0905022e0438081126e0d4c5f18141001a19240a68f88811324dc040808706a6007c03f8bc9012a2fe4897839f17c630443c3880d0f2206843598bea810f020400f893700fe01d40068b9502320da455c8c51001a2e5417189b7010e0bc462b4087873a192405d408181020d841b6801f001a06945c74081800201d203fc07f06a60d841ae8a23000e27da03fc00d14660db41ba8a0d000e278a03ec00d14f60da458f407b823604645c34077971216fc5c54075926e011a00fc937001a007c023405d98a20d4c5fc404780ba011a02bc00700ad01c60cf805480df49b42a5880702ed01b610a864b05d9015e00681a2805700ac02b835906ba0004569406197ae00341a98c3e80bf21542d9405d800e015202bc35d06a62a5a015c00d155a00341b4836f1712000460c4015802a03ea014cc570476313a001c0170056017400187811ace1bcc3758739002e00a4015844323fa24ec3b885d31bce105c1a886c30c85000e0158781002e017400192f71acd000e39c80572842000c165928880bb038495180c501da4994202403b8b7e00ea02ccab906a62a8a02ac00d03a1014600681cf00a24c54019405180e6004c0a3404da222095c78f4047801a48b2022c2272799010662a8b4318260e44315403f843208545ca8007157100f61da8002806f376c24082051a8a4c3c2f785d0805f0034953402d808e21141184023800e4c540708075064e03a4086401d81de0bfa008caa702822b4a006c011001a00744ba80230002244a011c36d06d2274c7d688cc803b0d941b78913000e2332008c011005a34e401f8727061a0c94025873f000e0034039801d004602448e1877b244a0d6c022822502a61034017835701524be4942402f87ee13846f3402d807e0044186870d26c21c9c003800d003a008c04891c3006e00bc051804b008a08940a9802d0592186c026941b0c3a156c020836f007a195c65b4045801a0044003801d0046470c17c404195b22c3c4f88af5162e1c144a8403f8e4a004400e9239061a0d8c1258d6d00b900de69c8010805f48e4008402399922c641b78cb8803b0004008c011007e003400e80910089007601f800d003a36b4022401d807e00340228725002200fc017800d0e1204e401b922500a201642ad80230e7a0b6400e4023801a04e402c855b006e01042d593c503c6394c01181bc8083014400ec89905a222da008c03f001a239c008803f005e0034022800d003a36b491b86450ab64874020805f01ee045c2dc805480bf36b400685b1111a03fc02f805524ee000c14792010b723faa02fc0a90b624a12020cb1706d22fda005c00b03ea104c0c890a10322362c7ee403b9e9e1a0420f842b22f1004601f800d11ce0104006803f003a00ec006805f075607dc006801105a2137c68e8c9114e633e4278806c80bf00341689237113201442ad869b00ab2f941b48b08807700ec01f800d0ef6011602f8044807700fc006803b1aee01540b28d16807700ec0068d0f001a348c2dd8a7317f20e74696912f01650166580836917b900ee01f800d1b5a48dc2ad82d1003a191401d836917ee01245ee4053908248a46df404d8e4e0262020c2eb005d00fe0069441005e0b8c46e402f807e003486f800d007e017c017804d027600fc026802f0cb2003450284df00a60c1c2bd804080a700342b78c8a809b00fc0178659066217043c5855b05ba0e84485817a80830db45e8403f809a00bc006803f0122011201fc04d006e0034022802f001a36b491b8139243a19142ad8b2f007e0414028805306d22fdc5e18c21143900fe90e802f020a00bc2d4800d02720144597921d1b5a1c241178899026a014c02c873d007e0f1c72980d501ca17441b49469067a010450e403f83ca00fa02cc5a91b5a1c2472984bc80a72c0417e89f080a32bd41b48bd0809b0034026944100b22fe2026c00d005e01340488bf9225e055c02882ef05ba297c2e2824312162212028c091001a29cc0538cf9023e) (ReplayFast.packedGroup 6 0x93c00680e11cda04844d58073262a4c84728946d002e008c010800b06de289a001c001001a0054048802f049e00a42c58041004a000c004802717ce0fdc01680691dda094477f4009802a0004048802f00060024013d21d0055000e127800d007a000c01385bf1fd50026000800d0052487404e820f004a093c00a858b00820ed47538be7005a013429f8099001100b61f5862c8057000412782f8804b000400a8091005e093c014858b004a1cb4386800d029a18a430e802b006200b437e865b23f6513c02580c3019e374403385cf278a009c0e3803a806300f4001866b099214b47f5402d849e00a400680250e5a1c34218402b804a0244396858b0c5200340a680010e1a4fbc19286f7061e081c1948ea7005616ac016821f0bde00e2015c6790ba100a6000824f00e1005600a802b0052093c006921d013d00be006836f183100ae127836900ea0162014c015049e01544098657049e003401584cd000a0dbc0348c1f0e0600a40208c0101f2289c0c48209125500ae006836f1839009e00a80268053133432b857101e5009e006836f06ba306a010c3271bc202e200fc001008900560008005803e0d4c1b080591f5a001400f835306c2016400a819f0ab600840468027152e2a743248048804f00540028021011a007c1a9836100b21c7c3bd8731152a19140848a9c8043007c1a98361243a0162002c01f06a60d8402c8015011202440108a97033e156c002880d0d662a62002c01f06a60054010836100b22a74044819f0b162a542ad8091152e010c322882d100247d444e84e7152600141c389e08043010c00f835306c2198402c401f8042007c0cf855b004a191400a800d004e2ac490e808d15660424555877b00922ab2013c0210cc2009200fc021004a198400a8021003e0034012819f0b16009c08e80910e0e19145568db91566200c631831910e1009e3308aaa8043007c1b68047004200a401385c1006100a600f836d001a018401280470cbe00a4322802f099a00ac1c78c1280571c1c4394021803e0db40068061004a3144023865f00521c1c322855b004200ac0178595099a021c042839b044602ea015c01f00c20db40108585004e00ac018c07f01020464012800d18a2191401f80ac8057011c012800d05c6078c0a6803f04ea09c402d402780c2011c1cd82e3010900862ad836d001a00946288645187e0fbc6f18083189a314200fc015001a2a347d6803700b10056127823d06d2093c018801500ba078c0448061033e156c1ae80250c8a0034034801f0b1e16bc013802b00422e145c784c307da17ec4a28005109a01f2010c24f002a0d741b4800d170200845c740278b9201dc3ad402186d2093c0308387000a1c241ae800d24e6018c5c9806d00f9007e034801f06d2093c018801500ba078c0448061033e156c1ae80250c8a00342c38b8700422e141c38005171e32140458155099200aa010c645012a1f948fa8b8e803f0da41278031002a01740f1808900c2067c1ae800d0e92051c0138035003e3e8c010405d806201941e3402b899a13145c99273170900561ae836900c2067c0068a0d002a00ac2e88069029a161c2c4807b0112074c747402b802a0d74012836900c2067c006806900ba47cc044802b0b0e01ec03590b91726133474e406b86ba018432e802480bb2834322855b0b12162c2f2814d17122e1c03d84e700d620143df8471087900ae1ae802500c200340a6865d06d202241ae800d2172236c5c9401580c2067c09a802b002900c6006805c8057018409a858b07a100562c3800d18524c5428980150b1606f403c802b001a0da41ae8089141a074c4938781055e00c2015c079262a161c0068c29037a162c01585130a2a0a2c493888d28fa0ac4270809314021dac0f984670b7e2b8a03cc587001a30a498a858b0a26145490e850f188a01e404940878ef602060408046810b00dc043407b80f628ac08e8a0c80f30214208405780f2015c01b409f811a02761ae836f1845026632483ed034d025e1ac8ace80f300343948078808b003402240958afe0afa046c08d15ba0d6404a408d811a02560068ab6811b0d4c0008aa081171944088408981162fcc7d6800d0111022e3948bed001a0b54252408995360d745c6402f805e016202ed2b7278e01741ae8b82810f00344db408185c6018201fc03f168501e616a804680eb1ca403040378e5200dc023406b9d4214b4745405d86de4f1a01fc03f18a10166023805d00b1018602380598002016202ec00717f200340038b9500c22ea40ab83a90e061c6402e800d000e2e545d480650e06011c3c5807f0ece2faa032c00d249501765f9915517d5010e0128013126e0d4c1b0835d17e6001c58a4025802600340128043126e312a021c00d06da062c0038b8c8083003460b836f1555009649b800d008e009416a8057006d00960238001001a314402c8b950086315c020802500c22d0a012c6010e721c0c006803f073601ac3b1873b187e208c3dd805d02ce05c418f802506061b64a2983ff0b76310a020c065001a315434b85fb0e060102032c05900c30b8c023405d801a15fc4208c46808701641788046806f003416a9384803f16e45c54013806e004ca1a800d0102224c0099435006e0204023805905de007c00680751be620648e78ddb002e010c48a806100ca))) (q (ReplayFast.packedGroup 4 0xd646418aac802f00bc003801700a2017c8194017805e002c00081cd00360b140f5812d0b1d004e00083b4801700bc000800d076a0034005400f829a0082005c01f00160244003800f064a14ec010400f803e004c00582250122001c61480290b1603ac01682c500322f9c2a5800f0006005a009c01f00160244003846b0296004c010c01b10aa00ca009c00b000e487c0098028802f195409e4013803e001c048800b01d600b400f80070b1611ac6d480130e5a13fc012400b800e00040068017003e0244006801d00020ed407580070006008400c801b00161dac01883d3004e119c2448097155100c60008411019237844e6401d829630a418883268017007c00580070002003407583b5126e000c32e801d0041002e00f800b000e000400680eb076a24dc38e80030122031c061814d0042006c33c8675011e190a005c01f000e000400680eb076a024401682c700161ad4162402f800200340038016805b000c11b800d154a1112015c77b003d00a60038070804f038c037401f80ae007c002400f87ee013c04d85a90d22003a005c00b1cc1009600582008047000c558835915ad008655282c4802f000c5524015800a0004006800700062b541ac8aae80171c34002400986b200140038ad100070d74002824f00c2000c00a80910002) (q (ReplayFast.packedGroup 2 0xbc00580070012008c2ba80110c1a07ac0758ed702d2004a008c00700160004011800f005600242ba83b5005e03ac00881130246051c16281cf0027014c00a401181d600041da802f064a040c00d400980120102007c013002200bc0038c29001e0072008c001000600bc00580070046005c0ad81630022) (ReplayFast.packedGroup 0 0x2800d00020ed4007802b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41543 : (runProg 6 (evenMask 217) (s41543,get4 s41543 0) p41543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h88 h93 h94 h100 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41543 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z7143,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4929 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5418 u93 93),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6404,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,Z7274,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,Z5063,Z1038,Z1038⟩,⟨Z1963,(R Z5552 u93 93),Z1963,Z1963⟩,⟨Z2769,Z6724,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z418 65),Z4262,Z7552,(R u65 Z418 65)⟩,⟨(R u88 Z1234 88),(R Z5159 u114 114),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2145,(R Z5792 u109 109),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6811,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z621,Z4514,Z7810,Z621⟩,⟨Z1461,(R Z5313 u93 93),Z1461,Z1461⟩,⟨(R u12 Z2261 12),Z6076,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3427,Z6909,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7176,(R u65 Z28 65)⟩,⟨Z891,Z4949,Z891,Z891⟩,⟨(R u36 Z1826 36),Z5439,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u115 Z2645 115),Z6476,(R u115 Z2645 115),(R u115 Z2645 115)⟩⟩,⟨⟨Z288,Z4096,Z7302,Z288⟩,⟨(R Z1101 u54 54),Z5085,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1993 7),Z5608,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2848 u51 51),Z6745,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z465,Z4306,Z7607,Z465⟩,⟨Z1322,(R Z5194 u93 93),Z1322,Z1322⟩,⟨Z2188,(R Z5835 u109 109),Z2188,Z2188⟩,⟨(R u121 Z3048 121),Z6849,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4576,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1553,(R Z5333 u93 93),Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),Z6160,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3503,Z6934,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,Z7200,(R u65 Z64 65)⟩,⟨Z945,(R (R Z4973 u93 93) u114 114),Z945,Z945⟩,⟨(R u36 Z1844 36),(R Z5473 u109 109),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u115 Z2664 115),Z6622,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R u71 Z319 71),Z4154,Z7403,(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z5106 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2035 36),Z5708,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u88 Z2908 88),Z6763,(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4348 u114 114),Z7659,(R u12 Z503 12)⟩,⟨Z1387,Z5219,Z1387,Z1387⟩,⟨Z2224,Z5950,Z2224,Z2224⟩,⟨(R u126 Z3204 126),Z6868,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4650 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1618 28),Z5366,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u63 Z2420 63),Z6240,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3589,Z7045,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,Z7235,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z990 28),Z5018,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1922 u109 109),(R (R Z5515 u93 93) u114 114),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u115 Z2701 115),Z6688,(R u115 Z2701 115),(R u115 Z2701 115)⟩⟩,⟨⟨(R u71 Z361 71),Z4204,Z7476,(R u71 Z361 71)⟩,⟨(R u88 Z1217 88),Z5138,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2077 u100 100),Z5748,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6789,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4406 u93 93),Z7778,(R u12 Z555 12)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5261,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2245,Z6008,Z2245,Z2245⟩,⟨Z3326,Z6884,Z3326,Z3326⟩⟩,⟨⟨Z799,Z4905,Z799,Z799⟩,⟨(R u65 Z1703 65),Z5387,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,Z6316,Z2484,Z2484⟩,⟨Z3649,Z7069,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,Z7149,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z4934,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1802,(R (R Z5423 u93 93) u109 109),Z1802,Z1802⟩,⟨(R u121 Z2551 121),Z6428,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,Z4052,Z7284,Z247⟩,⟨Z1047,Z5069,Z1047,Z1047⟩,⟨Z1972,(R (R Z5564 u93 93) u109 109),Z1972,Z1972⟩,⟨(R u126 Z2806 126),Z6728,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4276,Z7569,(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),(R (R Z5166 u109 109) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2161 u46 46),Z5799,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6815,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4528,Z7825,(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R Z1471 u61 61),Z5318,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2274,Z6096,Z2274,Z2274⟩,⟨Z3446,Z6915,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7183,(R u65 Z32 65)⟩,⟨Z902,Z4955,Z902,Z902⟩,⟨(R u36 Z1830 36),Z5455,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u115 Z2649 115),Z6492,(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨Z293,Z4114,Z7327,Z293⟩,⟨(R u88 Z1106 88),Z5091,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u71 Z2007 71),Z5615,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u115 Z2857 115),Z6749,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨Z483,(R Z4316 u93 93),Z7614,Z483⟩,⟨(R (R Z1340 u92 92) u94 94),Z5199,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2200,(R Z5857 u114 114),Z2200,Z2200⟩,⟨Z3071,Z6856,Z3071,Z3071⟩⟩,⟨⟨Z689,(R Z4590 u109 109),Z689,Z689⟩,⟨(R u63 Z1566 63),(R Z5338 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2388 126),Z6176,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,Z6940,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7209,(R u65 Z68 65)⟩,⟨(R u115 Z958 115),Z4980,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1885,Z5490,Z1885,Z1885⟩,⟨(R u36 Z2678 36),Z6636,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z326 71),Z4164,Z7409,(R u71 Z326 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5111 u93 93),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u36 Z2043 36),Z5714,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2916,Z6767,Z2916,Z2916⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4360,Z7668,(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1391 u92 92),(R Z5226 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2230,Z5961,Z2230,Z2230⟩,⟨(R u63 Z3229 63),Z6872,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z722 7),Z4668,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5371,Z1659,Z1659⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6260,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3609,Z7049,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3868,Z7260,(R u36 (R u12 Z161 12) 36)⟩,⟨(R u88 Z1002 88),(R Z5032 u109 109),(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨Z1928,(R Z5532 u93 93),Z1928,Z1928⟩,⟨Z2735,Z6700,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),(R Z4224 u109 109),Z7493,(R u71 Z365 71)⟩,⟨(R u88 Z1222 88),Z5144,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2081 u100 100),Z5757,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2953 121),Z6794,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4426,Z7785,(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5270,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u12 Z2249 12),Z6022,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4910,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1720,(R Z5394 u109 109),Z1720,Z1720⟩,⟨Z2491,Z6336,Z2491,Z2491⟩,⟨Z3656,Z7075,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7161,(R u65 Z20 65)⟩,⟨Z871,Z4939,Z871,Z871⟩,⟨(R Z1813 u100 100),(R Z5428 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2582 u54 54),Z6440,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z264,Z4062,Z7291,Z264⟩,⟨Z1072,Z5075,Z1072,Z1072⟩,⟨Z1976,(R (R Z5575 u93 93) u114 114),Z1976,Z1976⟩,⟨(R u126 Z2818 126),Z6735,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z436,Z4286,Z7597,Z436⟩,⟨(R u121 Z1271 121),Z5174,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2173,Z5814,Z2173,Z2173⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6821,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z653,Z4544,Z7843,Z653⟩,⟨(R u62 Z1509 62),Z5323,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2291 u76 76),Z6112,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3456,Z6920,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,Z7190,(R u1 Z36 1)⟩,⟨(R Z913 u114 114),Z4962,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1834 36),Z5460,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u115 Z2656 115),Z6584,(R u115 Z2656 115),(R u115 Z2656 115)⟩⟩,⟨⟨Z297,Z4128,Z7367,Z297⟩,⟨(R u88 Z1118 88),Z5095,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u71 Z2016 71),Z5634,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2875 u127 127),Z6755,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z487 u76 76),Z4330,Z7621,(R Z487 u76 76)⟩,⟨(R u28 Z1347 28),Z5204,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2210,Z5874,Z2210,Z2210⟩,⟨(R (R Z3119 u92 92) u128 128),Z6860,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4614,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1584,(R Z5344 u109 109),Z1584,Z1584⟩,⟨(R u126 Z2394 126),Z6208,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,Z6965,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3830,Z7220,Z87⟩,⟨(R u28 Z972 28),(R Z4985 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1895,(R Z5497 u114 114),Z1895,Z1895⟩,⟨(R u36 Z2682 36),Z6652,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4176,Z7456,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1171 71),Z5117,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2049 36),Z5723,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2925 u128 128),Z6774,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4380 u93 93),Z7676,(R u12 Z547 12)⟩,⟨(R u28 Z1396 28),(R Z5232 u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2237,Z5976,Z2237,Z2237⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6876,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4686 u114 114),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u1 Z1678 1),(R Z5376 u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2454,Z6276,Z2454,Z2454⟩,⟨Z3614,Z7055,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3876,Z7264,(R Z190 u100 100)⟩,⟨(R u88 Z1009 88),Z5040,(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5539 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6713,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4244,Z7499,(R u71 Z369 71)⟩,⟨(R u88 Z1226 88),(R Z5149 u109 109),(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨(R u57 Z2089 57),(R Z5768 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z6800,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z4440 u109 109),Z7793,(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1412 28),(R Z5285 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u36 Z2253 36),Z6032,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩,⟨⟨Z811,(R Z4915 u114 114),Z811,Z811⟩,⟨Z1729,Z5400,Z1729,Z1729⟩,⟨(R Z2501 u128 128),Z6356,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3666,Z7086,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,Z7170,(R u65 Z24 65)⟩,⟨Z882,(R Z4944 u109 109),Z882,Z882⟩,⟨(R u36 Z1822 36),Z5434,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u115 Z2640 115),Z6464,(R u115 Z2640 115),(R u115 Z2640 115)⟩⟩,⟨⟨Z269,Z4082,Z7298,Z269⟩,⟨Z1076,(R Z5080 u109 109),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5598,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2829,Z6741,Z2829,Z2829⟩⟩,⟨⟨(R u12 Z452 12),Z4299,Z7602,(R u12 Z452 12)⟩,⟨(R u28 Z1299 28),(R Z5181 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2183,(R Z5821 u109 109),Z2183,Z2183⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6825,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z663,(R Z4560 u109 109),Z663,Z663⟩,⟨(R u62 Z1516 62),(R Z5329 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2306,Z6138,Z2306,Z2306⟩,⟨Z3491,Z6926,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,Z7196,(R u1 Z42 1)⟩,⟨Z938,(R Z4969 u93 93),Z938,Z938⟩,⟨(R u36 Z1838 36),Z5466,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u115 Z2660 115),Z6600,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨(R u7 Z306 7),Z4140,Z7384,(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5100,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z5641 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),Z6759,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4340 u109 109),Z7653,(R Z492 u76 76)⟩,⟨Z1379,Z5209,Z1379,Z1379⟩,⟨Z2219,Z5918,Z2219,Z2219⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6864,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4633 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5349,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u63 Z2404 63),Z6220,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3568,Z7022,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z7226,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z979 28),Z5005,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1903,(R Z5510 u93 93),Z1903,Z1903⟩,⟨(R u36 Z2686 36),Z6668,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u7 Z338 7),Z4192,Z7468,(R u7 Z338 7)⟩,⟨(R u88 Z1209 88),(R Z5121 u114 114),(R u88 Z1209 88),(R u88 Z1209 88)⟩,⟨Z2070,Z5736,Z2070,Z2070⟩,⟨(R u57 Z2941 57),Z6785,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4393 u93 93),Z7772,(R u12 Z551 12)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5241 u114 114),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2241,Z6000,Z2241,Z2241⟩,⟨Z3321,Z6880,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z776 12),Z4716,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u65 Z1695 65),(R Z5382 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2476 u46 46),Z6288,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3620,Z7061,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,Z7269,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5057,Z1023,Z1023⟩,⟨Z1954,(R Z5547 u93 93),Z1954,Z1954⟩,⟨Z2761,Z6717,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),Z4256,Z7535,(R u1 Z398 1)⟩,⟨(R u88 Z1230 88),Z5154,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u121 Z2119 121),(R Z5777 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z6805,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z609,Z4456,Z7800,Z609⟩,⟨Z1449,(R Z5300 u114 114),Z1449,Z1449⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6048,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3388,Z6898,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z828 1),Z4921,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1760 u100 100),(R Z5406 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2507,Z6384,Z2507,Z2507⟩,⟨Z3675,Z7101,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,Z7145,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4930,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5420 u93 93),Z1765,Z1765⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6416,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,Z7275,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,(R Z5065 u109 109),Z1041,Z1041⟩,⟨Z1966,(R (R Z5559 u93 93) u109 109),Z1966,Z1966⟩,⟨Z2770,Z6725,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z421 65),Z4264,Z7559,(R u65 Z421 65)⟩,⟨Z1235,Z5162,Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R Z5793 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6812,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z623,Z4516,Z7813,Z623⟩,⟨Z1464,Z5314,Z1464,Z1464⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6080,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3428,Z6911,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,Z7179,(R u65 Z29 65)⟩,⟨Z892,Z4950,Z892,Z892⟩,⟨(R u36 Z1827 36),Z5440,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u115 Z2646 115),Z6480,(R u115 Z2646 115),(R u115 Z2646 115)⟩⟩,⟨⟨Z290,(R Z4100 u114 114),Z7304,Z290⟩,⟨(R (R Z1102 u24 24) u54 54),Z5086,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u7 Z1995 7),Z5610,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u115 Z2852 115),Z6746,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨Z472,Z4307,Z7608,Z472⟩,⟨(R (R Z1336 u92 92) u94 94),Z5195,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2189,(R Z5841 u114 114),Z2189,Z2189⟩,⟨(R u121 (R u115 Z3058 115) 121),Z6850,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨Z679,Z4578,Z679,Z679⟩,⟨Z1554,(R (R Z5334 u93 93) u114 114),Z1554,Z1554⟩,⟨(R (R Z2318 u46 46) u61 61),Z6162,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3505,Z6937,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7201,(R u65 Z65 65)⟩,⟨(R u115 Z947 115),(R Z4975 u93 93),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z1871,Z5479,Z1871,Z1871⟩,⟨(R u115 Z2665 115),Z6624,(R u115 Z2665 115),(R u115 Z2665 115)⟩⟩,⟨⟨(R u71 Z321 71),Z4156,Z7404,(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5107 u93 93) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2036 36),Z5710,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2910,Z6764,Z2910,Z2910⟩⟩,⟨⟨Z519,Z4354,Z7661,Z519⟩,⟨(R Z1388 u92 92),Z5220,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2225,Z5956,Z2225,Z2225⟩,⟨(R u126 Z3207 126),Z6869,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4652 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5367 u114 114),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2423,Z6244,Z2423,Z2423⟩,⟨Z3591,Z7046,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z7257,Z141⟩,⟨(R u88 Z997 88),Z5019,(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R Z1923 u109 109),(R Z5517 u93 93),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2710,Z6690,Z2710,Z2710⟩⟩,⟨⟨(R u71 Z362 71),Z4212,Z7483,(R u71 Z362 71)⟩,⟨(R u88 Z1219 88),(R Z5140 u109 109),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨(R Z2078 u100 100),Z5750,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2949 121),Z6790,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z4407 u93 93),Z7782,(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 Z1405 28),(R Z5262 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u12 Z2246 12),Z6012,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3331,Z6885,Z3331,Z3331⟩⟩,⟨⟨Z800,Z4906,Z800,Z800⟩,⟨(R u65 Z1704 65),Z5388,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,Z6324,Z2485,Z2485⟩,⟨Z3651,Z7070,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,Z7150,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4935,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u115 Z1803 115),(R Z5424 u93 93),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨Z2570,Z6429,Z2570,Z2570⟩⟩,⟨⟨Z259,Z4056,Z7285,Z259⟩,⟨Z1049,Z5071,Z1049,Z1049⟩,⟨Z1973,(R Z5570 u93 93),Z1973,Z1973⟩,⟨(R u126 Z2807 126),Z6731,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4278,Z7572,(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),(R Z5168 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2162 u46 46),Z5800,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6816,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4530 u114 114),Z7827,(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1472 u61 61),(R Z5319 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2280,Z6100,Z2280,Z2280⟩,⟨Z3447,Z6917,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7185,(R u65 Z33 65)⟩,⟨Z904,Z4956,Z904,Z904⟩,⟨(R u36 Z1831 36),(R Z5456 u109 109),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u115 Z2651 115),Z6572,(R u115 Z2651 115),(R u115 Z2651 115)⟩⟩,⟨⟨Z294,Z4116,Z7329,Z294⟩,⟨Z1108,Z5092,Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z5618,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u115 Z2858 115),Z6750,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨Z484,Z4318,Z7615,Z484⟩,⟨Z1341,(R Z5200 u109 109),Z1341,Z1341⟩,⟨Z2204,(R Z5858 u114 114),Z2204,Z2204⟩,⟨(R Z3092 u64 64),Z6857,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z691,(R Z4592 u109 109),Z691,Z691⟩,⟨(R u63 Z1568 63),Z5341,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 Z2390 126),Z6184,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3522,Z6941,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,Z7214,(R u65 Z69 65)⟩,⟨(R u115 Z961 115),Z4981,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1888,Z5492,Z1888,Z1888⟩,⟨Z2679,Z6640,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z328 71),(R Z4166 u114 114),Z7417,(R u71 Z328 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5112 u93 93),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2044,Z5715,Z2044,Z2044⟩,⟨(R u88 Z2917 88),Z6770,(R u88 Z2917 88),(R u88 Z2917 88)⟩⟩,⟨⟨(R Z543 u76 76),Z4362,Z7672,(R Z543 u76 76)⟩,⟨(R Z1392 u92 92),(R Z5228 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2233,Z5964,Z2233,Z2233⟩,⟨(R u63 Z3230 63),Z6873,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4680 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5373,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6264,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3610,Z7051,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z179,Z3873,Z7261,Z179⟩,⟨(R u88 Z1003 88),(R Z5036 u114 114),(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨Z1931,(R (R Z5534 u93 93) u109 109),Z1931,Z1931⟩,⟨Z2738,Z6704,Z2738,Z2738⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4228,Z7495,(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 Z1223 88),Z5145,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R Z2082 u100 100),Z5759,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2954 121),Z6797,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4428,Z7787,(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1409 28),(R Z5271 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u36 Z2250 36),Z6024,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4911,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u36 Z1723 36),(R Z5395 u109 109),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2493,Z6340,Z2493,Z2493⟩,⟨Z3658,Z7076,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7163,(R u65 Z21 65)⟩,⟨Z875,Z4941,Z875,Z875⟩,⟨(R u36 Z1819 36),(R Z5429 u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2584,Z6444,Z2584,Z2584⟩⟩,⟨⟨Z265,Z4064,Z7293,Z265⟩,⟨(R Z1073 u93 93),Z5077,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1977,(R Z5581 u93 93),Z1977,Z1977⟩,⟨(R Z2821 u114 114),Z6736,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z440,(R Z4292 u114 114),Z7598,Z440⟩,⟨(R u121 Z1276 121),Z5175,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2175,(R (R Z5817 u109 109) u114 114),Z2175,Z2175⟩,⟨(R u57 Z3021 57),Z6822,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,Z4546,Z7844,Z654⟩,⟨(R u62 Z1510 62),Z5324,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6116,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3458,Z6923,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,Z7193,(R u1 Z38 1)⟩,⟨(R Z914 u114 114),Z4964,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1835 36),Z5461,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u115 Z2657 115),Z6588,(R u115 Z2657 115),(R u115 Z2657 115)⟩⟩,⟨⟨Z298,Z4130,Z7371,Z298⟩,⟨Z1121,(R Z5096 u114 114),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5636,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z6756,Z2878,Z2878⟩⟩,⟨⟨(R Z488 u76 76),Z4332,Z7623,(R Z488 u76 76)⟩,⟨(R u28 Z1349 28),Z5205,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2212,Z5878,Z2212,Z2212⟩,⟨(R (R Z3120 u92 92) u128 128),Z6861,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),Z4616,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5345,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2396 u109 109),Z6212,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3534,Z6976,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,Z7221,(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z4987,Z973,Z973⟩,⟨Z1897,Z5503,Z1897,Z1897⟩,⟨(R u36 Z2683 36),Z6656,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z334,Z4180,Z7457,Z334⟩,⟨(R u71 Z1172 71),Z5118,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,(R Z5725 u109 109),Z2054,Z2054⟩,⟨(R u57 Z2933 57),Z6779,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4384 u93 93),Z7769,(R u12 Z548 12)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5233 u93 93),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2238,Z5980,Z2238,Z2238⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6877,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4688 u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1689 65),Z5378,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6280,Z2459,Z2459⟩,⟨Z3615,Z7056,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3877,Z7265,(R (R Z191 u76 76) u100 100)⟩,⟨Z1012,(R Z5045 u114 114),Z1012,Z1012⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5540 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2748,Z6714,Z2748,Z2748⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4246,Z7500,(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 Z1227 88),Z5150,(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨(R u57 Z2095 57),Z5770,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),Z6801,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z4446 u114 114),Z7796,(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5290 u109 109),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2254,Z6036,Z2254,Z2254⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),Z4917,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5401,Z1743,Z1743⟩,⟨(R Z2503 u128 128),Z6368,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3668,Z7089,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3750,Z7171,(R u65 Z25 65)⟩,⟨Z883,Z4945,Z883,Z883⟩,⟨(R u36 Z1823 36),(R Z5435 u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u115 Z2642 115),Z6468,(R u115 Z2642 115),(R u115 Z2642 115)⟩⟩,⟨⟨Z270,Z4084,Z7299,Z270⟩,⟨Z1081,Z5081,Z1081,Z1081⟩,⟨(R u7 Z1987 7),Z5604,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2834 63),Z6742,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u12 Z453 12),Z4300,Z7604,(R u12 Z453 12)⟩,⟨(R u28 Z1300 28),Z5188,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2185,(R (R Z5825 u109 109) u114 114),Z2185,Z2185⟩,⟨(R u57 Z3034 57),Z6826,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4562,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1518 62),(R Z5330 u93 93),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2308,Z6144,Z2308,Z2308⟩,⟨Z3495,Z6927,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,Z7197,(R u1 Z43 1)⟩,⟨(R Z940 u51 51),(R Z4970 u93 93),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u36 Z1839 36),(R Z5467 u114 114),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u115 Z2661 115),Z6604,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R u7 Z315 7),Z4148,Z7385,(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5102 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z5647,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6760,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z493,Z4342,Z7654,Z493⟩,⟨Z1381,Z5212,Z1381,Z1381⟩,⟨Z2220,Z5926,Z2220,Z2220⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6865,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4636 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5350,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u63 Z2407 63),Z6224,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3570,Z7037,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,Z7229,(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,Z5008,Z980,Z980⟩,⟨Z1909,(R Z5511 u93 93),Z1909,Z1909⟩,⟨(R Z2688 u51 51),Z6672,(R Z2688 u51 51),(R Z2688 u51 51)⟩⟩,⟨⟨(R u7 Z339 7),Z4194,Z7472,(R u7 Z339 7)⟩,⟨(R u88 Z1210 88),Z5123,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2071,(R Z5739 u114 114),Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z6786,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z4396 u93 93),Z7774,(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1401 28),Z5243,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2242,Z6004,Z2242,Z2242⟩,⟨Z3322,Z6881,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z777 12),Z4722,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1698 65),Z5383,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6292,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3644,Z7062,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,Z7270,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,Z5058,Z1025,Z1025⟩,⟨Z1960,(R Z5548 u93 93),Z1960,Z1960⟩,⟨Z2764,Z6718,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z404 1),(R Z4257 u93 93),Z7541,(R u1 Z404 1)⟩,⟨(R u88 Z1231 88),Z5155,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u121 Z2123 121),Z5784,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z6806,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z615,Z4458,Z7801,Z615⟩,⟨Z1450,(R Z5301 u114 114),Z1450,Z1450⟩,⟨(R u12 Z2258 12),Z6052,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3390,Z6899,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z830 1),(R Z4923 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5412,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2512 57),Z6392,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,Z7112,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,Z7147,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4931 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1770 36),(R Z5421 u93 93),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6424,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3914,Z7278,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5066,Z1044,Z1044⟩,⟨Z1969,(R (R Z5562 u93 93) u109 109),Z1969,Z1969⟩,⟨Z2771,Z6726,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z422 65),Z4272,Z7560,(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5163,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),(R Z5794 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6813,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z625,Z4520,Z7823,Z625⟩,⟨(R Z1469 u61 61),Z5316,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2269,Z6084,Z2269,Z2269⟩,⟨Z3443,Z6912,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,Z7180,(R u65 Z30 65)⟩,⟨Z895,(R Z4952 u93 93),Z895,Z895⟩,⟨(R u36 Z1828 36),Z5441,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u115 Z2647 115),Z6484,(R u115 Z2647 115),(R u115 Z2647 115)⟩⟩,⟨⟨Z291,Z4108,Z7314,Z291⟩,⟨(R u88 Z1103 88),(R Z5088 u93 93),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u7 Z1996 7),Z5613,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,Z6747,Z2854,Z2854⟩⟩,⟨⟨Z473,Z4308,Z7612,Z473⟩,⟨(R (R Z1337 u92 92) u94 94),Z5197,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2194,Z5848,Z2194,Z2194⟩,⟨(R u121 (R u115 Z3059 115) 121),Z6851,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨Z680,Z4582,Z680,Z680⟩,⟨(R u63 Z1557 63),(R Z5336 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6168,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,Z6938,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,Z7203,(R u65 Z66 65)⟩,⟨(R u115 Z950 115),(R Z4976 u93 93),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1876,(R Z5484 u109 109),Z1876,Z1876⟩,⟨Z2666,Z6628,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z322 71),(R Z4160 u109 109),Z7405,(R u71 Z322 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5108 u93 93),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u36 Z2041 36),(R Z5711 u114 114),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u88 Z2911 88),Z6765,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨Z535,Z4356,Z7662,Z535⟩,⟨(R Z1389 u92 92),(R Z5222 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2226,Z5957,Z2226,Z2226⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6870,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4660,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u88 Z1640 88),Z5369,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2432,Z6245,Z2432,Z2432⟩,⟨Z3593,Z7047,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3863,Z7258,(R u36 (R u12 Z159 12) 36)⟩,⟨Z999,(R Z5021 u109 109),Z999,Z999⟩,⟨Z1924,(R Z5518 u93 93),Z1924,Z1924⟩,⟨(R (R Z2718 u100 100) u114 114),Z6694,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4216,Z7484,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 Z1220 88),Z5141,(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨(R Z2079 u100 100),(R Z5753 u109 109),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2950 121),Z6791,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4408 u93 93),Z7783,(R u12 Z557 12)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5266,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u36 Z2247 36),Z6016,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3335,Z6886,Z3335,Z3335⟩⟩,⟨⟨Z804,(R Z4907 u93 93),Z804,Z804⟩,⟨Z1706,(R (R Z5391 u109 109) u114 114),Z1706,Z1706⟩,⟨Z2487,Z6328,Z2487,Z2487⟩,⟨Z3653,Z7073,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,Z7153,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4937,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u115 Z1805 115),(R (R Z5425 u93 93) u114 114),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2576,Z6432,Z2576,Z2576⟩⟩,⟨⟨Z261,Z4058,Z7287,Z261⟩,⟨Z1056,Z5073,Z1056,Z1056⟩,⟨Z1974,(R (R Z5573 u93 93) u114 114),Z1974,Z1974⟩,⟨(R u126 Z2812 126),Z6732,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4280,Z7573,(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z5170 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2166,(R Z5804 u114 114),Z2166,Z2166⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6817,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4532 u114 114),Z7828,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u62 Z1504 62),Z5320,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2289 u100 100),Z6104,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3451,Z6918,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,Z7186,(R u65 Z34 65)⟩,⟨Z907,Z4959,Z907,Z907⟩,⟨(R u36 Z1832 36),Z5457,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u115 Z2652 115),Z6576,(R u115 Z2652 115),(R u115 Z2652 115)⟩⟩,⟨⟨Z295,Z4124,Z7337,Z295⟩,⟨(R u88 Z1114 88),Z5093,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u71 Z2012 71),Z5623,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u115 Z2863 115),Z6751,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨Z485,Z4320,Z7618,Z485⟩,⟨(R u28 Z1343 28),Z5201,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2207,(R Z5860 u114 114),Z2207,Z2207⟩,⟨Z3105,Z6858,Z3105,Z3105⟩⟩,⟨⟨Z693,Z4596,Z693,Z693⟩,⟨(R u63 Z1569 63),Z5342,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2391 126),Z6188,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z6953,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7215,(R u65 Z70 65)⟩,⟨Z964,Z4982,Z964,Z964⟩,⟨Z1893,(R Z5495 u114 114),Z1893,Z1893⟩,⟨(R u36 Z2680 36),Z6644,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4168 u114 114),Z7428,(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5113 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2047 36),(R Z5717 u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u88 Z2920 88),Z6772,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4364,Z7673,(R (R Z544 u76 76) u79 79)⟩,⟨Z1393,(R (R Z5229 u93 93) u114 114),Z1393,Z1393⟩,⟨Z2234,Z5968,Z2234,Z2234⟩,⟨(R u63 Z3231 63),Z6874,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4682 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5374 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6268,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3611,Z7053,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3874,Z7262,(R Z188 u76 76)⟩,⟨Z1006,Z5038,Z1006,Z1006⟩,⟨Z1937,(R Z5535 u93 93),Z1937,Z1937⟩,⟨(R (R Z2740 u54 54) u61 61),Z6708,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4232 u114 114),Z7496,(R u71 Z367 71)⟩,⟨(R u88 Z1224 88),Z5146,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2083,(R Z5761 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z6798,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4432,Z7791,(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5275,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6028,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3375,Z6892,Z3375,Z3375⟩⟩,⟨⟨(R Z808 u79 79),(R Z4913 u109 109),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u36 Z1724 36),(R Z5397 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2495,Z6344,Z2495,Z2495⟩,⟨Z3663,Z7077,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7167,(R u65 Z22 65)⟩,⟨Z877,Z4942,Z877,Z877⟩,⟨(R u36 Z1820 36),Z5432,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2585 u54 54),Z6448,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z267,(R Z4068 u93 93),Z7294,Z267⟩,⟨(R Z1074 u93 93),Z5078,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1981 7),(R Z5582 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z6739,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z441 12),Z4297,Z7599,(R u12 Z441 12)⟩,⟨(R u121 Z1277 121),Z5176,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,(R Z5819 u109 109),Z2177,Z2177⟩,⟨(R u57 Z3022 57),Z6823,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z655,Z4548,Z7849,Z655⟩,⟨(R u62 Z1513 62),Z5325,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6124,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3469,Z6924,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,Z7194,(R u1 Z40 1)⟩,⟨(R Z915 u114 114),(R Z4966 u93 93),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1836 36),Z5462,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u115 Z2658 115),Z6592,(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4136 u93 93),Z7377,(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),Z5098,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5639 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2884,Z6757,Z2884,Z2884⟩⟩,⟨⟨(R Z489 u76 76),Z4334,Z7628,(R Z489 u76 76)⟩,⟨Z1358,Z5206,Z1358,Z1358⟩,⟨Z2215,Z5890,Z2215,Z2215⟩,⟨(R Z3121 u92 92),Z6862,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4624 u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5346 u114 114),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2401,Z6213,Z2401,Z2401⟩,⟨Z3563,Z7003,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,Z7223,(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z4988,Z974,Z974⟩,⟨Z1898,Z5504,Z1898,Z1898⟩,⟨Z2684,Z6660,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z335 7),Z4182,Z7459,(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5119 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R Z5730 u109 109),Z2058,Z2058⟩,⟨(R u57 Z2939 57),Z6780,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4388 u93 93),Z7770,(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 Z1398 28),Z5237,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2239,Z5984,Z2239,Z2239⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6878,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z774,Z4712,Z774,Z774⟩,⟨(R u65 Z1692 65),Z5379,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z6281,Z2463,Z2463⟩,⟨Z3617,Z7059,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3878,Z7266,(R (R Z192 u76 76) u100 100)⟩,⟨(R u88 Z1015 88),Z5052,(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨Z1951,(R Z5544 u93 93),Z1951,Z1951⟩,⟨Z2757,Z6715,Z2757,Z2757⟩⟩,⟨⟨Z387,Z4248,Z7506,Z387⟩,⟨(R u88 Z1228 88),(R Z5151 u114 114),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u121 Z2112 121),Z5772,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2959 121),Z6803,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z599,(R Z4448 u114 114),Z7798,Z599⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5292 u114 114),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u12 Z2255 12),Z6040,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3385,Z6896,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),Z4918,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5404 u114 114),Z1756,Z1756⟩,⟨(R Z2504 u128 128),Z6376,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3670,Z7091,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3752,Z7173,(R u65 Z26 65)⟩,⟨Z885,(R Z4946 u114 114),Z885,Z885⟩,⟨(R u36 Z1824 36),Z5436,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u115 Z2643 115),Z6470,(R u115 Z2643 115),(R u115 Z2643 115)⟩⟩,⟨⟨Z271,Z4088,Z7300,Z271⟩,⟨Z1082,(R Z5082 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5605,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2839 63),Z6743,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u12 Z456 12),Z4304,Z7605,(R u12 Z456 12)⟩,⟨(R u28 Z1302 28),Z5190,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2186,(R (R Z5826 u109 109) u114 114),Z2186,Z2186⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6827,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4564,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1519 62),(R Z5331 u93 93),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2310,Z6148,Z2310,Z2310⟩,⟨Z3500,Z6932,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,Z7198,(R u65 Z62 65)⟩,⟨(R Z942 u51 51),(R (R Z4971 u93 93) u109 109),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u36 Z1842 36),Z5469,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u115 Z2662 115),Z6616,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R u7 Z317 7),Z4150,Z7386,(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5104 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,Z5648,Z2024,Z2024⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),Z6761,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),Z4344,Z7656,(R u12 Z496 12)⟩,⟨Z1384,(R Z5216 u114 114),Z1384,Z1384⟩,⟨Z2222,Z5934,Z2222,Z2222⟩,⟨(R u126 Z3197 126),Z6866,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4640 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,Z5363,Z1606,Z1606⟩,⟨(R u63 Z2409 63),Z6232,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3582,Z7038,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,Z7232,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z984 28),Z5010,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1919 u109 109),(R Z5512 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u115 Z2697 115),Z6680,(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨(R u7 Z341 7),Z4196,Z7474,(R u7 Z341 7)⟩,⟨(R u88 Z1213 88),Z5124,(R u88 Z1213 88),(R u88 Z1213 88)⟩,⟨Z2072,(R Z5740 u114 114),Z2072,Z2072⟩,⟨(R u57 Z2946 57),Z6787,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4400 u93 93) u114 114),Z7776,(R u12 Z553 12)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5245,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2243,Z6005,Z2243,Z2243⟩,⟨Z3323,Z6882,Z3323,Z3323⟩⟩,⟨⟨Z782,Z4724,Z782,Z782⟩,⟨(R u65 Z1700 65),(R Z5384 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6300,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3645,Z7063,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,Z7271,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R Z5059 u93 93),Z1032,Z1032⟩,⟨Z1961,(R Z5549 u93 93),Z1961,Z1961⟩,⟨Z2766,Z6722,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z405 1),(R Z4259 u93 93),Z7547,(R u1 Z405 1)⟩,⟨(R u88 Z1232 88),(R Z5157 u109 109),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u121 Z2125 121),Z5786,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z6809,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z618,Z4462,Z7808,Z618⟩,⟨Z1455,Z5308,Z1455,Z1455⟩,⟨(R u36 Z2259 36),Z6056,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3415,Z6900,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),Z4924,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5413,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z2515 57),Z6396,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3689,Z7138,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3713,Z7148,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4933,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u51 51),(R Z5422 u93 93),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u121 Z2550 121),Z6426,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3918 u93 93),Z7283,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z5067 u114 114),Z1046,Z1046⟩,⟨Z1971,(R (R Z5563 u93 93) u109 109),Z1971,Z1971⟩,⟨(R u126 Z2800 126),Z6727,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4274,Z7562,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5165 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,(R Z5796 u114 114),Z2160,Z2160⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6814,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4524 u109 109),Z7824,(R (R Z647 u79 79) u109 109)⟩,⟨(R Z1470 u61 61),Z5317,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2271,Z6092,Z2271,Z2271⟩,⟨Z3445,Z6913,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,Z7182,(R u65 Z31 65)⟩,⟨Z901,Z4953,Z901,Z901⟩,⟨(R u36 Z1829 36),Z5454,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u115 Z2648 115),Z6488,(R u115 Z2648 115),(R u115 Z2648 115)⟩⟩,⟨⟨Z292,Z4112,Z7326,Z292⟩,⟨(R u88 Z1105 88),Z5089,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u7 Z1997 7),Z5614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2855,Z6748,Z2855,Z2855⟩⟩,⟨⟨Z476,(R Z4313 u93 93),Z7613,Z476⟩,⟨(R Z1339 u94 94),Z5198,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2198,Z5850,Z2198,Z2198⟩,⟨(R u121 Z3060 121),Z6852,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z683,Z4584,Z683,Z683⟩,⟨(R u63 Z1560 63),(R Z5337 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2386 126),Z6172,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,Z6939,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,Z7207,(R u65 Z67 65)⟩,⟨(R u115 Z952 115),(R Z4977 u93 93),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1879,(R Z5486 u109 109),Z1879,Z1879⟩,⟨Z2677,Z6632,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z325 71),Z4162,Z7406,(R u71 Z325 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5109 u93 93) u114 114),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u36 Z2042 36),Z5713,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u88 Z2914 88),Z6766,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4358,Z7667,(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1390 u92 92),(R Z5225 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2228,Z5960,Z2228,Z2228⟩,⟨(R u63 Z3228 63),Z6871,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z720 7),Z4666,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5370,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6248,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3608,Z7048,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3866,Z7259,(R u36 Z160 36)⟩,⟨Z1000,Z5027,Z1000,Z1000⟩,⟨Z1925,(R Z5519 u93 93),Z1925,Z1925⟩,⟨Z2719,Z6696,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z364 71),Z4220,Z7489,(R u71 Z364 71)⟩,⟨(R u88 Z1221 88),(R Z5142 u114 114),(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨Z2080,Z5754,Z2080,Z2080⟩,⟨(R u121 Z2951 121),Z6793,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z4416 u93 93),Z7784,(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1407 28),Z5268,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2248,Z6020,Z2248,Z2248⟩,⟨Z3341,Z6887,Z3341,Z3341⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4908,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1712,(R Z5393 u109 109),Z1712,Z1712⟩,⟨Z2489,Z6332,Z2489,Z2489⟩,⟨Z3654,Z7074,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7158,(R u65 Z19 65)⟩,⟨Z864,(R Z4938 u93 93),Z864,Z864⟩,⟨(R u115 Z1808 115),(R Z5427 u93 93),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R Z2581 u54 54),Z6436,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z262,Z4060,Z7288,Z262⟩,⟨(R Z1070 u93 93),(R Z5074 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1975,(R (R Z5574 u93 93) u114 114),Z1975,Z1975⟩,⟨(R u126 Z2813 126),Z6733,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4284 u109 109),Z7576,(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z5172 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2169,(R Z5805 u114 114),Z2169,Z2169⟩,⟨Z3018,Z6820,Z3018,Z3018⟩⟩,⟨⟨Z652,Z4540,Z7837,Z652⟩,⟨(R u62 Z1507 62),(R Z5321 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6108,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3454,Z6919,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z7188,Z35⟩,⟨(R Z912 u114 114),(R Z4960 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1833 36),(R Z5458 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u115 Z2655 115),Z6580,(R u115 Z2655 115),(R u115 Z2655 115)⟩⟩,⟨⟨Z296,Z4126,Z7364,Z296⟩,⟨(R u88 Z1115 88),(R Z5094 u109 109),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u71 Z2013 71),(R Z5630 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u115 Z2864 115),Z6752,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨Z486,Z4328,Z7619,Z486⟩,⟨(R u28 Z1346 28),(R Z5202 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2209,Z5869,Z2209,Z2209⟩,⟨(R Z3118 u128 128),Z6859,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z696,Z4610,Z696,Z696⟩,⟨Z1574,Z5343,Z1574,Z1574⟩,⟨(R u126 Z2393 126),Z6200,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3527,Z6963,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7219,(R u65 Z71 65)⟩,⟨Z970,Z4984,Z970,Z970⟩,⟨Z1894,(R Z5496 u114 114),Z1894,Z1894⟩,⟨Z2681,Z6648,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z332 71),Z4174,Z7453,(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5116,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2048 36),Z5718,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u88 Z2923 88),Z6773,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4372 u93 93),Z7674,(R Z545 u79 79)⟩,⟨(R u28 Z1395 28),(R Z5231 u93 93),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2236,Z5972,Z2236,Z2236⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6875,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z758,(R Z4684 u114 114),Z758,Z758⟩,⟨(R u1 Z1677 1),Z5375,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6272,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3613,Z7054,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3875,Z7263,(R (R Z189 u76 76) u100 100)⟩,⟨(R u88 Z1008 88),Z5039,(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5536 u93 93) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6712,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4240,Z7498,(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 Z1225 88),Z5148,(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨(R u57 Z2086 57),(R Z5766 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z6799,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4434,Z7792,(R u12 Z564 12)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5283,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u12 Z2252 12),Z6030,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4914,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u36 Z1726 36),Z5399,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2498,Z6348,Z2498,Z2498⟩,⟨Z3665,Z7083,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,Z7168,(R u65 Z23 65)⟩,⟨Z879,Z4943,Z879,Z879⟩,⟨(R u36 Z1821 36),Z5433,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2586 u54 54),Z6460,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z268,Z4080,Z7295,Z268⟩,⟨(R Z1075 u93 93),Z5079,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1984 7),(R Z5584 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2827 63),Z6740,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u12 Z444 12),Z4298,Z7601,(R u12 Z444 12)⟩,⟨Z1288,(R Z5180 u114 114),Z1288,Z1288⟩,⟨Z2180,(R Z5820 u109 109),Z2180,Z2180⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6824,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z657,Z4556,Z7850,Z657⟩,⟨(R u62 Z1515 62),(R Z5327 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6136,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3470,Z6925,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,Z7195,(R u1 Z41 1)⟩,⟨(R Z916 u114 114),(R Z4968 u93 93),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1837 36),Z5464,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u115 Z2659 115),Z6596,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u7 Z305 7),Z4138,Z7383,(R u7 Z305 7)⟩,⟨Z1129,Z5099,Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R Z5640 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6758,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),Z4336,Z7632,(R Z490 u76 76)⟩,⟨Z1378,(R Z5208 u93 93),Z1378,Z1378⟩,⟨Z2217,Z5898,Z2217,Z2217⟩,⟨(R (R Z3123 u92 92) u128 128),Z6863,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4628 u109 109) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5348,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2402,Z6216,Z2402,Z2402⟩,⟨Z3566,Z7011,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,Z7224,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z978 28),Z4989,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1900,Z5506,Z1900,Z1900⟩,⟨(R u36 Z2685 36),Z6664,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u7 Z336 7),Z4184,Z7466,(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5120,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2064,(R Z5732 u114 114),Z2064,Z2064⟩,⟨(R u57 Z2940 57),Z6784,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4392 u93 93) u109 109),Z7771,(R u12 Z550 12)⟩,⟨(R u28 Z1399 28),Z5238,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2240,Z5996,Z2240,Z2240⟩,⟨Z3319,Z6879,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z775 12),Z4714,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1694 65),Z5380,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6284,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3619,Z7060,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z3879,Z7267,Z194⟩,⟨(R Z1020 u92 92),Z5054,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1953,(R (R Z5545 u93 93) u114 114),Z1953,Z1953⟩,⟨Z2758,Z6716,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z392 1),Z4254,Z7533,(R u1 Z392 1)⟩,⟨(R u88 Z1229 88),Z5153,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u121 Z2117 121),(R Z5776 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),Z6804,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z606,Z4454,Z7799,Z606⟩,⟨(R u28 Z1416 28),Z5296,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u36 Z2256 36),Z6044,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3386,Z6897,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),Z4919,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5405 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2506 u128 128),Z6380,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3672,Z7092,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3754,Z7174,(R u65 Z27 65)⟩,⟨Z888,Z4948,Z888,Z888⟩,⟨(R u36 Z1825 36),(R Z5437 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u115 Z2644 115),Z6472,(R u115 Z2644 115),(R u115 Z2644 115)⟩⟩,⟨⟨Z287,(R Z4092 u109 109),Z7301,Z287⟩,⟨(R (R Z1098 u24 24) u54 54),Z5084,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u7 Z1992 7),Z5606,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2840 63),Z6744,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z459,Z4305,Z7606,Z459⟩,⟨Z1313,Z5193,Z1313,Z1313⟩,⟨Z2187,(R Z5833 u109 109),Z2187,Z2187⟩,⟨(R u121 Z3047 121),Z6848,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4566 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1520 62),(R (R Z5332 u93 93) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2313,Z6152,Z2313,Z2313⟩,⟨Z3501,Z6933,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,Z7199,(R u65 Z63 65)⟩,⟨(R Z943 u51 51),(R Z4972 u93 93),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u36 Z1843 36),Z5471,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u115 Z2663 115),Z6620,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R u71 Z318 71),Z4152,Z7398,(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5105 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5650,Z2030,Z2030⟩,⟨Z2905,Z6762,Z2905,Z2905⟩⟩,⟨⟨(R u12 Z499 12),(R Z4346 u114 114),Z7658,(R u12 Z499 12)⟩,⟨Z1386,Z5218,Z1386,Z1386⟩,⟨Z2223,Z5942,Z2223,Z2223⟩,⟨(R u126 Z3198 126),Z6867,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4644 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1612 28),Z5364,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u63 Z2413 63),Z6236,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3585,Z7044,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,Z7233,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z985 28),(R Z5015 u114 114),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1921 u109 109),(R (R Z5513 u93 93) u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u115 Z2699 115),Z6684,(R u115 Z2699 115),(R u115 Z2699 115)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4200 u93 93),Z7475,(R u7 Z343 7)⟩,⟨(R u88 Z1215 88),Z5125,(R u88 Z1215 88),(R u88 Z1215 88)⟩,⟨Z2076,(R Z5741 u114 114),Z2076,Z2076⟩,⟨(R u57 Z2947 57),Z6788,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4405 u93 93),Z7777,(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1403 28),Z5258,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u36 Z2244 36),Z6006,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3325,Z6883,Z3325,Z3325⟩⟩,⟨⟨Z798,Z4904,Z798,Z798⟩,⟨(R u65 Z1701 65),Z5386,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2481,Z6304,Z2481,Z2481⟩,⟨Z3647,Z7068,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,Z7273,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1034,Z5060,Z1034,Z1034⟩,⟨Z1962,(R (R Z5551 u93 93) u109 109),Z1962,Z1962⟩,⟨Z2767,Z6723,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z415 65),(R Z4260 u93 93),Z7551,(R u65 Z415 65)⟩,⟨(R u88 Z1233 88),Z5158,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R Z2131 u109 109),(R (R Z5790 u109 109) u114 114),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2964 121),Z6810,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z620,Z4464,Z7809,Z620⟩,⟨Z1458,Z5310,Z1458,Z1458⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6068,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3425,Z6901,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),Z4927,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u114 114),Z5415,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2516 57),Z6400,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3707,Z7139,Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41543 ok41543)
