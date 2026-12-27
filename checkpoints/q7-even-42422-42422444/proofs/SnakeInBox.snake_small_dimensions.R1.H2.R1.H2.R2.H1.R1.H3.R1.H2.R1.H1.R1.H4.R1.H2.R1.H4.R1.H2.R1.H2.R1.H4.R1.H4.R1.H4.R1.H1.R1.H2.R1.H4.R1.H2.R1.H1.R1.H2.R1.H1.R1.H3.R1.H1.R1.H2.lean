import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s40187 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244315) (lf 90117) (lf 90117)) (node (lf 10478020867438799962124) (lf 7526974227183351070744) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228341791) (lf 8412724216084984234060) (lf 4228341791) (lf 4228341791)) (node (lf 1558295504352788506) (lf 5903624713299868942348) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 221195) (lf 3260747) (lf 221195) (lf 221195)) (node (lf 6644097059) (lf 9150593950447406153752) (lf 6644097059) (lf 6644097059)) (node (lf 15503777987) (lf 138001997799494) (lf 15503777987) (lf 15503777987)) (node (lf 9445746397716005191840) (lf 8191075027137100775446) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 90068884532267569981440010) (lf 8486313016404165951532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1130525562327777302) (lf 5436465227) (lf 5436465227)) (node (lf 130307430383788) (lf 1071978770393186374) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1677910037) (lf 1008905279020367879) (lf 1677910037) (lf 1677910037)) (node (lf 1482931) (lf 7896161325630509187124) (lf 1482931) (lf 1482931)) (node (lf 9003002018649834406084) (lf 1130514569895690302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140754200461528))) (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 2214846491) (lf 8486276976612030644248) (lf 2214846491) (lf 2214846491)) (node (lf 17181311136) (lf 981901274113589332) (lf 17181311136) (lf 17181311136)) (node (lf 15101304989) (lf 7674521151578461880332) (lf 15101304989) (lf 15101304989))) (node (node (lf 918820095555379332) (lf 3424599) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 55528894275589) (lf 774704904928591900) (lf 55528894275589) (lf 55528894275589)) (node (lf 118761216065732) (lf 138004682309640) (lf 118761216065732) (lf 118761216065732)) (node (lf 1876069) (lf 7674755344256643710998) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 33538393350181) (lf 8412634126500250615852) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 137999044902938) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 811091)) (node (node (lf 84628054144109948558278664) (lf 981886982408585274) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 33538661720085) (lf 981883681927544884) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1130525565817438282) (lf 119311441649815) (lf 119311441649815)) (lf 25636552766))) (node (node (node (lf 9463472261) (lf 3244337) (lf 9463472261) (lf 9463472261)) (node (lf 14966579355) (lf 8264979098121896673304) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 9150566962934502342742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195735) (lf 5903633724897170210836) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1302673) (lf 3375461) (lf 1302673) (lf 1302673)) (node (lf 1368103) (lf 9150422815860589019164) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1130517865075179532) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273482311) (lf 765702103586127908) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 117108525703317) (lf 1026904286984699928) (lf 117108525703317) (lf 117108525703317)) (node (lf 1062946280693907596) (lf 8265123224305089069100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 1130507971080994852) (lf 5839167571) (lf 5839167571)) (lf 1859763)) (node (node (lf 50029725442067) (lf 1117009263874179079) (lf 50029725442067) (lf 50029725442067)) (node (lf 135252682358934) (lf 7896161328929044070458) (lf 135252682358934) (lf 135252682358934)) (node (lf 66526426882073) (lf 7231754255613330292744) (lf 66526426882073) (lf 66526426882073)) (lf 3482023))) (node (node (node (lf 1237127) (lf 3277119) (lf 1237127) (lf 1237127)) (node (lf 15100813471) (lf 954846691000483864) (lf 15100813471) (lf 15100813471)) (node (lf 14295801989) (lf 1026940568922259546) (lf 14295801989) (lf 14295801989)) (node (lf 53332689952801) (lf 1071953478269927444) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 3288473609) (lf 3539307) (lf 3288473609) (lf 3288473609)) (node (lf 96768164659336) (lf 8412724189696705167388) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920055308) (lf 1103500665894404116) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1108012517094375590) (lf 1071978768514138154) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10256524826167014998022) (lf 1116978478555529244) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819226791) (lf 7822257255745224917044) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1130507971483648042) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 120409073901723) (lf 1026943869403299936) (lf 120409073901723) (lf 120409073901723)) (node (lf 11584834534455803985946) (lf 9150593969139103825978) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101272277) (lf 6272586614173472079880) (lf 15101272277) (lf 15101272277)) (lf 3211535)))) (node (node (node (node (lf 548871) (lf 3391773) (lf 548871) (lf 548871)) (node (lf 88521223397517) (lf 8412417942723020161048) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 9150611993433217990732) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 6493920523659648335884) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 42334217805837) (lf 3490125) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235063971) (lf 1035911484293300248) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 1130484879457419272) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859683) (lf 7305658333195195957270) (lf 1859683) (lf 1859683))) (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 7822257251347178405932) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 1130493676758532122) (lf 6375989323) (lf 6375989323)) (node (lf 16040706222) (lf 999917871512141912) (lf 16040706222) (lf 16040706222))) (node (node (lf 1677910025) (lf 1026919677798285323) (lf 1677910025) (lf 1677910025)) (node (lf 1532083) (lf 8486457135990288580660) (lf 1532083) (lf 1532083)) (node (lf 9003002018649834291348) (lf 138004682752062) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105595))) (node (node (node (lf 1597587) (lf 3326247) (lf 1597587) (lf 1597587)) (node (lf 2080595991) (lf 7527082313574408159256) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 1008922871877861460) (lf 5570601027) (lf 5570601027)) (node (lf 1826911) (lf 747674510937079820) (lf 1826911) (lf 1826911))) (node (node (lf 139271) (lf 3391835) (lf 139271) (lf 139271)) (node (lf 12148056227) (lf 7822230220953321111580) (lf 12148056227) (lf 12148056227)) (node (lf 118761216065672) (lf 1130485979237498892) (lf 118761216065672) (lf 118761216065672)) (node (lf 13134604255219359170596) (lf 8191120065332397817882) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 29138736029701) (lf 702645113813434392) (lf 29138736029701) (lf 29138736029701)) (node (lf 11068262641749675245580) (lf 7896161321232462676012) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510223437) (lf 1130496975696117792) (lf 6510223437) (lf 6510223437)) (lf 2023669)) (node (node (lf 88520954929289) (lf 102261695397899) (lf 88520954929289) (lf 88520954929289)) (node (lf 134152566751380) (lf 1008905279691817012) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571270) (lf 1130525566220091472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105593))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140627843104918) (lf 9150422813661565763608) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953868503918561476612) (lf 9150593984532266614870) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025162911) (lf 8191029990041315360788) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1433735) (lf 3506533) (lf 1433735) (lf 1433735)) (node (lf 1324114368627269638) (lf 9150503880653881835548) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 113263389532354) (lf 1130485979774369812) (lf 113263389532354) (lf 113263389532354)) (node (lf 65427854647335) (lf 8191246172719034187814) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 99516339626117) (lf 1035911484024225803) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288719399) (lf 9150566939844758159404) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1130525563267301412) (lf 6107619411) (lf 6107619411)) (lf 958565)) (node (node (lf 50031738707987) (lf 1008923973335646294) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120606745) (lf 8043744288718243676218) (lf 8120606745) (lf 8120606745)) (node (lf 66526963769369) (lf 5903624711100845686792) (lf 66526963769369) (lf 66526963769369)) (lf 3211529))) (node (node (node (lf 9739988966106397196292) (lf 3178821) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10805813393) (lf 8412679151501408124952) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311429) (lf 1117012562409242714) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457250336) (lf 1071971070456234004) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5436219409) (lf 3441009) (lf 5436219409) (lf 5436219409)) (node (lf 11812520072) (lf 8486529180390187106332) (lf 11812520072) (lf 11812520072)) (node (lf 112713566560397) (lf 138004682407956) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755045) (lf 1071975470381858864) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10256777031044682629126) (lf 981879282806915079) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3288719405) (lf 8412553066105004310580) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623812) (lf 1130517867088445482) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2040055)) (node (node (lf 981886983952629915) (lf 1035953267681312868) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126004372998078634) (lf 9150620990736868098106) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368537) (lf 8191102041038283653128) (lf 14564368537) (lf 14564368537)) (lf 3326223)))) (node (node (node (node (lf 286739) (lf 3522845) (lf 286739) (lf 286739)) (node (lf 121506840682645) (lf 6641602569237720039448) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819243169) (lf 8043744303011894837332) (lf 12819243169) (lf 12819243169)) (node (lf 9224362949183415074970) (lf 7453151215494289850380) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 95118293082253) (lf 3342673) (lf 95118293082253) (lf 95118293082253)) (node (lf 12013887651) (lf 6862963500321660567580) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 1130493675550572552) (lf 13356277897) (lf 13356277897)) (node (lf 6778806307) (lf 747680008495218710) (lf 6778806307) (lf 6778806307))) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (node (lf 102266125508770) (lf 8412553061706957799468) (lf 102266125508770) (lf 102266125508770)) (node (lf 14966989007) (lf 1103486372645683226) (lf 14966989007) (lf 14966989007)) (lf 24696914000)) (node (node (lf 2214797333) (lf 98963160465415) (lf 2214797333) (lf 2214797333)) (node (lf 12550824083) (lf 8265105214304626065460) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1130525565414785092) (lf 48934106488855) (lf 48934106488855)) (lf 2105581))) (node (node (node (lf 872488965) (lf 3260715) (lf 872488965) (lf 872488965)) (node (lf 6375596055) (lf 8264952076524132401176) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 9150611997831264501844) (lf 13624713411) (lf 13624713411)) (node (lf 6510338127) (lf 7969876222341210996748) (lf 6510338127) (lf 6510338127))) (node (node (lf 253963) (lf 3162463) (lf 253963) (lf 253963)) (node (lf 11611185285) (lf 8412526031313100505116) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 1130493675819008012) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307497681061) (lf 972862188887408666) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 86321931657363) (lf 954846692946640920) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390292645) (lf 8486457131592242069548) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 1130514567882424352) (lf 123709085573325) (lf 123709085573325)) (lf 2056439)) (node (node (lf 720660063086346376) (lf 1035940071326973963) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819259543) (lf 9150611980239078457396) (lf 12819259543) (lf 12819259543)) (node (lf 9076798002144061472918) (lf 134704670769240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3277113) (lf 13221666949) (lf 13221666949)) (node (lf 53328528744465) (lf 8265060162915189489688) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295802051) (lf 1035945569153761366) (lf 14295802051) (lf 14295802051)) (node (lf 8265145767599913156766) (lf 720657311219318804) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (node (lf 1433767) (lf 8486457122796149047324) (lf 1433767) (lf 1433767)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 131407143526567) (lf 1071978768245702694) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6641530511650192507012) (lf 918820090991050763) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 9150593961442522431532) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1130507971215212582) (lf 14698586323) (lf 14698586323)) (lf 2007269)) (node (node (lf 85232590957988797898440714) (lf 1035945571099918422) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 9150548933142830039098) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 5682272789415183171592) (lf 14564384981) (lf 14564384981)) (lf 3326217))) (node (node (node (lf 1188963496839159814) (lf 3211591) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15100813465) (lf 8265123213309972791320) (lf 15100813465) (lf 15100813465)) (node (lf 56630687883331) (lf 1035951066711900256) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025179297) (lf 1071978767037743124) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 14026940557) (lf 3539313) (lf 14026940557) (lf 14026940557)) (node (lf 58827026571307) (lf 1116978477548781596) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886822541) (lf 1130494776001740822) (lf 130305886822541) (lf 130305886822541)) (node (lf 58830516477995) (lf 972881980096708670) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14429659287) (lf 1035922479140667403) (lf 14429659287) (lf 14429659287)) (node (lf 11879702701) (lf 7822338320538517733428) (lf 11879702701) (lf 11879702701)) (node (lf 12544308436063486509076) (lf 1130507971886301232) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2039929)) (node (node (lf 18143888236565) (lf 1117018059967332363) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124085) (lf 8412670172889455689804) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930329) (lf 7674755336560062316552) (lf 136904298930329) (lf 136904298930329)) (lf 3211543)))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 1106053) (lf 1106053)) (node (lf 990879889489084556) (lf 7895981166252251250712) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12752126112) (lf 963886875604074580) (lf 12752126112) (lf 12752126112)) (node (lf 14832853197) (lf 666609717644263436) (lf 14832853197) (lf 14832853197))) (node (node (lf 112710479093893) (lf 3473749) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140078338083) (lf 8043555121041219354652) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564335813) (lf 1130517864806744072) (lf 14564335813) (lf 14564335813)) (node (lf 15369789603) (lf 8191210135125922136086) (lf 15369789603) (lf 15369789603))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 33538393350187) (lf 7822338316140471222316) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040714443) (lf 1130514567479771162) (lf 16040714443) (lf 16040714443)) (lf 974965)) (node (node (lf 2214797321) (lf 1116991672695062580) (lf 2214797321) (lf 2214797321)) (node (lf 3557187605) (lf 9150548929844295155764) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151126) (lf 1130525565549002822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1941725))) (node (node (node (lf 1409392645) (lf 3457325) (lf 1409392645) (lf 1409392645)) (node (lf 12819112095) (lf 9150395792063801491480) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 8265123247394833252438) (lf 14161600707) (lf 14161600707)) (node (lf 6376087583) (lf 1071975467965939724) (lf 6376087583) (lf 6376087583))) (node (node (lf 647199) (lf 3440993) (lf 647199) (lf 647199)) (node (lf 15369281669) (lf 8264979100320919928860) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 1130507969470382092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1099004218327990436) (lf 130852219322394) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 117108525670547) (lf 1008889885857349639) (lf 117108525670547) (lf 117108525670547)) (node (lf 130304007577741) (lf 8265105209906579554348) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556881) (lf 138004682506272) (lf 123709085556881) (lf 123709085556881)) (lf 2056419)) (node (node (lf 972865490711134344) (lf 1008922873824018516) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16577454231) (lf 7896125300132025040954) (lf 16577454231) (lf 16577454231)) (node (lf 66526426882133) (lf 130856782831710) (lf 66526426882133) (lf 66526426882133)) (lf 3285391))) (node (node (node (lf 188423) (lf 3473723) (lf 188423) (lf 188423)) (node (lf 10625756950164884619280) (lf 7896161310237346398232) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14295867589) (lf 8486511200076538052698) (lf 14295867589) (lf 14295867589)) (node (lf 1004422578034032798) (lf 7969759133148945661972) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 2214731789) (lf 3391851) (lf 2214731789) (lf 2214731789)) (node (lf 11879637157) (lf 8412679153700431380508) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 1130511268542185492) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 8191246174918057443370) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7822230220957683957892) (lf 1008892084880637963) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 1035922479409578028) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 1130522264866586662) (lf 14430134467) (lf 14430134467)) (lf 991351)) (node (node (lf 102814874558611) (lf 1035947767908483083) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 981886980462428218) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930391) (lf 7305586267904576503816) (lf 136904298930391) (lf 136904298930391)) (lf 3260685))) (node (node (node (lf 10268844169) (lf 3342663) (lf 10268844169) (lf 10268844169)) (node (lf 2617548835) (lf 9150566928849641881624) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511622) (lf 1117018059967381604) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123709622460577) (lf 8191048005539336503318) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (node (lf 58827831861283) (lf 7896017206044386557996) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854109071898132620) (lf 1130512368188047382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1630361895557480490) (lf 130854635241534) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7895918115861830975622) (lf 918833285130780683) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450129) (lf 8412634130898297126964) (lf 1450129) (lf 1450129)) (node (lf 121510599237829) (lf 1130522265537675312) (lf 121510599237829) (lf 121510599237829)) (lf 13872496543863466164312)) (node (node (lf 18143888187405) (lf 136347495776263) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074909) (lf 8412679180088710447180) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 1071978766232436744) (lf 52232909840411) (lf 52232909840411)) (lf 3326231))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 155653) (lf 155653)) (node (lf 10478020865789331144716) (lf 7822122132363240767512) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1432179320012783646) (lf 8486511192379956658252) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122610379350171) (lf 6051198665889813790732) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 352267) (lf 3375437) (lf 352267) (lf 352267)) (node (lf 11208532131) (lf 8486529178191163850776) (lf 11208532131) (lf 11208532131)) (node (lf 14430101703) (lf 138002668888144) (lf 14430101703) (lf 14430101703)) (node (lf 9445746397716005126304) (lf 720658410730946582) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 810742498040643628) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 137998776467478) (lf 5436465223) (lf 5436465223)) (node (lf 16040902862) (lf 8191327257303536304202) (lf 16040902862) (lf 16040902862))) (node (node (lf 18143619768329) (lf 1008905281637974068) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550840499) (lf 8043735278220454035508) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406036) (lf 1130517868430622782) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056411))) (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 2214846487) (lf 774702705905336344) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 9150566961834990714964) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 675616916899020812) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891648401540) (lf 3490135) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10773132750418740527108) (lf 9150359765465805717532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 972891882010476680) (lf 666609718516678668) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 55531981545509) (lf 8191327228716233981974) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 29139004465171) (lf 3506559) (lf 29139004465171) (lf 29139004465171)) (node (lf 26941055082509) (lf 8486421102795223040044) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 138004682457114) (lf 1712209) (lf 1712209)) (lf 811059)) (node (node (lf 88520954929301) (lf 1035930175722176523) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025196665124454420) (lf 9150566944242804670516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 138002266128458) (lf 135804250415255) (lf 135804250415255)) (lf 210014640521278))) (node (node (node (lf 10000343173) (lf 3260721) (lf 10000343173) (lf 10000343173)) (node (lf 12819095703) (lf 8412553050711841521688) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 8412724221582542372950) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 6124994653782087483412) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (node (lf 1324083581831888902) (lf 8265060165114212745244) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 120410282221763) (lf 999876090942701580) (lf 120410282221763) (lf 120410282221763)) (node (lf 65427989127239) (lf 792723701350400036) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 99516071190661) (lf 1026904284635267083) (lf 99516071190661) (lf 99516071190661)) (node (lf 1062946280693858444) (lf 8412697176895033917484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 1130512369127571492) (lf 6107603027) (lf 6107603027)) (lf 1728691)) (node (node (lf 50031738724379) (lf 1117009264881107028) (lf 50031738724379) (lf 50031738724379)) (node (lf 135251876954262) (lf 8265096210403906191418) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526963769429) (lf 7453115184498247565320) (lf 66526963769429) (lf 66526963769429)) (lf 3514795))) (node (node (node (lf 1368199) (lf 3309887) (lf 1368199) (lf 1368199)) (node (lf 88521223381137) (lf 9150539907251877609496) (lf 88521223381137) (lf 88521223381137)) (node (lf 15369543813) (lf 9150612001129799385178) (lf 15369543813) (lf 15369543813)) (node (lf 53332287299617) (lf 1071961174851436564) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5435957257) (lf 3285391) (lf 5435957257) (lf 5435957257)) (node (lf 11812520100) (lf 8486511165991677591580) (lf 11812520100) (lf 11812520100)) (node (lf 114912724082885) (lf 1130522263658627092) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108016365720617126) (lf 130853293064234) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 84023517438318590189256710) (lf 918828891043889196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 7896044232040197341236) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 1130511270018580522) (lf 48933972369477) (lf 48933972369477)) (lf 7986798679)) (node (node (lf 120409073868947) (lf 1035951068658057312) (lf 120409073868947) (lf 120409073868947)) (node (lf 11584825526706189451290) (lf 8486529196882861523002) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930389) (lf 7969714090555602108424) (lf 136904298930389) (lf 136904298930389)) (lf 3244303)))) (node (node (node (node (lf 155659) (lf 3440925) (lf 155659) (lf 155659)) (node (lf 86322065875085) (lf 8486204919017992585240) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 1035940071595622476) (lf 1564847) (lf 1564847)) (node (lf 9224371956933029675210) (lf 7010429357724455305228) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 80999653353768227677749252) (lf 3178833) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11476983971) (lf 9150620972045170425880) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1130485978969063432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040483) (lf 7674593214670058078230) (lf 6913040483) (lf 6913040483))) (node (node (lf 5570256915) (lf 3375485) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 7896044227642150830124) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989319) (lf 1130494776270176282) (lf 6375989319) (lf 6375989319)) (node (lf 131407076245678) (lf 1071978771601145944) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 48929945346057) (lf 1035926877187244039) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466531) (lf 954862084163272756) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1130512371275055172) (lf 1761367) (lf 1761367)) (lf 2056429))) (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 4228112411) (lf 7822230218754297856024) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 9150593983432754987092) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 7969759128750899150860) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 253969) (lf 3440987) (lf 253969) (lf 253969)) (node (lf 15369281699) (lf 7896017197248293535772) (lf 15369281699) (lf 15369281699)) (node (lf 118761216049288) (lf 1103466580496564236) (lf 118761216049288) (lf 118761216049288)) (node (lf 13134604253569890156580) (lf 8191210137324945391642) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 46732801155093) (lf 810731504870522904) (lf 46732801155093) (lf 46732801155093)) (node (lf 11068316686594672508940) (lf 8043735273822407524396) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6510223377) (lf 1130500274231050272) (lf 6510223377) (lf 6510223377)) (lf 2056437)) (node (node (lf 119307817394327) (lf 1116994970222804999) (lf 119307817394327) (lf 119307817394327)) (node (lf 1098977826827436180) (lf 9150593965840568942644) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 138002668781648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105569))) (node (node (node (lf 11074117765) (lf 3178809) (lf 11074117765) (lf 11074117765)) (node (lf 1318945) (lf 7822338305145354944536) (lf 1318945) (lf 1318945)) (node (lf 11953940561512599404548) (lf 8486529212276024311894) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 122610245099727) (lf 675621314945531924) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695879) (lf 3359079) (lf 1695879) (lf 1695879)) (node (lf 10847144907794593103878) (lf 7896161312436369653788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860593524939) (lf 1130488178797658132) (lf 119860593524939) (lf 119860593524939)) (node (lf 13208400238713586335814) (lf 8191327237512327004198) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 117108525670533) (lf 1116976279532273688) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228259887) (lf 8412724198492798189612) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 138004682539044) (lf 5839151123) (lf 5839151123)) (lf 958549)) (node (node (lf 85231410240267290920763402) (lf 1026938369496236039) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 20938391576) (lf 8265105217603160948794) (lf 20938391576) (lf 20938391576)) (node (lf 12691792317210438565912) (lf 7969660047360073564168) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3227913))) (node (node (node (lf 9739988966106397196292) (lf 3195205) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15100813469) (lf 8486466127796380549144) (lf 15100813469) (lf 15100813469)) (node (lf 125908377182341) (lf 8486529217773582450784) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401054597152) (lf 8191327227616722354196) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 9731940489) (lf 3457393) (lf 9731940489) (lf 9731940489)) (node (lf 11812503688) (lf 1026906484061798428) (lf 11812503688) (lf 11812503688)) (node (lf 121510062301381) (lf 1130488178931875862) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121032807) (lf 999895881279586352) (lf 8121032807) (lf 8121032807))) (node (node (lf 10268893331) (lf 981879285827190828) (lf 10268893331) (lf 10268893331)) (node (lf 3288702993) (lf 8486340042399976734772) (lf 3288702993) (lf 3288702993)) (node (lf 12544308436063486623764) (lf 1130522265135022122) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16577781975)) (node (node (lf 981886983818403986) (lf 1035953265466703883) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1126004372998078618) (lf 1116994970223198266) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136903762026649) (lf 7453367386077380771848) (lf 136903762026649) (lf 136903762026649)) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3178785) (lf 548883) (lf 548883)) (node (lf 121506840682637) (lf 6862963498122637312024) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248542897) (lf 8265105231896812109908) (lf 17248542897) (lf 17248542897)) (node (lf 9224371956382669815962) (lf 7674512144379207122956) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 112710479126669) (lf 3375445) (lf 112710479126669) (lf 112710479126669)) (node (lf 15235113123) (lf 7527046286976412385308) (lf 15235113123) (lf 15235113123)) (node (lf 14564335815) (lf 1130496974085505032) (lf 14564335815) (lf 14564335815)) (node (lf 7181492323) (lf 7305676347593705472022) (lf 7181492323) (lf 7181492323))) (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (node (lf 102266259726498) (lf 8486340038001930223660) (lf 102266259726498) (lf 102266259726498)) (node (lf 16040730831) (lf 1130507970409906202) (lf 16040730831) (lf 16040730831)) (lf 24696913968)) (node (node (lf 1677893641) (lf 98965107064884) (lf 1677893641) (lf 1677893641)) (node (lf 1482805) (lf 8412679166894570913844) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 138004682801220) (lf 52232641470535) (lf 52232641470535)) (lf 2105565))) (node (node (node (lf 1409359877) (lf 3309867) (lf 1409359877) (lf 1409359877)) (node (lf 6375858207) (lf 8412526029114077249560) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1035944469642133588) (lf 14161584323) (lf 14161584323)) (node (lf 6510338079) (lf 7969903243938975268876) (lf 6510338079) (lf 6510338079))) (node (node (lf 385035) (lf 3318163) (lf 385035) (lf 385035)) (node (lf 15369347237) (lf 8486313007608072929308) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 1130494775330652172) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307497435301) (lf 1071975468905463834) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 99516071190675) (lf 954846689523597323) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390292621) (lf 954857686116761644) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206735) (lf 1130517866417356832) (lf 15101206735) (lf 15101206735)) (lf 2023651)) (node (node (lf 7969714099905612644488) (lf 1117004865827602439) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12013854871) (lf 1035926877456089140) (lf 12013854871) (lf 12013854871)) (node (lf 9076798001593970114710) (lf 138003205652568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 3309881) (lf 13221798021) (lf 13221798021)) (node (lf 10625473221738958618640) (lf 8412634115505134338072) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15369543875) (lf 9150621006130030886998) (lf 15369543875) (lf 15369543875)) (node (lf 1008928926708973726) (lf 1071946881200062484) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 927837191354318982) (lf 3228009) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15503581351) (lf 954848890023739420) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 1130496974890811412) (lf 44535388921925) (lf 44535388921925)) (node (lf 127008828350631) (lf 792726999885283370) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7822122132367603810436) (lf 954848891969896476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 8486529189186280128556) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1130512369261789222) (lf 14295916739) (lf 14295916739)) (lf 2007253)) (node (node (lf 85232590957989897410068490) (lf 1035945568885194763) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638710399003) (lf 8265123232001670463546) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043093) (lf 5903633718300100444168) (lf 136903762043093) (lf 136903762043093)) (lf 3178765))) (node (node (node (lf 10268778629) (lf 3227975) (lf 10268778629) (lf 10268778629)) (node (lf 15100813457) (lf 8412697165899917639704) (lf 15100813457) (lf 15100813457)) (node (lf 12027664488512300269574) (lf 9150621011627589025888) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025113761) (lf 130851816669204) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10805715081) (lf 3359091) (lf 10805715081) (lf 10805715081)) (node (lf 58827831877675) (lf 6862999537914772619308) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 1130496975025029142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 199018786078794) (lf 1071975471321382974) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 10671546515) (lf 1116987274648551468) (lf 10671546515) (lf 10671546515)) (node (lf 1450159) (lf 7896125296833490157620) (lf 1450159) (lf 1450159)) (node (lf 119311307530437) (lf 1130512369932877872) (lf 119311307530437) (lf 119311307530437)) (lf 8121147497)) (node (node (lf 18143888236557) (lf 126450951569419) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124077) (lf 9150539935839179931724) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 8191327221019652587528) (lf 16711884953) (lf 16711884953)) (lf 3227927)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 990878240020267148) (lf 8043555118842196099096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17181425840) (lf 9150548947436481200212) (lf 17181425840) (lf 17181425840)) (node (lf 14832853149) (lf 1071938084570038284) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 55528894275619) (lf 8264916049926136627228) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027366537) (lf 1130522262853320712) (lf 14027366537) (lf 14027366537)) (node (lf 15504007363) (lf 7453367393773962166294) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 26941055131661) (lf 7896125292435443646508) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1130517866014703642) (lf 14966972615) (lf 14966972615)) (lf 958563)) (node (node (lf 48930482233353) (lf 1116991671687872523) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094074917) (lf 8265123228703135580212) (lf 4094074917) (lf 4094074917)) (node (lf 119311441748119) (lf 138004682817606) (lf 119311441748119) (lf 119311441748119)) (lf 1153058959936815324))) (node (node (node (lf 2483200005) (lf 3522861) (lf 2483200005) (lf 2483200005)) (node (lf 14966595743) (lf 7822257240352062128152) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 8412697199984778100822) (lf 15235342531) (lf 15235342531)) (node (lf 6376054863) (lf 999876090070286348) (lf 6376054863) (lf 6376054863))) (node (node (lf 647215) (lf 3490145) (lf 647215) (lf 647215)) (node (lf 125906229502117) (lf 8412553052910864777244) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385855918090) (lf 1130511268005314572) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9003074083391570215076) (lf 8191327234213792120864) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 117110136283283) (lf 1008889888475185176) (lf 117110136283283) (lf 117110136283283)) (node (lf 130303739076749) (lf 8412679162496524402732) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 1130494776941264932) (lf 15101206673) (lf 15101206673)) (lf 2056403)) (node (node (lf 972865490711117960) (lf 1026937272333533268) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16577257623) (lf 8043699252721969889338) (lf 16577257623) (lf 16577257623)) (node (lf 48934106603545) (lf 138004683014238) (lf 48934106603545) (lf 48934106603545)) (lf 3318163))) (node (node (node (lf 319495) (lf 3522875) (lf 319495) (lf 319495)) (node (lf 10625756950164750401552) (lf 8265096191712208519192) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15369609413) (lf 1008926170412744794) (lf 15369609413) (lf 15369609413)) (node (lf 1843297) (lf 765693307493105684) (lf 1843297) (lf 1843297))) (node (node (lf 3288473613) (lf 3441003) (lf 3288473613) (lf 3288473613)) (node (lf 11208532105) (lf 8486466129995403804700) (lf 11208532105) (lf 11208532105)) (node (lf 12248998395249496195084) (lf 1130512368053829652) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1108016365720846534) (lf 8191327239711350259754) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7822230220957885309060) (lf 1026906486007955484) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745452199) (lf 9150620983040286703660) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 1130525563401519142) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 120407060603027) (lf 1117012562409111559) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 9150566947541339553850) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 7969669054559328321544) (lf 16711885015) (lf 16711885015)) (lf 3293453))) (node (node (node (lf 1187977) (lf 3162443) (lf 1187977) (lf 1187977)) (node (lf 2885984291) (lf 8412724187497681911832) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1117019159479009382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345375905) (lf 6125039690877872898070) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 14027071633) (lf 3375481) (lf 14027071633) (lf 14027071633)) (node (lf 90067113590792198824411146) (lf 8043591158634331406380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 1130514567211335702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 7969903274725300846660) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 954862086109429812) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 8486421107193269551156) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 1130525564072607792) (lf 121510599237781) (lf 121510599237781)) (lf 1153058410315284696)) (node (node (lf 33537319477269) (lf 6346382606463792283672) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094009373) (lf 8486466156383682871372) (lf 4094009373) (lf 4094009373)) (node (lf 1558297154224275530) (lf 130851011362824) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490073))))) (node (node (node (node (node (lf 286725) (lf 3293467) (lf 286725) (lf 286725)) (node (lf 10478020867438799912972) (lf 7895909108658213191704) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564859) (lf 9150593979034708475980) (lf 1564859) (lf 1564859)) (node (lf 122610245066955) (lf 6124985642184786214924) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 614411) (lf 3391821) (lf 614411) (lf 614411)) (node (lf 11476967587) (lf 1026904285038542872) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 16846274677) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397715736690848) (lf 7305649325995941199894) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 9150395803058917769260) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 138004682424342) (lf 6376005711) (lf 6376005711)) (node (lf 16040902830) (lf 1071975472126689354) (lf 16040902830) (lf 16040902830))) (node (node (lf 2214797335) (lf 1008905279020367883) (lf 2214797335) (lf 2214797335)) (node (lf 12148170915) (lf 8265096207105371308084) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 1130522266477199422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056379))) (node (node (node (lf 1597575) (lf 3260711) (lf 1597575) (lf 1597575)) (node (lf 4228128799) (lf 9150359763266782461976) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 8412724220483030745172) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 6272586616372495335436) (lf 14832803997) (lf 14832803997))) (node (node (lf 918828892453732493) (lf 3342681) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10773348923200854310916) (lf 6862999529118679597084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114362498449544) (lf 1103463281961631756) (lf 114362498449544) (lf 114362498449544)) (node (lf 57731139018789) (lf 972859989864153110) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 29139004497941) (lf 123154362793995) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538393350157) (lf 918828889097732140) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465229) (lf 1130493677161185312) (lf 5436465229) (lf 5436465229)) (lf 679987)) (node (node (lf 84122774184073) (lf 102261695397895) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517816152213) (lf 8412724202890844700724) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 138004682850378) (lf 122609976631495) (lf 122609976631495)) (lf 25636356158))) (node (node (node (lf 11074084997) (lf 3309873) (lf 11074084997) (lf 11074084997)) (node (lf 14966579351) (lf 8486340027006813945880) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 8486511197877514797142) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195679) (lf 7305586274501646270484) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1695889) (lf 3424613) (lf 1695889) (lf 1695889)) (node (lf 10847144907794593103878) (lf 8412634117704157593628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 1130525561656688652) (lf 120410416439491) (lf 120410416439491)) (node (lf 57731273252903) (lf 972867686445547556) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117108257235077) (lf 1035911484024225799) (lf 117108257235077) (lf 117108257235077)) (node (lf 1433647) (lf 8486484153190006341676) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 1130514568150859812) (lf 5704933443) (lf 5704933443)) (lf 9224480056518695862450)) (node (node (lf 50029859659795) (lf 1117009263874179083) (lf 50029859659795) (lf 50029859659795)) (node (lf 135252682260630) (lf 8486457139288823463994) (lf 135252682260630) (lf 135252682260630)) (node (lf 53332287332377) (lf 7674476113383164837896) (lf 53332287332377) (lf 53332287332377)) (lf 3383707))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 10805813401) (lf 8043744270026546003992) (lf 10805813401) (lf 10805813401)) (node (lf 125908377247941) (lf 1035947768177016922) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457315920) (lf 8191246162823429537812) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 3288604689) (lf 3375473) (lf 3288604689) (lf 3288604689)) (node (lf 96768164659336) (lf 1008892085552283676) (lf 96768164659336) (lf 96768164659336)) (node (lf 121510062301387) (lf 1130525562193559572) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870067985174806694) (lf 8191327243009885143088) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256777027746147745798) (lf 963864884028997639) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16040583343) (lf 8043618184630142189620) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 1130512369530224682) (lf 46734814781461) (lf 46734814781461)) (lf 16712130791)) (node (node (lf 837756402579759250) (lf 1035951066443415563) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911276699) (lf 1026922976736215098) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622493337) (lf 8191075019440519381000) (lf 123709622493337) (lf 123709622493337)) (lf 3260687)))) (node (node (node (node (lf 286731) (lf 3473693) (lf 286731) (lf 286731)) (node (lf 121506572230805) (lf 702645111867277336) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564831) (lf 9150621000632472748108) (lf 1564831) (lf 1564831)) (node (lf 9224371956933029675162) (lf 7231790286609372577804) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 81000833945388945089052676) (lf 3211601) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12013854883) (lf 1116976278525526040) (lf 12013854883) (lf 12013854883)) (node (lf 14027382981) (lf 1130488177992351752) (lf 14027382981) (lf 14027382981)) (node (lf 7181475939) (lf 7969741119849947774998) (lf 7181475939) (lf 7181475939))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 95669055742114) (lf 8043618180232095678508) (lf 95669055742114) (lf 95669055742114)) (node (lf 14027448523) (lf 1130496975293464602) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 130856380072024) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5972893719) (lf 1035926879402246196) (lf 5972893719) (lf 5972893719)) (node (lf 1466515) (lf 9150539922645040398388) (lf 1466515) (lf 1466515)) (node (lf 52232775721031) (lf 1130514570298343492) (lf 52232775721031) (lf 52232775721031)) (lf 2056413))) (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6375596059) (lf 7896017195049270280216) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 8486529211176512684116) (lf 5570650179) (lf 5570650179)) (node (lf 6510338139) (lf 765688909446594572) (lf 6510338139) (lf 6510338139))) (node (node (lf 385041) (lf 3473755) (lf 385041) (lf 385041)) (node (lf 125905692565667) (lf 8043591149838238384156) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1130488178260787212) (lf 1663051) (lf 1663051)) (node (lf 13134604255219358924836) (lf 7969876230037792391194) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 46732801187861) (lf 837753102634795032) (lf 46732801187861) (lf 46732801187861)) (node (lf 11068316684945203691532) (lf 8265096202707324796972) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12396644407632502292496) (lf 1130507970812559392) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007267)) (node (node (lf 119307280507017) (lf 1116994971229945914) (lf 119307280507017) (lf 119307280507017)) (node (lf 134152566636692) (lf 8486529193584326639668) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061571222) (lf 138004682899536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3211577) (lf 13221601413) (lf 13221601413)) (node (lf 53328528793625) (lf 7896125281440327368728) (lf 53328528793625) (lf 53328528793625)) (node (lf 11953940565911115702276) (lf 1026938369899003990) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 122610245099679) (lf 7969714097152671875092) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1433759) (lf 3408231) (lf 1433759) (lf 1433759)) (node (lf 1368227) (lf 8265096193911231774748) (lf 1368227) (lf 1368227)) (node (lf 119860459299010) (lf 1130491477332590612) (lf 119860459299010) (lf 119860459299010)) (node (lf 13208400238713586335782) (lf 972868785957175334) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 117110136348821) (lf 810733703893778460) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 8486511174787770613804) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 1130496976098770982) (lf 6107586579) (lf 6107586579)) (lf 958517)) (node (node (lf 85232590831888008332066826) (lf 1026938371845161046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 20938948660) (lf 8412679170193105797178) (lf 20938948660) (lf 20938948660)) (node (lf 12691900407449987498008) (lf 666607518621007880) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3260681))) (node (node (node (lf 1188959098322862084) (lf 3227973) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10805780625) (lf 963853890255241240) (lf 10805780625) (lf 10805780625)) (node (lf 8412670172895966150788) (lf 1026943867457142880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025212065) (lf 972858890352525332) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10805715085) (lf 3482023) (lf 10805715085) (lf 10805715085)) (node (lf 1400875) (lf 9150611967044938924060) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1130491477466808342) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121032805) (lf 1071978768916791344) (lf 8121032805) (lf 8121032805))) (node (node (lf 118207768879251) (lf 1008900883591462956) (lf 118207768879251) (lf 118207768879251)) (node (lf 1369121227842879504) (lf 837768493851426868) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974708232082422267924) (lf 1130525563669954602) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023655)) (node (node (lf 981886983952621714) (lf 1117018059967332359) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126004372998013082) (lf 7896161338824648720460) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711950553) (lf 7674728314962298044424) (lf 16711950553) (lf 16711950553)) (lf 3195157)))) (node (node (node (node (lf 548899) (lf 3211553) (lf 548899) (lf 548899)) (node (lf 720662262378037388) (lf 7527046284777389129752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17248542881) (lf 8412679184486756958292) (lf 17248542881) (lf 17248542881)) (node (lf 15101305051) (lf 7969660049559096819724) (lf 15101305051) (lf 15101305051))) (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (node (lf 8338730055520019054755) (lf 7822194192156302082076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382921) (lf 1130507969201946632) (lf 14027382921) (lf 14027382921)) (node (lf 15504023779) (lf 8191120063133374562326) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 837764095804915756) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1130511268944838682) (lf 13893198023) (lf 13893198023)) (lf 24696717360)) (node (node (lf 48929945329673) (lf 98963160465419) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074931) (lf 8486466143189543338036) (lf 4094074931) (lf 4094074931)) (node (lf 47834326425623) (lf 1130514570432561222) (lf 47834326425623) (lf 47834326425623)) (lf 2007277))) (node (node (node (lf 2483101701) (lf 3375405) (lf 2483101701) (lf 2483101701)) (node (lf 10805829787) (lf 8486313005409049673752) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 9150621005030519259220) (lf 15235326147) (lf 15235326147)) (node (lf 6376087639) (lf 8191327223218675843084) (lf 6376087639) (lf 6376087639))) (node (node (lf 253959) (lf 3375457) (lf 253959) (lf 253959)) (node (lf 12148056197) (lf 810733701947621404) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 1130496974353940492) (lf 58829979639883) (lf 58829979639883)) (node (lf 1099008066820260036) (lf 999883786651680794) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 117108257235091) (lf 963853892201398296) (lf 117108257235091) (lf 117108257235091)) (node (lf 95119232770189) (lf 9150539918246993887276) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 1130522264463933472) (lf 15101206733) (lf 15101206733)) (lf 2023635)) (node (node (lf 972865490711134356) (lf 1117004865827602443) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819161239) (lf 9150620987438333214772) (lf 12819161239) (lf 12819161239)) (node (lf 1777753) (lf 138004682965080) (lf 1777753) (lf 1777753)) (lf 3227907))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 87046200935750735069642768) (lf 8486421091800106762264) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 1117010363385987158) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926708908190) (lf 7969741118750436147220) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 1892519) (lf 9150539909450900865052) (lf 1892519) (lf 1892519)) (node (lf 44535388921869) (lf 1130500273425743892) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941383) (lf 7969876238833885413418) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7822230220957885309074) (lf 963856091224653852) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702695) (lf 1026915280154820652) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1130514568285077542) (lf 14295916691) (lf 14295916691)) (lf 2007221)) (node (node (lf 102815008792731) (lf 1117010364392734806) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064422427) (lf 8412697184591615311930) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311441764505) (lf 6124994647185017716744) (lf 119311441764505) (lf 119311441764505)) (lf 3195149))) (node (node (node (lf 10268778629) (lf 3260743) (lf 10268778629) (lf 10268778629)) (node (lf 8264866511433774596240) (lf 8486484142194890063896) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027736546106338197510) (lf 1117015860944126048) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709890961569) (lf 5903651740395191353366) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11879456905) (lf 3424627) (lf 11879456905) (lf 11879456905)) (node (lf 32438747488291) (lf 7527082324569524437036) (lf 32438747488291) (lf 32438747488291)) (node (lf 8117504253868195217548) (lf 1130500273559961622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 199018786078762) (lf 999903577860980798) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 14429642899) (lf 837768495797583924) (lf 14429642899) (lf 14429642899)) (node (lf 1450157) (lf 8043699249423435006004) (lf 1450157) (lf 1450157)) (node (lf 119311307530389) (lf 1130514568956166192) (lf 119311307530389) (lf 119311307530389)) (lf 8121147481)) (node (node (lf 33537319477275) (lf 1117019160485757030) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124061) (lf 8043744298613848326220) (lf 4094124061) (lf 4094124061)) (node (lf 9150593986187843240088) (lf 972852293282758664) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3277079)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 990879889489035404) (lf 8264916047727113371672) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17181425824) (lf 8265123246295321624660) (lf 17181425824) (lf 17181425824)) (node (lf 15101305045) (lf 7231799293808627335180) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552966797) (lf 3359063) (lf 112711552966797) (lf 112711552966797)) (node (lf 29140078338053) (lf 8412490002516081475612) (lf 29140078338053) (lf 29140078338053)) (node (lf 14564237449) (lf 1130525561388253192) (lf 14564237449) (lf 14564237449)) (node (lf 15504007331) (lf 7674728322658879438870) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 33538124898341) (lf 8043699245025388494892) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714439) (lf 1130522264061280282) (lf 16040714439) (lf 16040714439)) (lf 974947)) (node (node (lf 5972959257) (lf 954865384644313146) (lf 5972959257) (lf 5972959257)) (node (lf 4094074901) (lf 8412697181293080428596) (lf 4094074901) (lf 4094074901)) (node (lf 122610110881991) (lf 1130517869235929162) (lf 122610110881991) (lf 122610110881991)) (lf 7986733119))) (node (node (node (lf 4630683653) (lf 3178801) (lf 4630683653) (lf 4630683653)) (node (lf 10671579287) (lf 7896044216647034552344) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 8486484176279750525014) (lf 14161633475) (lf 14161633475)) (node (lf 6376054815) (lf 1071978766500872204) (lf 6376054815) (lf 6376054815))) (node (node (lf 81605370723245044590002182) (lf 3514795) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 125905692565637) (lf 8486340029205837201436) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 1130512367516958732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1099008066820014244) (lf 972865487422292000) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 86321931657349) (lf 1008889885857349643) (lf 86321931657349) (lf 86321931657349)) (node (lf 792728653582860428) (lf 963864885371519020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 1130496975964553252) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056371)) (node (node (lf 1269787) (lf 1035944471588290644) (lf 1269787) (lf 1269787)) (node (lf 104465551376534) (lf 918836585679126586) (lf 104465551376534) (lf 104465551376534)) (node (lf 66526963769431) (lf 16846274664) (lf 66526963769431) (lf 66526963769431)) (lf 3350935))) (node (node (node (lf 581639) (lf 3162431) (lf 581639) (lf 581639)) (node (lf 10805829789) (lf 8412670144302153367576) (lf 10805829789) (lf 10805829789)) (node (lf 13758931077) (lf 9150593986731289870426) (lf 13758931077) (lf 13758931077)) (node (lf 53332690018385) (lf 7969786154746709934100) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5435957261) (lf 3457387) (lf 5435957261) (lf 5435957261)) (node (lf 11879637129) (lf 9150548916650155622428) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920104460) (lf 1130514567077117972) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1108016365720846502) (lf 972870984980430890) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1237015) (lf 1035913685262712860) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 1116987273641803820) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 138004682555430) (lf 14698569923) (lf 14698569923)) (lf 8121147479)) (node (node (lf 120409073885339) (lf 1117012563415990362) (lf 120409073885339) (lf 120409073885339)) (node (lf 11584834534455804051498) (lf 8412724206189379584058) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14564384921) (lf 8191029983444245594120) (lf 14564384921) (lf 14564384921)) (lf 3326221))) (node (node (node (lf 1253513) (lf 3195211) (lf 1253513) (lf 1253513)) (node (lf 2886000675) (lf 8486511163792654336024) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 137999045009434) (lf 13893165251) (lf 13893165251)) (node (lf 9445746397716005191888) (lf 7305631311597431685142) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 14027202705) (lf 3408249) (lf 14027202705) (lf 14027202705)) (node (lf 90068884478223274941366282) (lf 8264952087519248678956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 1130517865746268182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 1071978770258968644) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619768341) (lf 963869285364187188) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 918833287144243252) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 138004682637360) (lf 119311307415701) (lf 119311307415701)) (lf 140754200477940)) (node (node (lf 10477894764999764770828) (lf 6641530511643681980440) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564735) (lf 9150548943038434689100) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 5534689831825006821388) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162395))))) (node (node (node (node (node (lf 548869) (lf 3375389) (lf 548869) (lf 548869)) (node (lf 88521223397525) (lf 8264843990133075312664) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 8486529206778466173004) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 6272559594774731063308) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155085) (lf 3457357) (lf 1155085) (lf 1155085)) (node (lf 12013838499) (lf 9150611964845915668504) (lf 12013838499) (lf 12013838499)) (node (lf 15503909063) (lf 1130480481410842632) (lf 15503909063) (lf 15503909063)) (node (lf 9445746396616225063072) (lf 7231871356900223533078) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 7527109346167288709164) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 1130491477735243802) (lf 5302214727) (lf 5302214727)) (node (lf 131407076245678) (lf 1071975472529342544) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 48930482233367) (lf 1026919677798285319) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170899) (lf 8412670159695316156468) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1130525565012131902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 25502318652))) (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (node (lf 6375612447) (lf 6862999526919656341528) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 8486511196778003169364) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 738667311682322444) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828892453707908) (lf 3359067) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11611185315) (lf 7527082315773431414812) (lf 11611185315) (lf 11611185315)) (node (lf 118760544960648) (lf 1130484879725854732) (lf 118760544960648) (lf 118760544960648)) (node (lf 13134604255219359170628) (lf 999881587628425238) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 46731190542357) (lf 126452897726475) (lf 46731190542357) (lf 46731190542357)) (node (lf 11068316686594672508964) (lf 9150503889449974857772) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6510223439) (lf 1130494776672829472) (lf 6510223439) (lf 6510223439)) (lf 13651122103079349665842)) (node (node (lf 119307280507029) (lf 102263641948218) (lf 119307280507029) (lf 119307280507029)) (node (lf 134152566751396) (lf 8486511179185817124916) (lf 134152566751396) (lf 134152566751396)) (node (lf 122609976533143) (lf 1130522267685158992) (lf 122609976533143) (lf 122609976533143)) (lf 17249018081))) (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (node (lf 14966841503) (lf 837753100688637976) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021381) (lf 1008923971389489238) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025162959) (lf 7969669061156398088212) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1302663) (lf 3457381) (lf 1302663) (lf 1302663)) (node (lf 1324114368157466630) (lf 918820093004709916) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 981897982156300482) (lf 138004682342412) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 56631493189671) (lf 130852890411044) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117110136316053) (lf 1035911486239457304) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 981879283881033772) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 1130517866685792292) (lf 5704933395) (lf 5704933395)) (lf 991349)) (node (node (lf 50031738740763) (lf 981902375571374166) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989973884518550) (lf 9150539925943575281722) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526426865689) (lf 5534689829625983565832) (lf 66526426865689) (lf 66526426865689)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 123705863938201) (lf 8265105198911463276568) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289221) (lf 9150621008329054142554) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315872) (lf 8191264177221939052564) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 5436088337) (lf 3408241) (lf 5436088337) (lf 5436088337)) (node (lf 11141415048) (lf 9150593952646429409308) (lf 11141415048) (lf 11141415048)) (node (lf 114912724082829) (lf 134700107366420) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274597) (lf 972874283515314224) (lf 7047274597) (lf 7047274597))) (node (node (lf 10256777031044749778950) (lf 963864884028997643) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1450033) (lf 8264979113515059462196) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1130514568553513002) (lf 48933972254741) (lf 48933972254741)) (lf 16712130775)) (node (node (lf 981871590655615122) (lf 1117015861950873696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911211163) (lf 9150611983537613340730) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 720650714149552136) (lf 16711885013) (lf 16711885013)) (lf 3293455)))) (node (node (node (node (lf 548875) (lf 3490077) (lf 548875) (lf 548875)) (node (lf 88521223348365) (lf 9150287705672744402968) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325087) (lf 1117004865827848268) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 7305577262904345001996) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 81000834017446539126980612) (lf 3293521) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15235080355) (lf 6641602571436743295004) (lf 15235080355) (lf 15235080355)) (node (lf 14564253893) (lf 1130491476527284232) (lf 14564253893) (lf 14564253893)) (node (lf 6778806339) (lf 8191102048734865047574) (lf 6778806339) (lf 6778806339))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 102266259734699) (lf 8264979109117012951084) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027448519) (lf 1130500273828397082) (lf 14027448519) (lf 14027448519)) (node (lf 7047094321) (lf 130856782725214) (lf 7047094321) (lf 7047094321))) (node (node (lf 18143619751945) (lf 1035926877187244043) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824099) (lf 8043744285419708792884) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1130517868833275972) (lf 52232775720983) (lf 52232775720983)) (lf 2105589))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 4228112407) (lf 8043591147639215128600) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 1026937270387376212) (lf 13356277955) (lf 13356277955)) (node (lf 6510338135) (lf 792710507210866700) (lf 6510338135) (lf 6510338135))) (node (node (lf 647185) (lf 3490139) (lf 647185) (lf 647185)) (node (lf 12148121765) (lf 8264952078723155656732) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 1130491476795719692) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307497681093) (lf 8191327230915257237530) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 83417800140907063963435012) (lf 954846689523597319) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11068316686594672459788) (lf 8412670155297269645356) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448525) (lf 1130512368859136032) (lf 14027448525) (lf 14027448525)) (lf 2007219)) (node (node (lf 119307817394325) (lf 1116994970222805003) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819259559) (lf 1026919678201331764) (lf 12819259559) (lf 12819259559)) (node (lf 9076770979996205891734) (lf 999917872384557144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3227961) (lf 11074183301) (lf 11074183301)) (node (lf 53328528777241) (lf 8043699234030272217112) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758931139) (lf 9150611998930776129622) (lf 13758931139) (lf 13758931139)) (node (lf 1008928926708973774) (lf 8191075026037589147668) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1695903) (lf 3424615) (lf 1695903) (lf 1695903)) (node (lf 15503515811) (lf 8412670146501176623132) (lf 15503515811) (lf 15503515811)) (node (lf 119860593516738) (lf 1130493676355878932) (lf 119860593516738) (lf 119860593516738)) (node (lf 131407143526599) (lf 1071975469710770214) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136283269) (lf 918820090991050759) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243499) (lf 1008900881645305900) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 1130500274633703462) (lf 14430150867) (lf 14430150867)) (lf 2040053)) (node (node (lf 85232590957989897477251082) (lf 1026938369496236043) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 20938948632) (lf 8486466146488078221370) (lf 20938948632) (lf 20938948632)) (node (lf 123709622509781) (lf 1071938084301602824) (lf 123709622509781) (lf 123709622509781)) (lf 3293449))) (node (node (node (lf 1188963496369373188) (lf 3162439) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 123705863905425) (lf 9150548914451132366872) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 9150612004428334268512) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 1071975468502810644) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11879456909) (lf 3506545) (lf 11879456909) (lf 11879456909)) (node (lf 32438747504683) (lf 9150620974244193681436) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 1130493676490096662) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621361843598311524) (lf 130853695717424) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10671562903) (lf 1026915282100977708) (lf 10671562903) (lf 10671562903)) (node (lf 11879702701) (lf 9150422829054728552500) (lf 11879702701) (lf 11879702701)) (node (lf 12544308434414017740820) (lf 138004682588202) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023639)) (node (node (lf 1286173) (lf 1117018060974129252) (lf 1286173) (lf 1286173)) (node (lf 1126002723126591642) (lf 8265096220299510841420) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272217) (lf 8191246156226359771144) (lf 15101272217) (lf 15101272217)) (lf 3162391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990879889489084564) (lf 7822194189957278826520) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17248428193) (lf 8486466160781729382484) (lf 17248428193) (lf 17248428193)) (node (lf 14832853205) (lf 8191020978444014092300) (lf 14832853205) (lf 14832853205))) (node (node (lf 95118293049477) (lf 3424597) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 14564253833) (lf 1130514566271811592) (lf 14564253833) (lf 14564253833)) (node (lf 15369789635) (lf 7305703369191469744150) (lf 15369789635) (lf 15369789635))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131685) (lf 9150422824656682041388) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1130512368456482842) (lf 14966972619) (lf 14966972619)) (lf 202317119488048)) (node (node (lf 5972893717) (lf 1116991671687872519) (lf 5972893717) (lf 5972893717)) (node (lf 3557187621) (lf 963869283418030132) (lf 3557187621) (lf 3557187621)) (node (lf 52232641372183) (lf 1130517868967493702) (lf 52232641372183) (lf 52232641372183)) (lf 2007261))) (node (node (node (lf 4630585349) (lf 3391789) (lf 4630585349) (lf 4630585349)) (node (lf 10805829783) (lf 810731502924365848) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1117009263874359380) (lf 13624729795) (lf 13624729795)) (node (lf 6376087631) (lf 972854492306014220) (lf 6376087631) (lf 6376087631))) (node (node (lf 385055) (lf 3408225) (lf 385055) (lf 385055)) (node (lf 15369412773) (lf 9150395794262824747036) (lf 15369412773) (lf 15369412773)) (node (lf 58829979607107) (lf 1130500272888872972) (lf 58829979607107) (lf 58829979607107)) (node (lf 1099008066820260004) (lf 1071978767440396314) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 99516339626131) (lf 981868290710913048) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390243469) (lf 8043744281021662281772) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 1130525562998865952) (lf 14027432081) (lf 14027432081)) (lf 2023603)) (node (node (lf 972861642219094152) (lf 963886877550231636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16577454247) (lf 1116991671688314932) (lf 16577454247) (lf 16577454247)) (node (lf 53332287348821) (lf 138003608305758) (lf 53332287348821) (lf 53332287348821)) (lf 3252619))) (node (node (node (lf 73735) (lf 3391803) (lf 73735) (lf 73735)) (node (lf 10625756950164884652048) (lf 9150503878454858579992) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 8412724223781565628506) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926440472734) (lf 747678908983590932) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1140957193) (lf 3359083) (lf 1140957193) (lf 1140957193)) (node (lf 15503515811) (lf 8265105201110486532124) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 1130507970007253012) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941351) (lf 8191237167718802685994) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7822230218758660702340) (lf 1008892084880637959) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 9150611975841031946284) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 1130517866820010022) (lf 14698602707) (lf 14698602707)) (lf 2023543)) (node (node (lf 120407194837147) (lf 1008926172358901850) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576115739) (lf 8486484160886587736122) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272279) (lf 6272568599774962565128) (lf 15101272279) (lf 15101272279)) (lf 3244301))) (node (node (node (lf 1122437) (lf 3293511) (lf 1122437) (lf 1122437)) (node (lf 1335331) (lf 981868288764755992) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 9150621013826612281444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709890896033) (lf 7010456384819777716246) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14026940553) (lf 3506547) (lf 14026940553) (lf 14026940553)) (node (lf 58827831894059) (lf 7822230229749414133804) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707800064226900869260) (lf 1130507970141470742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 199018785882154) (lf 1071978769856315454) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 14429708439) (lf 918833285130780679) (lf 14429708439) (lf 14429708439)) (node (lf 11879686289) (lf 8265060178308352278580) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 1130517867491098672) (lf 117112149942421) (lf 117112149942421)) (lf 8121032793)) (node (node (lf 15944730714125) (lf 1117019159478976523) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 8265105227498765598796) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 999873891047030792) (lf 1794139) (lf 1794139)) (lf 3293463)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 8412490000317058220056) (lf 1302559) (lf 1302559)) (node (lf 140750240481440) (lf 8486484175180238897236) (lf 140750240481440) (lf 140750240481440)) (node (lf 15101305037) (lf 7453160222693544607756) (lf 15101305037) (lf 15101305037))) (node (node (lf 774704907479523460) (lf 3408215) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 55528894341157) (lf 8486276978811053899804) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335753) (lf 137997836943368) (lf 14564335753) (lf 14564335753)) (node (lf 1035953273856082082) (lf 8191246163922941165590) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 24741897609229) (lf 8265060173910305767468) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1130525562596212762) (lf 16040845519) (lf 16040845519)) (lf 974931)) (node (node (lf 5972893705) (lf 963872583899070522) (lf 5972893705) (lf 5972893705)) (node (lf 3557072917) (lf 8486484157588052852788) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881943) (lf 1130522267282505802) (lf 122610110881943) (lf 122610110881943)) (lf 25636552798))) (node (node (node (lf 4630814725) (lf 3211569) (lf 4630814725) (lf 4630814725)) (node (lf 12819095707) (lf 8043618169236979400728) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 981902373625217110) (lf 15235375299) (lf 15235375299)) (node (lf 105784551419033653416149022) (lf 130851279798284) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187975) (lf 3539297) (lf 1187975) (lf 1187975)) (node (lf 8412526040113556504708) (lf 837755299711893532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113813212455107) (lf 1130514566540247052) (lf 113813212455107) (lf 113813212455107)) (node (lf 1892455) (lf 999887085186564128) (lf 1892455) (lf 1892455))) (node (node (lf 99516339658901) (lf 1026904284635267079) (lf 99516339658901) (lf 99516339658901)) (node (lf 1062946280693907620) (lf 9150548925446248644652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1130500274499485732) (lf 1728595) (lf 1728595)) (lf 1859795)) (node (node (lf 32437673631771) (lf 1035944469373550603) (lf 32437673631771) (lf 32437673631771)) (node (lf 135252682358950) (lf 9150503897146556252218) (lf 135252682358950) (lf 135252682358950)) (node (lf 53332287348761) (lf 5460866824533992112136) (lf 53332287348761) (lf 53332287348761)) (lf 3449251))) (node (node (node (lf 1122439) (lf 3244351) (lf 1122439) (lf 1122439)) (node (lf 10805829785) (lf 8486457120597125791768) (lf 10805829785) (lf 10805829785)) (node (lf 15369674949) (lf 8486529214475047567450) (lf 15369674949) (lf 15369674949)) (node (lf 53332690018337) (lf 792714905257377812) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 2214731785) (lf 3506539) (lf 2214731785) (lf 2214731785)) (node (lf 11879620745) (lf 8265123215508996046876) (lf 11879620745) (lf 11879620745)) (node (lf 1495237412451287052) (lf 1130517865612050452) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071983720075411622) (lf 1071975469979205674) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 47830836387863) (lf 1035913683047514123) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 7527109350565335220276) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1130500274902138922) (lf 14698569875) (lf 14698569875)) (lf 974951)) (node (node (lf 120407194820755) (lf 1117012562409111563) (lf 120407194820755) (lf 120407194820755)) (node (lf 11584834534455804051482) (lf 8486511182484352008250) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762043033) (lf 675614717875765256) (lf 136903762043033) (lf 136903762043033)) (lf 3162383))) (node (node (node (lf 106507) (lf 3244363) (lf 106507) (lf 106507)) (node (lf 3422871587) (lf 1008889886529028120) (lf 3422871587) (lf 3422871587)) (node (lf 14430036163) (lf 138000521404464) (lf 14430036163) (lf 14430036163)) (node (lf 8302034753247350751392) (lf 7969714098252183502870) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 90068884532267570048622602) (lf 8412526040109193527340) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1130522263792844822) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 8191327255104513048646) (lf 15906480301) (lf 15906480301))) (node (node (lf 13745439023113) (lf 981883683873701940) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840787) (lf 9150503893848021368884) (lf 3959840787) (lf 3959840787)) (node (lf 121510330671253) (lf 1130512370872401982) (lf 121510330671253) (lf 121510330671253)) (lf 1153058410315284696)) (node (node (lf 10478020867438799962132) (lf 6862891440528599253016) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4228341807) (lf 9150566957436944203852) (lf 4228341807) (lf 4228341807)) (node (lf 1558297154224209946) (lf 5682263784414951669772) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p40187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0a7edc91d11b3243c46c4fd9904e02f43dd87e69faf1e143c18fc89fa31e147e7c35d061d00e67e58d39082200e46be4fcb843e1e143c1822104463f2a01cc785043e3f4405b80b101561e243c1836706da108441e883f0f5e1ecc40f886f0faa3f3c1878fcd1ade36ec28885171b5a369405a8d5d076a34141148d2303d2081c1048ce9198e135401c808e816b02dc05a8fd584fa0b0a7e7c21f017202dc05a87831f9e348c114822d1a0a36ec1da86591aba162c2d382c31b3600542394fcf843e1e0c7e78fcd0caa36ea7e8c21f0f0603441b0835706ba3f346ae8d7d1ade36ec13e8fd10ca93f4e3388db49fa3087c05b80b101561e0c7e7836d1a4620f411087af1a7220ac13582fb038e06fc54c4fcf8f0a1e0c0f481ed04d6045469c82231a093f363c28783046208b47e5cd051a463f2608a81ec9f8f0db405e883d1f8b241c3ef4fc38f0603a41b6883d0f5e1f7c05e85010a063eda12bc7850f0603941b6883d10861ebc3dc87df103202f47dd8dbb0caa196c12b81ef1f7e07a46914fc19a4634e47df8fbb01021e343c287830bf22d1c58682f71532073410c82170ffe200c02480a30f661ee426887e1110212e405e842701ce364c2778dac9f7f07bc0f881f319d2331c7dec049013d3eee3c1850b0a123ede6cd8f651b4925be4b787890e621cac3be48eb8e261f063e088ea9f6b03d42104fb38eb21e8478ccf190ef125be4b78fb51b7a1cac3c587390d6a1cc43758fb3091e1b6a7d9c78316b22d1422d84531f662c8a7dac7390e561e2c35a87831f6925be4b78fb69f731efc6914fb78f161e243c187390e621cac35a877b1f6b116c2298b5d16922c9c7d9c4cd096636927d5c78d0e761cac7d54fb18a4613ca7d7c2b71ec53eae22f85808f7f1e143c181ec8eff1dfc5ab87bf12df36d43bb8dbc8f7f1ce439885b51f560b5436e477f92de1e0c5a18c8507fa3ebc6dd87a51232247c3e287bf112622843bf85b50bb217c42f186711676287c5978d390ec215242cc817d0ad51dfe3c487310e561dfa7d7c78316861e24398872b0c6a2cec2ec877e9f5b24743d0496f8f062d0c5a5862d12de36ea7d5c3fd16a63e9e3af87a112321f1447d86eb0ef10a3e3a984590c461602146c28d051e1d127bdc6271ef53e961368f8d86f210823e1c7c3120925be202824707fa2d2c3148f8d16ae102c3ac8f9d1232247c3e287bf112622d44508fa712de2cec32b864f0a2e3eac5978fa50ccd3eae3c187531f56154430b8a1f0c2217a42c18135028207927d2c24b0e8e15042cc856b02ba06140908a1f00fa06c24b7cfa70e8e25bc3148fad165e199c332824b0a463e9450f83c9049e064457f8a9d0ad615c43aa83811ec6150c22183a9009e0aa45a181370c9600b4069847f00f612927d2c1710bba3e940da853f024215aa7d6cfa712de18a42a78fab143e17547d24fab8ea60f2457f83810752053454e8fa9849e199a7d2c76f1f493e9e4b785b50b7a170c2e48b3b165e287c3b7854f1f4b05c42d7851b01a63e8e03c826d03713e860b883c29f3f070c0ff4f9d8eb21e8a423c90f108d3e6609f8f918eaa3e427c6cf9b0b6a3e2c59d83fd0c521d843d189190f8a224c2f985e7143e2cbc7cc874b1f193e461c083a88cd31e1c3348f9112193e660958f9907022bfa7cdc7691f113e663a7812102560ea457f4f97850e00b27cac6670e96150445c88970ad53e4e44a8f91921e22da7c7c2630282085a7a5c7530a9e175431281410b0521263c38f4b10913e362a0856a9f171d9c2ed8f898f523e1247ac8f50e4d202e40588979202225a7c3c0fb08411fee3e187fa914f246c4534f858e9e1dea44ec91b11393e0e3c283eb07da0e3c1864f81920221227bfc02700521a7a7bec29306be0c327bdc26901260862796c7390e5a3cb22a6c35d061110a63c3890b12221f143df88a7119623142fd86a70d521c7c214803f0d9a09e42a64f7986b60c327bbc6230df61194279454d8a861534434c449002e21a448387ac9eeb1e7c3888919123623927b9c6651ee323fc48088b89edf1d4435a87990b013db61f583ef050a3dae1ae830c9ecf1e4c30e8f669ed31e4c30f8f6784ea08e420d45b1886e16c27b2c515086e133a7b1c755074d3d860d1810d02a1301e6038f5f8dce1bb46064c0798121bac60347818f4e1e027aec81f120e20f21f7c78507dd3d6e28d82450b4e194242ec90710b93d6606280cf04e93d5e43a8f5591c61fd27a9c383074d3d46065802c9e9f1d243568f4d8f0e23147a5c90112210a1e14382890e893d2628b84ce9e8f147c0694e658c3e13e2724ce6b1c9216447324f45847619427a1c62d0cd13d060798237035209d2458c90711613cfe0d18f3d821a054a79dc61f09f93ce62f687808cf711cc296886f120e222a2d8c515098d16ae2d887350b5519de33d86770f353cde64b85f919393cd63aa82b70d793cbe11d82750f5619b43cd465388623cba327c653019e193a799c23b0ce63cc628886549e5f138c28684c69e5b189c3cd4f2b896617ec794c787114e3c9e48d890a9e4b0a2c1844f2389661bda790c8fd1187243c46148398f0e20e447689129e3f1bfc30f879a9e3b18dc3cf4f1b8966180229dc5330a76034a78cc8fb1e2f246c48c4f15823a079a789c5530aaa00b2788c62b0a9217ea3bcc7470ef1) (ReplayFast.packedGroup 6 0x3fc618a8f5d86da3d741614fe9920e207a7f3c24b1eb6002419b8fcd8f1210827dcc9090ffd3d6e00483751e931e2c3c2834106860d743d942a180121e2c3c280c306ee0a841a0888186861ece1428312854300241bb80398f1203b421040099fa235bc01c8f49082235f418d8cc701da3f446b78f49082235f401c831b198e0c5c6a5804b013e083c67482091a460a840f78008854335f40cb81931b6a328424f8880801300e47e88d6f1e9210446be831b198e0c5c6a5804b013e083c67480a3068e08e40418783020a3ee40048d0500b208a40b087f10fe61ecc3db87ff0fc6073405e867b1f7636946dd8501054100267dc80391fa235bc7a484111afa0c6c66383171a96012c04f80a3068e08e40418783001219ec6d285f91b763ccc440cdad0e1e36f233dc4d10f063d9427484e71b36364c6d6805d0a0610940e88dbb0a2e195432c865b0b1619ea3dcc90710dd0746281805d045a02f43ef87e30f5e1edc44588730a5a18ac23940099afa0c6c663820f19d204141a380830f0600246d28f6509d2139c6cd8dad00ba140c0e88dbb045a073425dc0bd0ffe099e48487e083a31e0c7b285170caa19c425040099afa0c6c663820f19d20414268834701061e0c7f38dad0a0200247e68dbb04ce22043dc880303a20bcc1328a7684cf020c3c28783097612e4179842b147e366c1338f5a801307343ff88030f661ee43f08881017a002425c4fe789a21e0c79984ef1b76364c7dd822d1fcd3ee67a4841100720dac6be4f4980723f446b780831a723f2c7a480c1048e090c11f8dbb1a0a348c7dd81851f7e041c7dc80d901be039c6638ca11b5a010405184d109ce13bc6d28d930bf23f9e21381cd0972200c47188809f73041c02c80830f0a1e0c7dc80bd05de0bc40e58bd90ffa18b43d7881304a93ee608380591f713d2669c87891e923fc47f384209e933f446b78fe9076a35741a6827d00b634e47e58fd3010605ec0c8819d033233a46da8ca1021a05e42cf8dbb1f763ed47a48fe3817a3f8c3f34fb58f123ed27f8cfd11ade3fa41da8d5d069a09f402d8d391f963fd406a8ff09feb3f446b78fe9076a35741a6827d1a723f2c7a48ff380b63fc61618253103e241c4094fef81a613fc7f6c253017a3fae7e288129e9334e47e980d901be039c0728cc7194236b46be804106ae3d227f4cd391f961e2439e87311a0a01640c283c3084212c40b087ef0f5e204c7f3825301be0b746504fe783de3f7c6918fbf03e603bc6634fdf8f0a1e0c0f44fd38e7a1cc47e0c06100c60f0a7dcc7df0fc21f8c3d787b30f6e204c3ff87f304aa07343158162961b08fc3df496f8f6e1f2c038496b82c20b0c4b4c7f511c620923e2c16100d21dfe3f782f9920e1f1a12bc9090fd900e612b82f90f0625a401c8fd11ade1cec39880c1048e090c11f82391b76341469181071f8236947b287c485f3102c3c182570efe3f5c6918fd11ade1e145868b4705ee0be44b589690072020c7e983b51b7635747dd82c31042208c3d987b70ffe21f43f180bd01aa3ee406984111a72036406f80e71f7e331c6508dad039a010428680130146369426884b88eff095c4b7877f0f061cf439883c305aa2d143738dbc8f8b366c2d98597166d095e7e882571add0a6e48d88f284af0a6c7ef80390f06020c3e28dbb1fa6030c068834506c20d5c6ae8d7d00b6095a7e9c08300c200e41da8d5d00b609f41a682c3103e208c3d787b7107a1f8c7e98d7d1f720db27e9c03906f2104469c80d309fe144405e80e71b591f16041829b00c23f7c01c8fbb0f8a0ed46ae805b04fa0d3416188230f6e1f8c05e80d51f72104469c80e71b5a3f5c0698d230a1a3f0e2fc8da49f7303540308d7d1f86036c0708dad198e32840208f4981a614bc05147c59f761e0c068834506c20d5c7eb8d5d1afa348c02d8fc70bf23f0c06d87c51b49206e27384ca8f8b132c6d684e7198d12c608081071f710a6e3e28dbb1a0a01647ef80390f060a6c06180d1068a0d5c1ae8d7d1ade020c12bc2571f860c2e69c82a19e6636b214dc7c51b7634147ef803912de1dfc3c287830e7a1cc41fe83c300c60b54166830b1ade206c691810705420a6c21184b11e92369214dc7f10f661ec43f787af0fa6041c0418059053600bc00b827b1a96013c02582db19d2331c65080d703ee022a150c0590f0605a40b0858b030a06343278fd31a710a6e02c87ef0fe21ebc3d9884b0f623fa415f8fe70542352c14d80169fd31cf41c98f6307960b6c0c48ca085430afc7f382a11a9512c66918785096e10ac2588b151b362c940e1851b15423dec0694fe787960f34580818d0dd23eca40dc0590f0a1e0c39e872b03da006c080810f19d20ea40c082bf02c2352c3f7839f0f5e212c1e547c59a0a01647ef803912de1e143c1873d0e5618d43e285f91a4607b47e8801b004e04040878d6f19d205a41d487ef057e1ebc6a5881b04f60e7c01d82a29fcb1fdc13e8fe385863f863dd88268f8b18b431a86291fbe25bc3bf8c850f1a1e243c287830e761cc46d28f651fa216cc6b78b3916162cf434686f311ae1f144858fe11a4607a40f68029099e143413586829fc30f543c34fdf8f1a1e243c1873b0e6203040678247048608fc11c8dbb1a4634e431a862d0bf23efc6d28f65099616cc54b8b390432139c3414fdd86c2)) (q (ReplayFast.packedGroup 6 0xc543c4841d073e401c665481b877e0b6420d47ed87fa0dfe7eb873d0e620f0201dc3f307be0f841bf837d05de00ea3f5d007084100ee18a87ed0076409c646881b0fd632b418f831b1a120b7c687481b9f6a0c5485884111a1e0c6c656888f103542c67da878d0e561cf485882170752206c0fc8ab4a1631cac39e87310f12108416e82df07860e9c0d28a36911f1cac39e90070752099451b47eb808203ac05184d11036017c85780830e561e0c39e87eb19d6090c06983b509fe14bc6858d1b00b63f5441388b30fce223c8588d07200e09ac00483a91752147c5d0862d1a3d42c607380bd049a14b23f5c1811996401c0c28d0680770c546898c951fae33dc8588cb901d6206c859820919ae34b40be8fd719ee03ac40d82091a5a088c8598cd700b205843f787f5120e238c3f58825216e3f5401d8d5105b63502858c31f0636350416f8d708fdb1e0c3c290b11a263f5c67b90b91a5a08d40f68fff021e32e466b80d702fe1fb285ccfd719ee037c0c187ec9faf08f47eb47eda16a015c18a80690f8e1f244838909103e1fb47ea8d51216e32e418f831b1a820b646b850b78f061e148598cd7025e07bc0f481eb0182006c04f50b38f061e1485950b58f061e1401880331972335c859c10f041607aa858d02700ae42c42088d0701be06641e5885310a222cc47187cf104a01a47ea80351a160b6468450b1862a343c18d8317195a3424025872b0e7a1e242108039200e027c66583a904ca064c51b50af86ca0022856c3c305aa42ae3828008a04f08fc7eb873d0e6200241b290270785401e0769006a153060c0bf8ccd1ffe329a48cc91b12323e727dac0f31f693cde79b8c8ca14f147c384509d820e41da84ad09500120d9484e851d0e11429639c873121471b8438650a18a26034a84fc3470692353284ec7390e621b84382509b86ce0ba284cc00500d9425e28f8654a12b00241b2902785aa1c1241ec0591ada359481382311079424e2158016a0f3142c2849078a12303ac40d4b0d821e2c327dec0c11f7907e684881f9194e07c465641f983f207cc6655091999a341c0fb8caea0e341c4675822119d9423e33785aea11b1e0c6b38f651ac9422e1ae8785061e0c544b550898f06132c27384d100620232843c0bd2027404c7ea508591f2208a841ccf319a6324c840c17f02c141fe40b907d91f21f2a837c05b20dd41ee0c18252a0f335547b28d52a0ef016405e901502d141d63c1858b0b2e19646ad507392362152273c7831eca132c65e84e71b2d41c611182291a0d41be0198068a0db1cf439883c29e4f1c9c3c38f2711e541ae83387a2a0d31d1c7ce90678f0e3c9c48c50659e2e2302831cd97207636a214dc72705362302830c04b013d417e121903b1ada08b4042805b20be02f407480e11ad21254649505f80b61ede3f187b710460b2282ec2a705c50bf6041805b04fa410c17e8821121220b2809d0131045416e1358420a0b3016c821503b8a3640ea82bcf330841415611081f3017a0234829c7df120e1f4a805c04d0145206e020809e8f7b143440d47bb90f202f43de87e88f5f207c41387af0f761f1c43b900aa0a31edc827c7e30179413605e87df0fc61ebc3db87c710e6402e805806ca09723e44394335866a0c3a824c827116621da823c2c5208b09dc189504384fa0b12820c42b08e9206e3c1881aa07f06240b0503d8856165c23d503b8f0640c281cc027062540de02d878505863f5413b8d5f206b0d7418950339ffe34aa818c5a70cb140be6ba8f651ae540b602c803101ae06247f3502b9eca3662814c7f302c1409e0808107161a3432812cd171eca3462811c05901c20624810c0bd0fbe1f8c3d787b70f8e1fcc80fc0690006058280ec08b06da1f5441fc909107d406e28680d2a033405405e5011a02202f280bc8f90fe540563f9901391f21f8a808c7e51eaa0582422c7bb1089403e8068d1f046233aa806c229045a3402805c00708e9402604080831a19401e1078fbca00b241c3f7500383de07c404f8049199d400602c803501be3ff60c18fe780d23f2e05e8fc59f8a1f1a41ec59702d1200e471880280131e2c3c28009107a0a841b08fcb067e0a2c1894fcb86ea00227adc27b010613bc2738d931b4a00fc2138016854320f46a58d5d04f2016c0048315054202ac05b8fcb1a7210447ae8d7c89631edc4118fd48543002415083751af90a8641e8d4b1aba09e41508009062a1e2c3c287830e7a1cec398836706920cfc1ae83130046009c5868d2301023d6c4b580e501d2038469c8dad194208e4799849f01a60f0c28784b10b5205e27adc78506ba0c4c01182a109fe3eec06982471b7525ae1a4805b1f8d20f67f3821f1eb6002419a8d6f01060cdc6be8347048e36ec7dd82431a0a016411c8d3901ca02f43ef87af107a0c541b642f985f2207a258c05b02f606a468284b1045225aa7fac22902c13f9e7ad8fe71a723ffc6918009066e35f47fa8ca101c2015c19a8d6f068e020c150831508163f4c7fe80d30f5e13fc40f8fc71faa08a46ae83b51a093ffe1048fde9ffb038441e836c9ff71ebc40f82c29ff300cc0c980689feb3d6c00483371afa0cd46b78347062a0b6c6ae827d00b636f47fb881f104e1ebc3dd883d10ee0db405780e91b5a126c24a8d931b3610947fa4ff780b60b0a7fac6c508e9) (q (ReplayFast.packedGroup 6 0x34948018cb0a1d3015c8a344efa21a452c8779115219640248a1821f00ae453405e87e311f221cc11b823b09de43a46dd515580ae00bc03650e980ae364c6d28d05084e43a2277c237221a452c8a890ef222a432c8049143043e015c8a680bd0fc224243d884ef005e014c6d28d051a9610ac083827b002d13be11d910d229645448779115219640248a1821f00ae453405e87e112121ffc6dd83d908de1e0c39887850e7618a427782370b6634146d285970bf22f228a9c59719f545468778d2289df087c8a881ef09de331c0f98d3889df0304277515187b23f0c0e7514fa22a432c8868d6ea29b0d3c6b7514ba21a445486580cf0f06132c271914b1add451e8a380bca297450c88690ef222a432c804821f00ae0d3c8a4c0bd1b26451e3ef89070f8e015c7da51459f6a36428a1d10d08de445486590ef043e015c28585032266348c6b780091b7636b43de8d890476091466383d91a7234140f991038306440a8a0c4cf1acd3f367e680cf019a1c246be513f87f63c9a89ec34f07b2004c00a81d3096e0c027e6c0cf019a1c247e6504d80ae413289dc5970a161eec23c4fcd8012362488a90cb001244ac7e690ef222a432c804821f00ae34e4872823b1b763eec430c0bd0fca238c4308402a2733d946d051378b2e41da814c183020e23e481450c98306432289ac18321a544ce6cd85071b4944c63ef80bca25f1ef46c0512d80ae01c2895d0f306963582894c27d1fb140963c185090a164092892c3d917a5446e3c185090a1636047b28d7ea22b033c0668709222a090c88d911d9aba0d446c4511ba23a445411b8243223643bc10f80cd00ae1e146ae8d231a7236246dd8fbb010202f43ef89070f8e44946b78313050a352c893c19921f944968778d230102087c02b8fbb017a1f84484882d0ffe033c060878307b209f417d83151f7e072c0e78013000617e46d28f650996366c2689055198e1ef40e88daca05740ac6d05123817a44863ef89070f8e01b288fc5931e4d447688a823701be34e27eccfd90589446e1229115a22a033c06687091a0944660c487c4a22f43bc06780cd0e12348a88ac15d20d9444e06780cd0e123622888c2850685443e18a82faa21b033c06687089f9b092c7e6510b862a3ef287ec05721f944261a887c4a20f0f642015105a0fa2102881c107010220540e551019f9601c2277c4ef014120563c188010ffe23e448487f3102a058c12a90ff8b16196c32750fd806a01a287dc18301be0d243e250f98d7e1c3287bcd6f21ba352a87ac05700d543ce1a783471ae143c63308597179543be11a823f0fd943b606780cd0a0e36646dd90b38db21c32659c031006632cc8598cd0a1d7015c01b806aa0f31e0c83c50e98b2e11ca3e2c057203e22cc41382c3002200143e2501f80ae1f3c3fb901e9fd7238c4304d3f817a3fac12c4267802e02f413387b0906722cc41947b38f0a34fc3d98d5ea1cb439469150dd850a4372873c061048a167c0bc50e587b235ba436c8f910d921e64328878a1c71e14199830ea1c322cc4025053a0a602f286fcd5f07b235c286ec78506620c4286dd07f04a534d66458d34a1b30f640e550d780ae035c86b4ccf806200cc6678ca720c2335286bc08b00d6435683e87d6a1a7041c0b050d187b20bea867c5490c5617f2866c08305f506560ca818b1991432e3c290be90af243c42b50c980ae037c111825302c2431e80b8816831f1e0c3c281e90f1a1efc087821d010e3f5c8548cc9031e33b2862c87308e9430e2c5864f1a3d1f7644888650fb91f6e41988b30fb54186077833720c143062088d0ea17f0a2c1ad831295a72b4c51b8b8b024e2ad2569d0bf024a04ac56950bf94c204b450650bd849610727e2c78711fa243c4864c8f9f8a01aa645cc8f19da066c6454c8f8316061c6474d3599fe34d40c18c9aa17710ac23947c38f86226a857c91d1153243c45448ff920223fa822c7e70179332e6898fd719ed2f962088f4893530ff420e49a599d62c3466448a3914622f44914895921e22523f6c789083900ee01d909521610bf602d87851faa0b0c8228d0c807700ec39e87310fda42bc665803b0fda42bc39587310f120dd47e88d0d05fa0b543be8d2116b21bac5ae42fd9a160d3417e86bf0e0a0a823f6c3750fd9215616a83be8fdb0dfc395873d0e721cc43c583bf05b20b5469086b716b21b9c5aa403b8e7a1cc43f690af19961fb418a8fd110aa1e1401d89a9134a34345f28d0b069a09f418084b1105d2f96395873d0e721e2c3c282d91a120e9c35b8b6d053e2f9242ac03b10aa42c2856c301105e23e4411904321571afc3814855862a3f448138d0d1a1e0c5c18d8d09195a012c00490af0f0a00e404f89a70f1210841328855148d00ee39e87310fda42bc01d8ccb9fae42b263ed0af21552156051878d0f1608e480380d3199614642898193032e13cc646849d1a3900ee01d88551236242c1f98c7ca1731d8431787a298fb31f43c347ed8fda0dfc689488f8f0a0c441878027019a1efa01dc03b0fdb0ff43f6837f111d42de08781ec911f0c543c28d0d061e0d7c69147ed87fa1fb44474fb5806e01b2447cfb5111d42c63c4841a9f6b1e2420d873d0e620b641df488f8e561cf439c87310f121e2c684831f195a0e9c1df82d50efa348435b888f175e2ecc3748bb6911f) (ReplayFast.packedGroup 6 0x3412667d10d03e2038c06b8cd9199e369266cccc70f7a36b2667c1f7047644342fc8dba977b361c6c18cb90bf244ba19bcd6d196a35a42fc87bd1acd07de0f880df22ad07c688a90ef019e03340fb81f11a2e42cc8a841f183ee43bc88a90cb2012087c06780cd00ae07c419b8237047208ec2578cef017a1f8448487ff199e42cc6b78d05177a3622667ccf91aca35fc5dec10707b2074a19bc337177a091412381f121de44548659009043e015c6678d051b12041c1ec81d3100240a469c4ccf866e44544b7d0cb1add0cde06680cf222a07dc5de8247095e091486590b31aca0cdc6bf83d912dd2ef60fb9115019e03348868bbd001212ba5ded10d222a07dc67781f121de432c804821f00ae02f400487e1121220b43ff9009043e2ef40e78d6f197b0f646c44bbd843e03046b78d391b123efc1ec831503a6004417d47e98fd202f20f8c1f703e208ec66748159a0217e467d41f183ee445410f80cf019a3364123824503e22ef419b90b31b120f646828d3900ae440a19bc245048e07dc87791152196402410f80571a5e33e419b8107030620525ded0cb1aca42cc6b744af895e0d3c6bf90b31b1112be8658d611aca42cc8a6433799f235946bf810721b107c666c8245038607c405d896f1a72445486581f71ade3f3487790090182015c0f980bb0382070c3c28cbb1f7e331c28084b5095e0c5419b8dad177a0bfc6a58f5b105e23e43da496f83ee3f3487791152196402406780cd00ae42cc6978cf91aca060c65e896f105d07c666c8245048e44548658d2503e234f68a68d8883e3336412382451a4a43bc88a90cb2012087c02b80bd0fbe1f843f18907121223e4409882d0fe634e40e081c303de09147e690ef222a432c804821f0f0607c40f98d3d0306457c2c5864f1a87196c12c4d3d999232a48309162997b07bc69781f103e6336c65e90611f7a443c6a14d2583de07dc7e690ef222a432c804821f019e03348598d2f19f235946bf81f3069e32f483090011a8533be06780cd0f061c247dd8d9921da44e266cc1f7199f44346dd85f919771e0c7db44ef8f0635fc6c38f650bf236020fcd08d0bf235b20fbd10d0012444c8a1910d1f9a43bc88a90cb2012087c02b914d017a1f8448487ff105a445c0fc823709de07dc65d81cb1ade0044082810705f6332418a82d9200e33bc18f8ca89977445486590ef21c913be80490e503a6041c68241f783de43bc88a90cb2012450c10f8057221a453405e911709de1f84484882d1f9a070c6b78cbb03ee0b646638ccf062a3362667c0cf01821e343c1878b013e029400f804d099e13ca0fbc1f719d132ee10f911521de432c8048fcd228644348a68057017a445c0fc823b1ade43a427787e1121220b4067878d0f061e2c16c8ccf22b2456c66c83151f7a32ec8a584f899b343bc88a90cb20120bec13d8d4a999f00c48779115219640248a1821f00ae44348a6912283f34454865910d1ade07e48779115219640248a1821f00ae44348a680bd0fc2242441687ff07b234940e5424989a2132a0fcd0ef222a432c8049143043e015c886914d017a1f84484882d0ffe03040f78249199e07e469e83d921d2074c008810505f6336418a804d013d34f669481f119a5333e12490ef222a432c8049143043e015c886914d017a1f84484882d0ffe333c1ec81d31a4b004417d83152005333e0f784ef21de445486590092286087c02b910d229a02f43ef890711161f1c7e680c11ad234a40f98cb520c201240508d3d09a200d4296824f00d509260f790ef222a432c8049143043e015c886914d017a1f84484882d1f9a0d9c0e1914722ba09240028035199e34f4658910b05f5092627790ef222a432c8049143043e015c886914d017a1f7c48387c70f1a1e241248683048a3ff46928ced199a45860bf806a9a4b07c46928cc89ffb13bc3c4878d04921a0c122865b222a432c8779009221a45348a1821f00ae02f43f08909105a070c7e6914722ba07bc3ef8907111603048ac91631a4a34cc65780a109a214b2692d0ef222a432c8049143043e015c886914d1ff9092688a90cb21de4024886914d2286087c02b80bd0fc2242441681c31f9a1f8c47c914722ba07040f787f30f060924122864f0b1634948b08ced199a45960bf8162a2c307c48af8cc89a4b43bc88a90cb2012087c8b1915f195e34a48b08d24a2c733cc6548cef22c33ef4887c27b221d457e02b818302c545760f98d291a4a09ec18f82fa84933f34886914321de44548659009043e015c8a680bd09de070c8a381c103de1f84484882d0f620ff406780c70f1a1cac3c1878b0e7609248ab81f103e633a4086915922ba456c8af858108aa133c01684f904ee3ef400b831508560bec6b3515f821a1cac39e83a702b14576395873d021a069c8ac83a702a1456e06780c10f06132c0508cbf0bf233128acd115219644348a6914321de402410f8051009243a465d5157a21a34e28a5c431099d451e16c911489df4454865910d1ade44348a890ef222a432c8049143043e015c8a680bd0fc2242441683d9228e0bec18a84eea28f44348779115219640248a1821f00ae453405e87df120e1f1c84c44ef89de44348a883d9200743bc88a90cb2012450c10f8057221a453405e87e112121ffc3ef89070f8e3f3406082d900da000c01880350396)))) (q (q (ReplayFast.packedGroup 6 0x20560e48da10856140402b8cbd1b421404071808100ae21cc43a88f911c61f8c3fa80bd068e0d346bd8d5b08220ed469b9135102907163c28da901c6020402b90cb0626356c13b82851a9200d403687c7120e1eb400b81c5210d07460e4851d1b3210ac28080e30102015c11581d11ada0d3c05e87e311f221cc65ec47509df1afc38241d180ae1e1486583131ab60a141a881f71a9107260e4852303a20d7c1b18359068a03442fc822d01021e0c65e8f650f7a133c2118ccf196e015c38186bf1a4a13bc6a94d2580ae142c8288d24996f038406b8cb69a4b015c8624ccf8bf208b40408057066e423406b80310a16448a65ec35f06c60d641a280571ace35d46aa80e104fa368c65e8d95091a363401b806d1ff61f1a65fc3191e4d32f6070850b0d8a4132277c27d0e061afc31b8fd8839307441b2834501a217e43c181c909de36046c184cb099e13442118d24839307441b18359068a03442fc822d01021e0c0e48cbd1eca132c26784d1084642ac1168081197e35dc6cb80e121d932fe116808100ae038c2828d252252354a65ec0571b3a3554071850504fa07e68558fd883a31ed4384803903a232f42fc822d01021e3439887890f0a1cec27f851d0a3236546c081f91b3a16cc40a80e3020e165c316907717960d1c34184111ae932f62fc822d0e1202043c284ff0a3236046ce8d6701c6432c1878d5521163ff20e8c7b503a10bd63c28313004632fa0e8d0ef03920d3c65e85f9045a00e40408057102a367408380e30a0a02f43ef87e1120e24243e3888b0ffe20b40e587091b3a038c06282f503a20bea0e4c5f9045a02043c181c70392146401284ce997b1ed465e4cbf8f161e14187831301a60a148144cbd80c200e40e4834f21de1c2404085f91b3a038c11680570a0a02f43f188f910e61f84484882d0ffe1f7c483888b0f8e01840f880c50a3a365417a82fb03a2072c0808013000611cc0358bbd8b1605ec0bc42f580ae42620e8c1ef0f1a1e2c18a81d1013e029402684f283a336742828cbf011218b429641c98bf208b404081c7200642346678cbc838f367428286788073071c0e181c9007207445de836505ea361a5decd0101020bd46c390c91a6e41b420890cb1af635b41a3902309fe1c220e8c1c3038e020402b8fbf03a2148c885834506b20d941af8bbd1ac2446c6b880d700620c6c829808aa2171ed40e85103804a034a876c50b209907467df80810f1a1e0c3c590ed0a32132c26784d1084610c427e808722060d141b28bbd03a213ba881d0ef21db3efc2fc80390392070c0e38081102a36046ce8505219234c48368411219635d46b390d9868e408a7dfc5f90f061e141ec8fbf0046009406480cb0626450201cc1c9038e00e417a8d8706ca0ed46ad87b521270d9402b8da901c6421c8778da0a10f36a404085012126421c6b650939b5214040408785061e422c1ba8d7a85eb02043c283d91ada432c1af90030626356c6d08277050a0d446a4803505ea1ed46d442f580ae038c2808fd9017a1afc3f0870d121214743d890931b3100e60308fbf05ea13bc1b280390f6b144c384403980c23efc17a84ef06ca17e40e38081007243bc0fccd9d0a0a43b201cc2f500c23efc2fc81c7007207e428290031b390bd60308fbf0bf207240e181c70102015c3c1846f0a16436488185230a26442c5de8d8101ae00c426584cf09a2108c04687d70faa23e448487b50fc2005c17a80bca217144c39c873106ca1c341da86e0a207071c2fc80611f7e11bc28590d901021e343c1878b21da146426584cf09a2108c21884fd010e440c1a283651a4a2ef2881c081038e17e428590ed21df146438450ed80ae36046ce80e3076a3554843c34d210d436601c85131eb6358482ac3650e1100e603081f10f1a1e0c3c5896b0a32132c80184cf1ac210c41b284fd01a603bc01c496b81021e146b38d811b3a0d74865830f01c6355418a896b1ffb0dd46ba4fbf8bf2071c040878507b23efc0fc90cb06be0c4c13b90031b2a3ff42878708a05303c41a150038f0a0d7c189802b0f0614642674ffd80ae36546ce8d550a3a038c28283510e1a3f3635f8fd89f7f0f642fc81c3038e02040f880570f0611bc2858cbd199e148c07d85131eb6359c19b84cb01ae00c406984d1011a0d148294ccf8a1617e404081f10f1a1e0c3c586790a32132c26784d10056108c21884fd199e03b469280d306be35a233cc0570f0a359c6ce90cb06be038c33c4cbd8a1611bc2fc808100ae1e0c65e85230a263d6c6b38d29066e132c06f803109a241547dbc3450e113d6e28987390e62432c1af90a2997b142c2fc808103e21e343c1878b0f0a32f428c84cb099e13440158423086213f40438ccf1a4a0cdc6a2c35f0625349604081d181c60742667c785068a0d2c069831301de357a65ec0570f0a34c46b380df21960d7c33cc3131aaa0a141a88d4503ef02f401a912083e3033406781f10e1245420f8c0cf019a07dc11d87091b76333c3c28783197a033406781f101c61c240fb82371a0a36b46928bc90b1e18bc6da867917a534960fb8237019a033c0f880e31a4a1c246d68d9b04763d6a65ed14f019a033c38481f7047232f27adc7310e76124c2d64d2583ee08ec11c8237222a432c3c187310f0a1cec23785b3221a333c6b78d8907b22f24677cdbb0b2e) (q (ReplayFast.packedGroup 6 0x21cc8268d8b006e1f8448487b10fa6196c13e8017038214b484442ff8f7a08ac01c81f10f060bfc27f86592132269c6ca903b0b3a33ec6cf818b148e369469ac3632165291e67d834f0f8a35524d3c0390f7a0bfc84c878303e213fc32a865b0cb20f6411580670a0212d44d38cc5226636d46d6903b0b3a1fbc79989071a7234d44098258934f1e144d3878303e213fc32a865907fa1cf43988a4721763fea523c3fd0c5207c43c187890f0a43b42ce841f04e23ccc52390630316369a876c3fd0f061e246cb90d59e66107a85dc7390e620d643868d4b0dc142663c181f109fe195432d822b00ae141c2818d9d1e6619bc6988d9f033641fe038907f04b10bfe17f87bd069e02041158057017a1f8c47c87f3007242646da8cc521a936d63c181f1213219642c580571b3642ec2ce810702c6062c6da50e386aa1c2286ac783007207c484c86590b161ef41a780810456015c05e87e311f21fcc820827d213a42ec862cfcd0e05418e8318cfc9f9b015c7e650bb9b3640ec682509d8456020484e50ad8cb614b284cc51b0a3e366a846c00700d93ff602580a685ff00e47fe82ff1b4a414628f8cc49ffb1ef41a780810456015c05e87e311f2208c8288fd51aa90bfe3de834f010208ac02b80bd0fc623e443987e1121220b43ff87df120e222c3e383d9007207c43c1913d1ffa336423984d1096613542c5915505fe196418a80c50a3e028c663508786b2428a828c7bd069e02041158057017a1f8c47c88730fc2242441687ff0fbe241c44583d9007244f47fe81f100ae1e0c66c84730966162c180865904fa147c6ae4ffd83e2015c3c18ffd208f144428f8dac99b3015c3c1847321fe14b23dec22b007202043c187850f7a12b428b84cb099e13440158431208e41448018311062a32ec2818d9319b225bc01b9053a1aa023a828c7830a2e07c432a84cb095a423428185351ad1411e3c18517099e10c41fe8057208e432c801911d2291413602b8472a08f1e0c28b84cf084612b402b908d208e21cc47c87e3017a0d14877914ca08f07c402b87831ff941060f880570f06354c81d851b19e21964083858b0b3a058c0c58d58a053015c6bc8cf50316059a7fec6590b1611ca6a5c78d0f061e2428d86590caa034c2ce80fd01f21a1a3dec0390f7a0ff40f8873d0e6235bc6d290cb1a963fee8998fc3a0760f1a6a5cd6f21960ff488e822b010207c402b8783017a1f7c3f1890711f21f1c43983351b3640ec28d8d050cb2041c2c59076866b10ac0f880570f061e14239806d0b1600c401a8659198e352c06883349f6b1f8c47c88231ade432c6ae83fd223a015c87b827905851ef628f87bd198b0d8c38447bd8f0607c428f865904561ef46d18cc51f6a40ec2ce8d491a9a35ac6798fbf83161f127dacfb51b2a35942808f5b1b2d3ed623785070a06359c7ad8d9c9b470d2c1a88d4e998b07c428f822b0102015c05e87e311f221cc4118cc51b463594692835f21f1368e3c1851f0cb2162c11580812076352484e8cf29a930d7c3844d2580ae1e146a98d6506be411a662c78303e2147c32c858b00ae42ec33cc46f1ace3d6c33c47bd8a3e0cde1ac8708839303e40694039807207246dd424986a6438a0e4c33700720724692867b045a020466283550f7a33141aa8248998b35241a78da3049120be29b80d284933eec1a78057017a1f8c47c88730fbe241c44587d30f063d946cd8d7d198a1e0c66c8dad06361434124882e9b4707c46678fbb00ae02f43f188f910e61f7c483888b0f063d946cd8cc51b59349601c81c91a4a1e0c06884cf08460d147b28fbb045a020402b8da31a9202f26d1c7e311f221cc7dd80571b3618d42394d91999e10446994d258072349433d4d8d83320962667c783199d349601c81c9066e08b404083d91a4a352606b80e319b134966ae827d069e1e0c7dd8057017a1f7c3f087e3120e242447c87c7111620b443982fb1a4a35f44b7831b0862331c27484cc9a4b1e0c7b28d9b1f7607c46628dad199f143407e9103099d331602b87830c6a18b4239852d08461344266433780720cdc33dc0091b110cde0e4833701a20d1433d8353198a1ef607080e3196e1ef46bb4cc580721e0c0e484cf08623eec116808100ae45224b7c0571f6a364a33dc0391add0cde0e48039066e25bc33d433783e21e1406a80e101ae038c19b83130046034c2868d7721c6330233dc03907fa44740e48fbb045a020402b80bd0fbe241c3e9867a905f00c4047467b810207c43c187851ade0c3c189831500560a142668d4b09a219ec01a808f198d072601c8fc2838b015c7ea40398102015c3c18039039207147b285192006133c6cc8d6d0862364401b8ccf1b521ef466280d721de0d141ac83631af6356c18d827d05f601b483e882e999f020402b80e30a061c241a283651b0e08ac89141c5839200e404080571b4207142898ccf068a0d641b1836506be35ec6ad8d871ada038413e822b1a4a36646a484b52159352602b80bd0fbe241c24687c7228934962838fd90d8a36da667c7b5038b07246d0808100ae36a40718501038a03441a2836306ca0d7c6ad8d871ada09f411581f8838b071438448158a02015c82041d180ae11d20e2c1c91b4236a428080e300ae14746cc842b03a2361c0e28d6d102a02dc80683b51ab632f67ea84ef0f5d) (ReplayFast.packedGroup 6 0xff42088d8b00ae1f8c47c87f31ac634c467d8183020e165c0b14d638fc623e443987cb06aa32d6277881498731cec398846f0b66148c3c4878d0d061e0c6948cf30cc2165c61c41c7838e32d46acc22b0cf532d60e3867b0f96432c0e38d3d010236220e3c7cb219600e404080570f061e1428f85190a3a07440e38d7f190235946cc8d95097b0f641a78bd9017a1bc43ce87e112121ffc41681cf03a600440858109227e0bea0e8c22b045a361a0e3c51f0f96432c040805720ae02f40e8808100ae415c05e85190f960d540e3834f1b021c1421580390102015c35f881510de21c448389090f8e1ffc43e806d097a000c17b81d2838f1f2c865808100ae415c05e85190a460d546b081c70e0a432c02b86bf102a21bc48387c700e201b40cc8189033e064c0178031006e35646798d6b19a632d46b1820f0afa3cfa82bc5190f960d546c6c4ef03813566696834f1a5107466c3834f1ad907063f188f910e61f8448487ff102a07440e08d808f970c043e5905700111f2e3e5830106ae349e1fe8cb18e1219ea4b5c057033201a4161c00505851f2e180800906020d5c3c284110102015c28f85130a3a25ac3e58d571b2e3ccc3db834d1ad20dd418747b78f6e02f23e5c3010822147c4b585130f121e34341851d0f0a0d5c01c87830f963664697866117a6316c1ba830f16820bcc6b2496b845a088469b47cb8a260c0420887890f1a147c34187310e7a0f0c01c80570f0625ac6ad8d270cc20664538825902e2205c61c88f90b1a1f2c6ac806b034e00cc668496b8a26147c180896b212532be1a68fd492d7144c180851906ae0ff40409089069a13bc4b5842b102a104401c808110de21c448389090f8e204c43e84b909aa363486e82491962449c6574d8d9a5219846c6508980ae02f43f188f910e6208c84481d1002a0b2a844c35709dd421e3c184ff03e2195489990871b2d415e27f83369b2303f46c8504d9b36143c6d6502b84fa2f640e781d305f61bc43ce810b021244fa799c6c51b5536de438890910f936461a980d29b1f1e0c28285012055362602b80bd0fc224243ff87df120e1f1c11580390102015c7da83d91b0b074c001806c9a07015c05e87df120e1f1c03680051fb1322e07c827490630134050482b8a461e243c6868300721e0c3c28dbb1a723ed433091248cf311cc00981d307b23ed2185c30b0d8a356c2cb8cf0861736dc2cb8d0286031cf439883be838308ac01c8081002610ac0e983d90cf100e60f8803903820c0406a80df01c2038c6cf882b06ae104469985110fad0c0601c830106160d84853800886170c046c7830b038235fc69a8d8886030c2c0e0867b20aa0c0225ac7830f12415a180c03903820c2c3c181f10cb219546c883371b1e196c2c5808100ce35446bf8d831ae241346cf8f6520763524799909f191608846c08cf71ac2361425a810704fa457c3f787f5120e238c409883104aa070c18050638bae16ba6c8c1c11b2219ea7dbc0bd202a058a6c8c30b1f6e07041858d8f0f0641546bf8d851eca14046c04d859b1e00e43c181f1061619640e0808100ae35fc81d859d19ee3614114818b2201363e18581c11b22363a7fdc0bd0fbe1f8c48388f90f8e21cc035800708e5363e0e08d8f0cf5367e3c18d9e9b1f0c2c2378d8f20c63fec28380390f0607c432a81c120e20d946c18d81210f14d4265507188de4292831c7390e620d14851504d9b0619bc6c24ffb9b1e11bc01c878303e20c2c32c858b0102015c7fd9041817a1f7c3f1890711f21f1c439908d08e53fee0e080390f06088485283651b3f360c7998d2c9b1f0c2c0e08d8f1b23331433d4d8f8f0600e40f8830b0cb2162c0e0867b0847140c02b8709068a0d941af8d611aa209f41628473084610ac4468d80858b21dc459882721560b126c5c1bd044241c41da8d2c9a57432c3c186550cb21cc439d8d691ac219bc1da85ae99b30d5c6c84a478f063ccc2088d82911b1e0c26747d79fa6034a185c1c10072147c33d42ff806210ac26a808d0fae1f5447c890910e6223466c41c1807207c43c181c101aa037c07080e310560bfc185888b148e3ccc6978065217634e2523c30b1b2e019485d8dac8617144428d8d9685ff00e40e080df01c6038441580d503e20bfc185888b80c60d54069430b88de1e0c214830a90571e0c6958f331aed1f4e66082491ad11ef66b78249198d10a639c8731210d0bfe0e080e3208e00e20e0c0390f7a0d3c1ec82ff095a145c0e0842909cf331465d44298f0600e428b84cf08623d946c58c8103e2108c01284cb09a212b431480811aa6139c85d8d7304fa00dc02b806d0f8e1f244838909103e20ac43582c506020bec225869306321b9c21444e7895a32ea0e0c1c100720bfc28b87bd0a06139c66287830a2e133c21881f10caa132c29a834f00ae355c6c7803700da1f1c483881f1fa9139e3c180390a2e07c432a84cb0a6a36b20e0c783007207c417f85170caa196c32c858b099e10c421184cb09a23d943de834f0456020402b80bd0fbe1f8c48388f90fa6222c43987f3209a362c01b81c12082269c6b9852d09ce0c6c04749a78f06133c218802509961e2c1aa8ccf01a603bc79d41c185fe1e0c01c8517099e10c47b281f10caa132c26884230cb2162c3de834f010208ac02b80bd0fbe241c44587e311f2))) (q (ReplayFast.packedGroup 6 0x1ffc3ef89070f8e432c17d44af821204146cd851b03a20424161911d0cf603443c284af061e0c54378c0810ca7015c7e344af8102015c05e87e112121ffc3ef89070f8e0bee08484ae8587071c0848d7c821707c43c186590b4e162c2ce9028821304140e38081037a042408582c3219633141da851f0a3a403c67c90d91ac90b0e0e3810b20aa020402b851f0a3a354c6cc8349045a422c05e90131ac9042e6b9851d20a9042608281c70072020402b87830f0a1f2c16190cb198a44ac28f85190a3a07446408d951b3235fc6b280bd07b21f845ec89090de21e743ff882d03a600440858109197e0bea161c10503e21e0c41582c3045608a40e88d7f084740c467b42c3820a1f2c4158081084635446a4834905863582211c1050f96020402b834b017a1f7c3f0890712121f1c3ff8423020a1f2c1a5882b1a92194a415c08100ae034428f851d03a2354c6bf8351017a1f8c47c882309de354c02b90431a491f2e0e380811ae235cc115851d1a9234d46af8d4f1b460b0e13e90c4820b041400481051ab2041433d81050586432c69e808100ae1ece05e87e112121ffc3ef89070f8e12be6b7842387b212ba161c1050102015c88e82c31ab202f2161d11d0fbe1f8c48388f90f8e208c02b8d5d03830b0c0364105820a41540828cc503e21e0c0e0822b03a219642c584228383071c0408057038243cc05e87df0fc21f8c483890911f21f1c3ff8823095e0f647ea8d508543020402b81c721e602f43f188f910e61f8448487ff0fbe241c3e382ed007207c43c1878521be26840e981010026000c083847300d62ef467a41c1838e0a840e08da3069235420e0c1050102015c05e865320060d7c87c81c08ca702046a690ab1a050a860e38d711abe400c1af8a46820b0a846ac810521960a840048d3d0ca512be01c808100ae3612150c1050a3e0a840e883b520190a8628c851f020a432c068846f038e00e402b87830e621e1439d82a1076a16cc19a84af068e1eb461f82f7179112be0e3808100ae02f43f188f910e61fcc69b87ad095e408c68044af895e454a3d6cd7b0b2e33d219ac46f1ada359c679842b107a165c3fc887908e50a8628c80d1038e020402b882b0a32041486580d1038e020402b8d611abe0d2c3e54105820a356408282a1066a0bb4329c08100ae02f43f089090ffe1f7c48387c7007206f403680030cf643940e942a18542447219ac78b038e03443c28523020a35bc1878313050a0d0c015846f0102015c05e87df0fc6241c47c87c710e6194c29083351b49194e3c184cd09d225ba082c0d1038e015c28f8105016e08b46ad8d7b0ca632f46b6465381a21e14189830f03ef09dc7f841058a3e071c040805703ee04146ad8d7b069202f48098652820b071c08282ed0f5a427c1a68d4e8f5b041406885190102015c05e87e311f2208c25781c51aa912be0408057017a1f8c47c8873196904163c280d103ee14640e3808100ae12bc189802704ee0a1432981050692355469d803500da1f1c483886f1969041606880cb038e02040f880571aea1ecc215803500da1f1c483886f0f5a11cc00b858b0b2e16340828cf51af233540d381788ca703443c284af061e0c5402b80bd0fc623e44118fc7206e353a257cd5f1a9a0d2425741f78a3203440e3808100ae1e144d3865306260a145238d511ae235041a481f6948f071c04080571b461f2a4d3c51901a2071c0408057105743cc3e5cd8d0179194e06881c70102357c6b08d4d069612be2778d02838f07c43e5806306aa071c27f81c9095e1c247dd81f11b76352c84344af839213fc1aa846f0a0e142c2578ccf066e44ca257c7831b5236744d38654839313fc3c185030a02363c65d86551a6a269c6ca41c78f96071c0e4822b1b16104452381d0839307240e387cb06aa018c0f886530e1212ba329d04d097b144c28e8d9683931f2c1aa81c91a4e07243e583b50822071c8658039001211bc040878d0f061cc43c4873b0a3e144c0e786830b6635a467e8bd3020e165c61f82f720ed07263e58355038e0724384806303e212be06980fd1b5907260e481c7039e411c6dd41cf8a3e144c6d441c9838e1f2c865803900ae072469e867b0102015c05e87e1121220b43ff81c700721e0c3c28fb507b22f6487481d3039e1e746c98011021604246428dad0ca60bec6d283fb0de23c9a0e4c0810f061e1428c85131b3a360c64184bd1ad1071e3e5835500c607c40e384af045607246c546798cb2418c32a44af895e1f2c1aa83fd038e32c2257c1c70f960d5404080570cf212bc05e87e311f21fcc4158cc51b6a36ea33cc1c70f96432c0408057105630e469e80bd0cf61f8c47c88730fc224243ff8039010207c402b87831b7619642c5867890571f2c865808100ae34bc69e80bd0cf6071c3e5835500c607c40e48629105534be0e38c39a1c61f2a0e3c7cb038e0ff42088d8b076a30e400480570a3e14746cc8cf91a5e062433090d31ad7431c12c4c39838e30e40044d3788e6004c2158d3182d233ea61cc1c70f960ed41fe84111b16015c28f8c391a6e34040c190d30fde241c3e3807098731cec0e387cb076a1cc4237851f0b66148c20887890f1a1a0c1fe8d8b219600e404080570f0630e469880bd17a60bdc6b1cc5b0c5e30fa5e9c7830f0a2f4c3178bc89a6314640e387cb076a) (q (ReplayFast.packedGroup 6 0x33c4668907522c90b163c1878503e207b40878fd719a633cc3dd8d4c83f3042c01c8d19198a10ac283806b0072343c1a58d0b20e20d7c686827d03f21e0c0f886590b16015c162847283f300e4685907106be343413e8507010a0d2c070805703a207e2085c06b06fe042a3e5d0f32256357a3dec3351aae33f466f87bb82fe41ba085c0390a3e074428983350a3a13fc0688d0f1a32346c68b834b0215073e02b8d051ade35741178fe5039d1bc601c81d10f061e140f881ed021e04047eb80571ade36ec0e780831f761fd447187e50de202f2277c78d0f061e14277406b80d60dfc08247b3810641da3ceccf3219234a2378c0df01ae0722150c4ff00ae0a8427f80d100ae019c1618085017a405484144bd99f6337425bc083006605fc7f342f58f0a03443c181f103da009c189810f02023f5c17a830b845e341217ad14d01c613fc02b8d6f0543020c05e87e311f21fcc0e7c0571a0a420467441c99a723ffc66341058072348a035c03903e21e343c1878506b20bec19a81051a263f7c0f68021021e12dc01c8ccb1a261e0c3c281f103da043c66b817f216a015c27f85190a3e14746c08d871afe10ac035410586b21c240e482fb066a00e40f887830e621e1439d84ff0a32147c28e81d10542041468d81cf1b3a3f5c0f6808519fa16cc080859717920ffc83b42a18072147c0e8851d09fe0bec19a835900ae0a84041834f017a1f7c48387c70979041601c851f03a2146427f82fb066a0d640f887830f0a04141618d191b42020c1a782f4820b0dfc08290cb0072147c0e884ff05f60cd41ac8d0d069e042a082c0390a3e074428c84ff05f60cd41ac81f10f061e140828d55058634646d0835101060bd2082c0390a3e074427f835903e21e0c3c286f11fae07b40138313020a0d3c1a88d4c820b10ac04282fb066a015c08280bd0fc623e4439830b08e51bc601c851f03a213fc17d83351a160d4408284238d8a34820e4c2fb066a0d6401c81f10f1a1e0c3c281c91a263f7c0f68021021e12dc01c8ccb1a261e0c3c281f103da043c66b817f216a00ec02b84ff0a32147c28e8d811b0e108c6bf44ef9fbe07b4010810f096f12dc06941c986b20bec19a81c90e110cd601c81f101be035c0718d3319823ffc68d41c98072147c0e8851d0a3213fc0e4834f01060bec1ac81f100ae1e0c3c280bd0fbe1f8c48388f90f8e1fcc25e83351a36073c7eb81ed19fa0404087859722ca337a25ec03903e2015c3c187851a2e3f5c0f68cf9021e336c257c03322c10cd601c81f100ae1e0c3c2810b1a3236847eb81ed19f60404087859722ca337217acfd703da33ec080913683930bec1ac803903e21e343c18785066a0bd48658d691a1a07247ef81ed021e12bc44584b781de03e410e44af807234347eb8cf30f061e140f881ed021e334c0bf80330076015c28c851f0a3a0b0c6b682a1084712dc035c59700d611cc19bc7b90f8d0bee289833685eb0d64384833506b200e428c851f0a3a0bd415082c303a20d4417d433581ae038c3e942fb810a13fc1ac803900ae02f43f188f910e6042c68d81cf1e663f5c81e8cfc854300e40f887830f0a345c1508d6485eb00e40f887830f0a342c1508d4c858700e40f887830f0a34646b382a1a07207b20e8c22f046634047eb8d1e821713bc082c057010a1eec40a403983e2041406a80e101c600e40858d7700120d9428987d6821700e408280e301be03540f88357082234cc7e980d30a26002201cc10501c2042c6be810b0cf607441ec81f100720414071810b1b5a035418087850f06222c287872b0e721cc43c4878b05b21adc6de86db0efa2f545eb86e917b5074608280e1021635f408280d702161ef20e6c37301a5042e0858513066e42c20e3cfb910e1042e08280e301ae038406f80390e561e0c39e87310f121e146bb8d831a661f4c1ec830105b2351c1d3877d1b562d945ed839f07921ddc66f8a3f035e369a082c10b0012042c08284ff20a904263c1878921aa36ea082c10b0012042c1b281050212071c1a381cd0f6a02046ab83b5198a33f425e81cf020e08a489b41cd8212071c1a3810b06ca041404080571faa209c45987e7017a08b40e78708838f07c4085836507fa042408281c700ae074428990ef039a0a8485983b51a560cd46b242a1821207c40e3810502160d940e88513039a1c3435f90ef1ace02040de80570e721cc46a684b50dc2427c3db905f201d07463c280571ad2432c7e883131aae0c5413b83491eb9042e0e390b0821304240858008839b0d7417a410b821204140e38d770a264152084c1c71afa071c0828d770a26331408281c71aee144c6b8822b18fe00e404080570f061e146d18d4f017a1f843f1890911f21ffc41687f3039a35cc0848d490216357c86f902b1af507360e38d71045604146bb846f1eb60a846af4105820a13fc28185011976139c82a85031b1e07c439e87311f8614042818cbb09fe1c0c39c87310dc104263c1902e820b04240048109020a432c69e808100ae19ec11587b2820b0bec084810503e21e0c6cd81cd045608a421181d0839b042488e808100ae02f43ef89070f8e04141618cbb00da020402b80bd0fc2242443e87ff007200bc0038003006212e40e686f1198e13440f78315014d0bee08484af219634f433d822b0102015c05e87e11212) (ReplayFast.packedGroup 6 0x241c40f82fd069a34348018d22811b01ac046833502160b1417d8008811b01ac0468361076a432c0c7902700d600e401d81051a1a0d1c17b8d0f08220bec3848d1b1a0e33ac3c687310f121e1439d851f0a3a347c2d9868321e2345a0c7c06b011a07c43c2836100c6015c3c18789039e3f7c0f68101031e108413480d309fe072405e8083010a0b0a0e4c0570fbe1f8c48388f90f8e1fcc81f806b076a00e402b8ff91349063e3c1878503e207b40808fdf03de01ac5868361076a432c0318057082213bc0c7879d018a13fc0418fef017a333401981c8839f01ac04683b5219600e468c8105201233ac0c481cf1a1e408c27f85071a6a345a0e7c06b0072015c3c1841105f6341c68d8501017a1f7c3f1890711f2204c3f9825902ce196c33090c2811b1cf4398808d039e042e07080df00d600e48608d06811b1cf4398808d0216073e7eb83c2821701ac05980391a32342c1a4834d1a1e3434691841121ba09247e882fb1a0e342465683151a36066401a90fd09aa414a046c08d01633f5c836408d811a00e46878d191a1602c428485011a3e12d468d40b180723464042806b00ae02f484587e309623432046c06b0072015c39e873106ae10441e18fd71a32342c6838085011a02f427f8d26811b1f7c3f1890711f21f1c411896a80d700e40f887830f0a02c468981ed005201ac6c084cf0a3219ea035c0390162332c68987830f0a07c40f6810f19ae05fc03582c5216a02140468d5121961f2c33d810b039e08c48288d86839f015c7f3410b89fe141c69a8d7e811b021401c80b11996344c3c1878503e207b40878cd702fe3f7c0f7806b058a42d483787c912121f5408582310446361c6968d9f1ffe32e426a808c821701ac0588d710072332c68987830f0a07c40f6810f19ae05fc162906f0f8e241c3f787df069202140808057017a058c27f85090b1619646c340b180d600e43c180b11eca042c86587cb038a07e40e88517039e1eea0fcc78303e21e140fc810503da0b14014810f099e13fc02b8d6f1a0a12dc67441f98072073e7eb8d22838b1464662410b80d602c46d181090f0607c43c2810b03da00a426782f50a1a36b2085cda3020a04263c18f65007207c402b85192006223401484310f7e34546878d171a16343401b80e100da1f1c483881f0846410a058c0b1020a3f5c18580b10212432c08287830f0a07c40f6810f00d60b147eb914d0216015c0e28cfb19ba359c019817f0106072405e84ff09cd072602b8c8e838b02c408490cb020a1e0c3c281f103da043c03582c51fae453402b8789010a071405e85090a0236ec86a8dac838b34143ef89070f8e015c2578ce8821302c40828fd7061601ac058911d020a1e0c3c281f103da043c1628fd70fc202c488e806b020a07140e485090a0204246d641c9911e02143c1878503e207b40878101058a3f5c02b80bd0fc623e43f981c9010a0a820e4c05719ea420466a41c58f061e140f881ed021e04047eb81ce838303840cac0570381042e058806b0216432c0828fd7058a0c2c08287830f0a07c40f6810f1fae4534237913300ae06540e284bd1acd07163c1878503e207b40808fd7229a11bc02b87310e76021468280bd0fc623e43f981c50cb219542c585af0ce2063c0b141c5a29a015c04280bd0fbe241c4098fd71a0a1e0c3c281f103da043c7ef81ef208e0bfc85482530391065608287830f0a07c40f6810f02023f5c237913300ae065404280bd0fc623e43f98d0519de4594674419580ae359c67d8cdd1b42020c0bf85971f6d042e23780b1007204147eb810b03a21eec17a9046821701ac058911d020a1e0c3c281f103da043c08080270e623f5c162846f0e76042c33c80b100d644740828fd703f21e0c3c281f103da0404162846f226606540e2888f05430c5432941f9810a36920e2cd7519ea1eb40429076832b1bc4082410b8f0a034418982a08163042c66281c5021601ac01c81f10f061e140fc8fd71fbe07b40f7810f0e120d7c3de80b1045e08940e887bb19ea33246798ced0cb216740198fff19fe32a40ca831b21ad1ef6035810b038a07e47eb81f1058a1e0c3c281ed021e1c241af81011b46015c3eb86590b161f4c6a68cf119a23554041817f02c61fbc3fa890711c61f1c3f287bd01791f4e085870302161e0c0f887d70cb2162c03581c503f23f5c162878503da043c384835f0202368c02b86bf0fa6410c041827d104e3f3445987cf0fee34c43dec06b0f061e2428090d50f791f5e035810b038a07e47eb81f1058a1e0c3c281ed021e1c241af8da300ae1f5c6a68cb319e233446ad808302fe41e47f347d780d6042c0e281f91fae07c416287830f0a07b4087870906be368c3e987030fae09f404180570d7e3f348218509104e340467288b302fe407a3e9ccd30fa633ca0fccda3007207c43c18d0f1a32345c68580e103f219642d3859d19d634741178fbe83f300e46a48d0d04fa021468780e103a2347c81290c4838b042c662810b08de07e47eb87bb00d60b143c1878503e207b40878da320e20d7c0e287e19aaa1f5e67d8cdd0fa705fc3e247bb807207c43c187310e7608bc11281d119da196432a86710b5d0b160f880df01c240cc65b41c58a0e02146d187830f0a07c40f6810f02023f5c02b80bd0fbe1f8c48388f90f8e1fcc41182c5038a))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac654c475066f0cdc0364ca1847603ec0844c9f8696100a64ec037193703840364c998696218264bc6210439325601b847519270cdc87a4c9180820282647c3590a261c1a646c64b1913155c3054c87847a04540f24c858dfe13ea641c0c501861c22342c5ef0cff1a143c9867e990308bc0b04c7f8aae1854320860a9873043c11a820703c92f660f281e9023a182a5ebc47517ab21dc7f082c697a7020402d835104563f8a5e4c58f02d11b5636786d50e892ef634f8744887710ec21c8744934b13b44d24bbb90f211ca586c2f9039d0bee17d89691fed244613c8ff6844308844884a4787023d8a51fc51b05ed212642483a2934f018412180d2934b105c3cd41f980c207e2034c0d7006201a24d0c0d7006243d24b7c40901a525ae1ab82470215242e123890a9237104c3cd49178ba2153c1474915884a11ca489c7c7225910a612180610851244601881f30d7523d647a83dc921f147c471490d87720ec43a2490b86ca3d1a484cf891519241e35a89690591240628886569197232c35b48f98f6e209247bc37d07b923d6839877a91e7134422542558cbe163c12a90c702c523b62cb816891c70d9438548dd8f22108246bc137055200b2217c42f05ed235614382be91a73f843e7912c91031b14440905891a31b142128474919f143c17b48cb904a1edc1e548c786ca02c2462c027022e0ea415f48bd88b61bec79686129177401435a48b3902e41f489648af832643d2452c0fb04e91dfe3bf90f4886710d42198744914343d444dc77f0d69224620a879a911f1e04446c7f30cc922260c186b485fb012410782fc910f05e41e2c76f077d0ef61de8737078922161648881a09211d243ec777079d01c602b807090f703947f943a780ae0e9a439c07f203921be02d8fd88f5f01743d7486b84464002433c07f2059219604190d090c70d4484e485b8a1240f2429c6271ed121463128f66909f1e147b6483f8446457a41ec22321f520ee3a78f3880db015c036406f80ae01ba355c7490d55072e04081ca811f01fc04741d38102074a23bc05d08ed11d602e8474811701fc045447380ba11ca23dc05d08f511e602e8478858f016c16342c980b60b220b4c05902d1058e02c816282cb01640b2416780b2059a0b0c05902c112e604284b887471d341d1456d8e9615b22b8c74b0ae115be3a5856e8ad71d2c2b545698e9615a2356c7490d591a9e3a486a68d531d2435443358e9e0cd241bc90111e920b648088ce905724044504827920223123bec90f0ef9208e4878884903f243c41b4809921e202240ec8f911a5206647c884e9023241c898480f920e21ea3ffc86710b51ff6433883a8feb219c40847f3917a22ea3f7c8bd115d1fb645e889a8fcf22f444447e5917a203a3f1c8ed11b91f8647688d08fbf23b444347d791da231a35ec91b0d791f5648d88d68fa7246c46547cb90ca22923dfc86511211ef645988d48f7722cc42947b791c621423d8c8e31031005e48480168f5b2424435479d921220723c3c9170f0d1e0648a87868efb24343c3477b92161e1a395c9130f0d1c9e48887868de323dc39346bd91e61c9a00bc7b1002d1aee06f806980ae01a235cc3d904560d3c20146b780b632ba35ac10700b23fd233dc6251f1d19e63a787808ca71d4435b43ab8eaa0eaa1f5c78507d5160e3a985828c1b1e0c306460f8f06183a308c7830c21182e3c1860a82f301840bc46138ea21ad22c4c7510d79161e3a886b88b0b1d4435d45818ea61622277c7530b09139e3a98580897b1d4c2c343a98eaa0ea21d6c755075912de3a7877c87db1e141f643e98f0a0fa225ac7830c2512c63aa8f52807300e464e44af8072326a245c039193d10a61b290a088471bec3cd4069a1b601a21d3c66320fd0dfe070906e85fb03b4050809f05fa09d219ac5db0ece1dea185c0e506d90c063d5841a85ff20fc41642fd8f563c7a17dc22b00b6434a038c0e100e10bde032848a85eb405c42f42cb9166218a162c0e1223101ae1a8805b045601ac88342c3a1c2209a150c793083509263178b3683ef241c3fe408d86fe02320f8c02908d90236858808d060200e416e8c8c811b023418090b100720b7464a408da1620c040f882dd011907c6180803903e20b7464b41f186021fb40f882dd03ed07e611b80d283ef0f640fb873d0e560b641d38039192203e43c18785221a0dd444590070a3e322479b839f16c907de01c82fb193203e43c687830f161e1464384f909aa2eec79b823b0a3e222a0f8c301219600e416e8c9283a3147469a41cf80b60b2a0e4c78b0f0a220418740bd8fca02f20e2c05b0f6d063e2f78686821703f4084c51101a5041607a80d281631474069408d80723282035c4b110bd00e6035902700d600e41da808d201e41440824039816200e40858108807302c401c40b58a3e415201cc10b011a02ac05b806b0072015c3c28d0b1a1e02d47e8835d03ee0c4a05ac0391a32023403581051a1a0d9405a88270e121c1445985130a3a1afc43b8d1b102a345a085c08d00d600e40f8873d0e6210441e18fd71a0e089c68f903b0012147c214408d80d60234085818f038a0022085c06b03e2037c071810b19b20b120c7c0b1011a063c084c06b0072342c6878349021200220c7c06b0072015c39e873106ae10441e18fd71a16341c0cc80710f8e) (ReplayFast.packedGroup 6 0x1bda693c4430ad2346444948bf9a2222fa68fc45f19bf153c27748bf93ca0aec040807f1a4a337c4a4895f00fa06ec0db824b1a3e263c1fc820102e21fd44e988bf0c5e16f43334cdf9a4a25241328cde9a23349c6884d2988be1602692c2bb1a49349e15d85ef1a4d344615d8d111a4f2524692c3c9131e347e15b83ac9a3b1eac33e4d1184e2337e15d807d037532ae2a785828e5f27cc2c482970c261a24042807f01063cd4159898f12e20fdc19686f90faa20d22d8c5e109cd108e232858487c31dbc0b883c085770f844ec842313ca048465585b119be25c4397895f07f20fd44c789a30eaa1eac3c2879b0c3e187466989b1137e22ac2a188970ade11144f582bb09611cbe2d88cab07c2276421189e50242020404286210e5e263c1f889a30f0a1eac135879b0ea61d444df89eb196e150c68688ab0b6a225c343856f0a6a11144d845b187c2276409087470102021403f85b099570f844ec842313ca04843a38081010a01fc655897119be16c63bd8781114e1f9465b82030b6226fa66fc3fb07ee257c397898e99571e643c887590102021404186fd13e627ac37b86ed11b6237c46c88ff0fde239c2ff86291a3d1cbe1f089d90242053409f89bf1292171c68643e199be347421189e50c2a1e0c09083e1197234944d18615124e020403f8755131e0fe41fb895f12e21cbc0ee8d110c1a32ac20484070c8602440694d258c2a1e0c1f8898f1a471eac3aa879a87c31d1c3c087e50c2a1d1c040807f0ef6080c839895f07c2268c39781dd20d218a43064cdf8e8e02140418cdf0ef634863ea8d0499bf1e4468e842313ca18543ac8085010627cc37b88db0fc6236447f892111ce1e7c314860d1a3e1bb44f586fd19be25c268fc7110ef2148c2da867c9a3b048404280830a7e15442ab89bf13a616e42b588990fc6341637b89f28e5f0ff430a878303ba0fac3978cb887c3020404183e1101b0ff421cc7ab04d61072211c439137e170c09084231a0a22da26dc61b19b5108e21c89bf0b86108c332862f13a618a4335812109b634344ec880d0c02252268bc6970c2534563ea8882901b1e0c493824f0792257c4c7861b0ede0e043aa81491ec6182c3a2843f11ad201e261860a8c031dbc0b885dd0b59136e68689d90a7e155c2b589d3112a18bc26d4439884610e42a8854f0c0227644e988a90c5a16f426dc8b70cc910e621181210102021403f84db1a2e257c1278949028e263c1fc8203101a201c3fa87df114e22fc68a85b50cbe17fc21c4d158cca18a431789d31a0f1dbc0b885d50b59336e0ee860c89b7108c090808100fe336c042807f101a1fd43ef88bf0cd63d0c2da843993b2185c14784e71362110c26d442382421d1c040807f084626fc21c85bd0b92198c4e989491e96051c4af898f03fa0fe467f4cdb83fa16c668b895e8873108c4df8753124e01fc04184391a2a27643c18cdb0c5218bc4e985b10c2e1544306860b00a215f4218810f005a341c71582910526346e3b787449a0f10c4028820b09d2028406284c88b63249c040808500fe020c2d885d11a0d336e21189bf1a2e257c68d8cdb1a3222d268dc8071a333c5c67d4d17829a05044c783c91291336e090808100fe080c7d483f919b5345604080850c5a17fc3f7892319f5341e76a8efb1c623ab42738049021e082c3048f131e2a07ac1828fbc8b63020403f857b0c2e188c3128e311d5a0124050810f0182079a21cc423137e148c042807f0886341c25584a1008610e4273828f0c2e18942d88e3301d6028221cc65b010a154421c854f13b2193c17b862d0a2a3c0a683c423137e17444e9862f0bd2252468383c9131e3ea40a6895e9a0f110c21189bf0102021445b88a91a0e1804273861713b2344e31685fe8c030204042853f0aa21802683c8b51e2e108c4df85d113a633b63178cfa8847048404280830b86108c67688b68847341c2114d0f80fa12aa686c081010a32dc685c5431156342644b856a9a0f048433085c31a0a247467d4d05810a020c676c89511b215ac3908cec99f71d643cf4ced8df227ca211c5c30242020403f80830cce18a4316862f13b2274c2ab8cfb084623f44048857112a080c2b5895f0e4a186c1f18ced0c19108e2e181210eb21d1c040807f0ef233fc101895f0c36183410584231a031bb44f544238846148c3c885291362116c27e4cff8fea1e1a67dccfb12be0fd41fd83f9134625c44c78cfd855e12c267dc62d13b218bc4e985570c52186c30681dd13460fcc1f88971131e33e61578a4688471e0c29486ed136227ac30c8751084533de22186a699eb052c25e4cf38d321a5c0164cf18faa1dea677c5230cc933b60ee89a299d715443054ce9810a020c37b4ce58e521e6a300c60113b1337e1f983fb134607744af4cdd8282160a66dc949028e263a66cc6ed0ef1335e2918cd58bc219f2669c081010a185430e89d9196e26fa668c77b06fa41cc1f14ccf9f8a1de2666c38307d1332e1be83e299931bec4f98cc113d5331e042807f09b933164d184b1131d33060428083197532fe3bc88ff11b532f61ba841a89bb14a426e4cbb8d1a1be265cc7ab0f3532de2a18600996b016c43b904b1fc2413c00681ce996703b40694cb18c321842657ccb1045232ba658ccb11cee08c47554cb1845e08ac1198e78995f08b41158e98995b)) (q (ReplayFast.packedGroup 6 0x3f362a78d1a919f129c46784aa9f87179c1474fbf8d1a1a9a7dec6210d053eee11c8d669f6f18b47db87210e3e1bcc7ed879e9f6f18b46aa8f669f6b1aa4390856a9f2b1d643bc4f8f8e4215943554f858432085c02480a29edb1a5430944e181121cac3ef84e09ed31dbc2d44f678c5a17ea7aec68d11821f543794f5b8d261bca7a9c6ff013a0d027a3c45308c600b20f8c01b03e13cfe02680a69e73106c1b387129e6f209c4744f358eca3c52799c3fb0ef92c36586806c9e5b01f41754e9d913a166273ac2710839388634587491e4d387673a8e2109a6387273ac4d509ae3a726e8ce750332374278fc529111d3c563d484b69a7335a433345d98bb234e2788c27108413c0e29a86869df73c5c3d04ed5888a1a9a756c7ed0ad11bc62b587ed0de13aae31384f89d3317a42c14e7780fa177424384a69c6701f40dc4e318c3a173c6554e2b8f0e1fd41014e258d1a1aa26dec5c51b77150c2b54db58a8216ec2b54dad8e561f0438843e385e60f8c37a88598fc62162475c8eb0e5536ae39587d70d4d36a63f186f4995b141c6564da785e633c667886f49b4b419c3d048f587e623d26d1c62d0bf93686132841c8f871f0c2b54d9f86ea1082684cd090e4d367669d8568999f1d1c66745df8ece177c7c44d9b8efa24746c348f585e623d2148c29105261d126cccf110b7a18ac45488b70ccd365e33886569b2b03f429e4d93820e35826c7c4c9099e18640be4d8d86a208cc827414382860eb26c5c0ef0666028a6c4c23f07ce07926c3c75f0f41361607c8d838476034a6c0c35306620a141844d7f923223ea6bec47f005935c60308d7099b7155c66d4d7b8d1a1aaa6bcc4d509a638326bbc7131aeb1f044814c93992611ca0c5ce15031637f26b9d0af0bf935c603285aa9adf03ec0768e12866f140c19b84788fb70c6c3ed4d6d809e055a3edc08b0fb643326b4c7f30f01359e1ae80d29acb040c0838dfe9ac301647db4d5f80a600b26aec3770dfe02541a042ff868e0db417f90cc9ab7088c80c81669ab30f9c2a64d578dea0ff417683e89aab1fbc49188ad0fc61bcc6a9c71d0f3d0ce619c80ef01453546202838907d1353e313809d043934b62f7868092d725ac2104d0d89a61992682c9b119a718bc4498cc79e2e1e7a4fbc5f31f35276631788e113b20ff485e49e584e218746a7496b92d61a1a4ecc5b71f2926fe34586a8936315042db856a93471b344c7c7d3118123862a088e092e3230c354495f8b6e18bc85c89498cce249e3f9892291c316dc85c856b112e247a46fc5f303691f9e09f83a88be3051c1d442bb8c3a32e2100c61d09cd05f62ab860c82b7043c0f2415582b6006c0aa407f80fe020415d89f702fa257c68288e10fea08041fc83f5131e268c3d48383075204840fe824b0bc7101420e42019a0a237c1008d0511be23843fa808100fe05f44af820302421fbc3f387e30be2279466989b10e561d2c4df42018fca01fc0be895f0102080410182bb13ee178c49389e48be31f94040807f02fa257c10181210fde02144b88d13137e34044ec45e382fa257c15d89f70bc617c44df81271291331622d861292e305f44af808100fe080c090812d1aa6263c39b83a8924f093c4b84329901222da0bec32913ca188415d89f70f4e05f44938d5093d7184c221856886530214040832913b2344c45687e31a09274e39f86129363021403f85810886116426f89b082fb0ca44ec82bb13ee020404285b50f5227ac4f2862d1a261fbc4548923116e199c125817d137e174c4e989a9217105f631685b5010a020468988a9116e199c455882b057627dc2a18d0d02fa176c4e9417d8b6a0aec4fb87610b3205f44b849eb857627dc19489d90f520204042826b0bb2178c4e989bf0ec218d465b87ef124626a43d149718be62522194c2bb13ee1d3c3c1861b06523322441c551051d0cae3f186f6865301fc0418791110627ac37e8d0512e223843f187fd1242331c195832907ee0fcc14b8cc4998f0aec4fb836713e7106c25b83fd0eae1e82441c61b010a020c44186ff13e626c437b88df0fce0aec4fb808500fe331c26f89e5088611144df85ed1a431544273488392e2220c1fb83f3131e268c68ac1dd0706213c25848838e9220e44b887911106020403f8083065a0cac14b829f06ce263c7b18421083612c41c2820f040e153471248838c361e0c15d89f70e9e220c664c7a90f35220e4418d2113ca345466389eb13621d246644d2191060aec4fb808500fe020c4f986f70fc634844df874b19921cac4d88d2d09be25c422286fd13d534862f68d00910702140418d211105354e15d8f8913ed35461358d4f8d0e1a04210896b0839353627387351f09352e3538d47904e236a6a0c0f1014534f639986529a771fb43c04cc98dfe33244b887e31a5a1caa69cc7671f0933663ac8cd89a6f18b43334d018c2e15442c1472f84e21eac34342bb93e61cbc4f58cc111b6209c3ea868d05761d1c68086a9052e1dec1cd83ad131d34063978d009a67188c22c84bc9a63225446186a70e4215a2697c5510979341604280831a0934b61fb83f3131e268c695c3830751349e3bd87d50ded34963b785b29a230e041f048bf8ede0f02397cd1113ca22fc2da8d25129217742f489d3137e18bc2a08d270e5e345604280830df626c44f98cc71a2a) (q (ReplayFast.packedGroup 6 0x209c7df51938e8e1d245d8518f8c4611648c751918e8e1d344cc518f851e12f42f48150a31b009c014831301a2133a8c1c0252305462e2ac802ca31315c42b4839f1f1d461e0b88ffaa30b45a45d5426384c6055a8c1c0cb099d44be2918710a22744bc889518185260a143295159970645645c5516ba2d622aa8bfc6eb1fa145f639f87330b5145ee22d8f6ca2f3110c3095177878245d611e811503cd45ce2218f6ca2e31c942b5516f8dda1c4a8b6c0e906963f1a8b5c897073a15aa8b0d16118d145a67db8ba2a2cf0ff48b2c1bd07d5458e34586e71b55342e6859150a2c33ca48a8515f91b245764738710a2b71d7c3cf51599f6e2e122edc7670bb616a2198c2e906620b9a8abc62f0b3145561a89118a2a718b43178c10a2a3150c7b3514f805a0e448a6c55b0e89452e31a8c44a29304341e14d258ab605d4692514798ea18b46344ccb87e2332a664ccdb17bd1d3e3a78cc8a28b0a142c251438fda24147ca514182ba166289fd0b9172d14de29b80fea27b1d1c3a58b8ca27308d4069513787e20fe455c4d5b80b2356a89ac6c51e31446e2de911aa2671bac78c51318b6a3e2265fc7590dd632fa897c3f107f22afa895c77d11fa3e52894c2b30b11351e6a386a8a24f23f43bc512584961062891c375068529662de8a58a2431f8c7ad4cd187e2334288ec74b07f204b4715511b8c5e3c6288bcb6907ea2ac288ac5c30b6e2e62889cb6d07ea2ad2887c5c30b8a28e27f2c6211fc9022e1a5808a91af0ad446b4255844e09521d3c0e3074d231608688c490e7036c439510b8a32363a4d1c6e7134511263af86ca85fb1e2c17e4427884e1122300c5570c010f8e1f983e29b1b016c6c64d058ec2341219bc0e3066d0bee1a882fa858b0d241624f9f87ea3e7a801c22d20053f363a98fcc979308c45e44d978476365a42dc05d10b5442630e85b0a1ef186c87b50df8c2e437a25cc5010971391e1208e46a0b3090482c50579c62415a81dc6272075068e11b81a299b71b9c4df483b8c36336a3d3c7a7107543be1f890ee8bb31e9c2ec4f2586b63c92876d0ed21fe028a883c04b057d440e134841ea1ff007400f90fb861a034426450f783ba183a879c1dd0c1a43c63a183eea1df02040418ccaa1db030c062830d00561322874c5290cc943963768f18a1c71d341f8872aa1c309ac7de50df83ba4232196c839065943761c483bea1b704ac6da50d98ec21e7a86bc5d109cd435647387129a9b179c6a64ffb8bba16aa649cffb0002003c64950d39022003c2394ca999520b1a868c76d078643363a086e0a197060c88450c781c21eba457c189020600cc4578161016e02ac16482f921e922be01987f71eaa3f843e682c9015a22ba862c7430785430e1c183eaa183109423b50bd81e202923d7cca90f5d42ee28f90b7848e195285ac04f02b12f8e37686eb17c542c62228d7aa15f0fe41fd8b04a15718742c150a9937e1aa43468c0aa14b1db434a86daa1470fbc198884ea13f30d42228c0ca13b3cdc3895099817602e47fb896902cd424e13c83511fed32460758c90a11b1544306508b8482056a844c7450866421e34e802c9e331d6478c879ea107170c66744b9884e134c25c4f7985163de2840c19901be43d2225c03f0d4a112a723c5170c0e1952382c03301c243d2381c70301a21c124d1c68b134626fa6e5cdcb0312391a83fc5bb0b7e17046155079997209d283ad075137216f44db50758b8616e44e450719276170c837c953129541b6313821ca0c7188c25e505f8a8615a26b4cd690cd5416630381e6a0af018403285ab0196031c6808654a0a7165c0b1504d8c26411e39f84bc916335d4388463f916218fa821c06500c21cfc39985b29be309f44374dc5869a4162432c02100321d543a9815689af37c426b8dc485030774432427f850209fc35e503f8d2a194a81ec73f0e6616ba371c68b0d4d1b7e37187330dbd40ee37f809d09f940e621584b89b2708a46c95037853e1ab2654c015000a32a2819c1212063092c0d8502f806e43d422587ad0f914066030805f203140b60a682749bdf0194030805f1bde062474f502b8dfa1e6a814c5410ad132562128c94a03b032c063806500c2195c80e8654a04f0194030854f0b5d4096032806100be37cc6ee85911bdd40762ab85ae9ba706346e950199c8240640c88dc7830a371a80cc0611c82017c6e4cdd303023722720c199032606247205015839e25a40b45013998e22d2446c88d1245254e3b48f149253254c494500f80c601841c083c2a01b019403190098d2a1b825eac27917a9327e1128c9e9fdb0d2443747af8f5e073a43fc73f0e860a52436c31310cb0e241f548338c360872224c50109a612e4224886d10fd1f6e06280c30e191f661128fec81170f6418d808b0396000c00887da8117201440188330fb22194002808aa00717e40e947db868e1f6a800c229020e05a27ffc22f020606040b04ff98ab23fd621f87448347068c0bc4ff3869a073a7f8c22f02d13fbe30c84c1191935c62eb867d1ae214ea7f2c219216e325a7f1c519087e13227efc72b0fc61bca567cfdf1fc628240958ace9fc704940968a5c9fbf28cc5588127170d3f66030805f04e206ca494c929126204b449549539fb2253409589529fb3049c092897a9faf01840694fd58f0a1e6a7e8c75b0ef1) (ReplayFast.packedGroup 6 0x108e31284230aa2437c0ee86110a2e3e0c32b90d708ca3c8e21884c89a33153c31290d6949f12cc7db49098a9e435a211c45f084522c64588f948ba71a4c6ab8d868847293c21185d307ee1da45a445d38846293c791874d1212174c5fac62f164b1d844f9d0670f3d174e312874d164a174c5fa85290e561dec3e08f170e2a0d9c3d489f2964b491c6204909a2f6189437d84fb0132254c4ee92188847293c791917b0c5a24241fb8b2508463edc2598769164d108e37d8423116e22d446c8f170f3e1e9438e83fd0dea184c1769214964b0fdc5ae8b1d8bce3e6a484c62d0e9a1cac3bd87810fc63c5c45387f3084624243cf87a50e3a1c7c1fe86f50bfa0bb48f749098e9a1e043f9877b1e2e18b4312915b163a14a433486650b6a067427385810e6a05044844b1d981e3db460544238c4a1bec7bb84fb0a4619942da84e70b021cfc3a1820b109e108a527cf23249e2c9452783f7163a14a44468b371e960f2450d488d8c5e16f44468cfa949f1d3468c87590e9a18bc1e48a4f0a521cac3bd87c11e2e1c4438a87a10eee0d9c1fe91251ad1293e5fa8f4b149d2c9691183f7164a3edc259910307922852592d22307ee18b4592852924ae49045ac51038c4a05042f4858086731e4402580a30672440a92bc7590dd63dd2928c76d05aa1a5436e524fa2f64942911c62d0e9a346668c877aa43343643094f6d8eca3db43c884b690ab1db442a4f23a4323c8c5a083f70e9a1cac3f18d5105da3de437a91a50d261db462c51a5880a437286cc6250e7e1a6434b91a509793c8e22f9219244645ec31292511e460fdc5a88b1f0ba612cc9274f238e9a1894395877b0fc63c5c45383ed180a174c5fb863521b10fb62598f2324921bcc17683fd0e420fb40de8f1aa4ab419c8ad522388be189492a83f70792488c50e52558eb245ec3a692510e561dec3f18f1719f61e8431a83fd1aa20bb47bc8f2321ba1dbc5fb52538f221072928c6250df613ec7b9d1dd1aa210141048f7306a6106291dc63519f5486690c923a8ba7153c2e984e6a433117c31283c9244629fa8c1c6eb0e2145ee8c185171c8e19547c1c0cd048e3e0a7b3c6fb22f5344e3b790dc8df31dec453872b0fc618b46898f67037a1c8438f86f920d60bb490c5183a1be460a927cb390bf7152431a8d550bf5493616d86dea4570e24915524b8ec21e82924c6f30e3a1e82923c405224335443b79120a1e7092c10b5091a1221292876c61b21e643b437d8262a48b1e14016838f2111490e14f8f4ea4831db48f2523f8c5e3ea2638cb4f18da0a7c37683c914fe10146a88f79077a43740b8876d188e31c491ec68b19b623043eb8f170fa6240c8ad84490b1a45fa69cc24f1a7148ee3b48c74a4731dec3af862f198d48de316915aa46b20ac4555225837a4772911cd51080a05047bc84bd0e6a43728c1d2350df611948c192230c25460e23286fb23061cfc3a185530aaa161442784cf019e14340f3922505563c4a911c62308ca12f437d91830e821a6421f8f6b099e043c067850d2446079a8dec7350e86354420291bca46b132c26680d100560c346a8523387ee2a8290dc785243530ee3168c3a9f8715447e152319f0248be39183a2a45b0fdc551522ba2420fa2914c76d0d3a1d12913c6350c5a31226a5c68d1eb61ba46a552258c46026423384fca447188c8cb802d086213f4910c20b09793dae1f78f6b07d5487e1fc83f7153948767908778a4370e247e6521987fa0fb290bc635188548563a083e8a4271c9c7c088270746483c35552118d320aac329520f8886048425e520d9eb631ca905c76d2111482630b855100a6481e02784bca2cf459c7ce51459eb63f6c6c34f73a28a0c32756cf731f29232675688c8a40b0a7c59351458d324512901c4451b39480609083a2a3ff248c8ad51fd8f023c9c3f683990ad547ee2a18d9ca3f3111469851f7880a476e16a91daa3db0fdc8f651f58e4e209c1cc8f8f1e4d47ce03e84a8a3e3022410251ef837a0fb28f6c29f235147268e488c88ed30e246a884050ed246f67bc83be903b18bc3cf44e99ef235421aec81d209d098e30c91bd09820774879860d0e7e1d0c42783eb0b0a0d742748469061a086413180231f7547ae1c491e98eda0f0a8f3c5571ed1182630487449b3b1d2c6ce50db8e96436c3c051e59aa21014890426381260864131821aa2e345c41d151e38ede05c42d650db8fda436a8f0c769096d477e24385a8a2433de486e50f38c3643ca7fac43d1fe943fe890872aa1f716e42e18c42a1db43ec87f90ed03ba086410d826502ad47761c4840507d5476e3b690dc865b022419650fb804e00a487d51d9809602828e6d1cd0745475e3748fd0a3ab143433e51d385aa1b828e8c50d0d05473e159833ea39b1c942b751cb9e423e528e4c7ed0ae1471e374912aa38b10fc34f51c385d647066488342a37f3d1c30951bd8abe078c30651318ece44c28ddc405083546e61fe841a9a7734ec2b851b7888a40a28dac76b0db546ce3178d38a36310dc28a84c8a35f16e456b51ad8eb21d7c63b51ab8b72311a8d4c68d234f3d343544fdf8d1a3f7a8d2c139005932fe65f8f5aa3471d8431a906aa3430f2453f519f924e3ea28cec4cf0a1a13f28cdc3c915093dc63338f710ef1466601484ce987718bc61d51978c46119c67a519591b6)))) (q (q (ReplayFast.packedGroup 6 0x33be2ac847f088132de3f98cee84c71da413183831f5d30fe28b84ca984335d47ca4b378ab21d12455c62d0a860e0c2e18b371156247c6628f9d037a0ff48614b37912e2cda60fc4ad088613ca59bcb370ad52e3e794916a96eb229c2fe4b3782420ea253bc893198927ae264801f02ae410a40ec7611039277e317915a93b71d5c3cf48ef8fe623ba026d043009a086a449c7ef23fd2236231858688d31bec23445a588b613ca207c3fd1b410fb613183c583ba47721cccf470b0d0d7628b84c88657077430d90ed0c1d098e131842306ba0cac5ba8b8317362e8c2e18529111a2e3c19c8b9f0d2a1dac24384e90dc10ce68c18d7522fd0cae1ae832b04c64612195c26306ba108c19583390732293c2e185430c5a3c6467d86eb123a248c5bd889511521fcc34a856b13d6331433381210f3206f4879439988462dc4259915886732e2c5be91ef0a86170c294866524ae22dc45a8bb3112a22a478b86950ad6417c4f58cc51f3a04842218799037a0ff42c3833904350cae2118b850a862ea45bb84b3175247746a881bd05da0cac92d435d84c60e641e28bff0e9a2d241fb8c5d0846308c1ae85b50b8a16dc53c8c410ef61f54634838902e21dbc6ab8c670d2a121c85286e10b563de485d83e886bb2d241fb8c690e9a1cac3e0877b0faa1e043f989df13b61a841c48d570a5235a433287150e22089c31880e506d20d7437743c5878a0fdc5a88b27149e2d721e2c3c507da224c2da85430e9a2cdc2db87810fde33140de8a7707120fac20783ef1ef2494c3bd87d50ea21e145fe8d570ede30343a285a521e12cde211877b0faa1e043f78c051a2e12cc79581bd241a18a4878922691271d343c087ef18ea17142db8a8d18aa33140de83890ede0fbc7bc8fa087db0f143a687810fda150c2b5812123f6110c3bd87d51e2e1fbc44983ed198a06f41c4925c94ef12cc8a843ed87da3012449d1fb0f021fcc63a8c0f22c218b468643c588461d3492f8c2a87330f1465b839908460fdc59584051aa23de444985411a262cda449c75907ee10142e1839d21ba0ef42b5876f02ba224c59b889d22ad0e6665b8c1f0b861d343bd87d514ee0e6435ec7211aa20bb437a43998b861d343c087ed1b3a15ac221874d0ef61d641cc86bd0d12161c3098791080a354420d82851ed929de3a687810fda0f2453b84051aa209949238f79083a30fc8d287910a821ccc4f54c1f88461d343bd87d518421d341c48d5723ee307a65bc74d16820fdc3bd87d518b60fdc3a683891aae47dc62c43c584c60f1465b922323ba06f46d15223a44632da78dc6950b0d32de9308f1b07ee2c7c2598cb6a1e3494c243876b0dc216a47bc90f0996f47746a881bd05da32dc195c32b11593c6e3a6877b0faa1e043f792610a860e248ee8d51037a3de42fe8f1b1aae18d46018bf70d2a2c663b68b189aaf366c3498d56a4c31d345a783f70f021fbc2a1838923ba10146a881bd1ef217f41df86350ede311a58cc4870dc10f1658c92610846293c1c4874d16660fdc3ac862d0f0241ac3f783fd07d60fa40de8f79219e0f1460c4b19a4c2108c3a68b1907ee1dec78b92638eb218b43cf526188461d345968bef07ee1e043bd87ef1e2e1f5421183ed1851497e61b86f917e54976929884f1ed6161400e8799208545ae2a185fc9a2f301468b8c5d1e3631d2821c217043603b40514da38a86170c8b58cc58a86368a372c2b90b11098e37d826308d3494c66242638df6098c0ee846920863312234c6270df6007c04c84691eed16963b586550b4a147c372512587ee366a821c1d903aa077434c86971ea2410c89252538e821a647b54d1798ba150c61542639a2e077421182631f06189c37d865708b6144487bc4c109e5098e37d826321ed493e28b86569a2f116c68b430780460a5418380d29ee7018402f81b69a2f1bec68b86271ee63dda90cd1dd080a07540bc83bca42b017c03182e88847117c21151ef8c5a2e8233dc625028219ec805821aa27f2e8c2de8b8ea1bf18942da8581028235545d58b990b7e28e286cc6930de9108e31284230aa2437c0ee84e70c223e0c28b85d10cad0b4e37086db05a61c226a6c38313a705341d44423884618942f38d4d09ce1e444e9504d8c5e18b45c744238c4a242421150438caa410a211c389209a108c202814b02720fac10390d9227d17ee5cd8b9116ee2ea425985fa8df312cc37c516980be019405f80cb2431436634c86970d2a43647a882f700be493a6aacd55146217045c8513fa4a6184a6aac5c90b7a28b2211d04d0c4a12f43a18d55037a0ea42114d559ed6085c10d801d04d2028a211c4230c4a160425e873f0a7e16d482686130b0e44fc6aa91690e6a16d48bf9215201a26326aacb9b17222ddc5d4925b096618d46aa513f91fa241445487f324b644fc8f783fd0a520ce4335824b0439496e5cd8b771e362ea292cc24b06ce10628f7cb7d23de2dd2927c0bf243314f4252521585560ae4789513f91f63c5c47e88a9227e47bc85c8b8ea3df433c78d8b72a2d32edc5d18b7f096645a28c2cbb717462dfc2599184a09b189437d904d0c2616243a08697109e082c7bb504d8df61894826519d871e0faa8bdca250b7e2cfa892c38f005a435e0ec8f6a9f6f2d248678b3e871f0e3c1c8802c9eef467427d4f6d86a60c32232c2b90b0d) (q (ReplayFast.packedGroup 6 0x435c8d287350c4a228c90c46f98b7a236a183d247060e077413186f9078a494c6a88f79187647748d2876d037a1d1c5998a7716861df426d88fd22fe312a5a1c3f71b462cba53bcb8714ee2eb2599cb4324aa317a4e9c3f709b5236e2e48a688df343ec1f4c5bd18290c1e1c481dd0ed2098c5ab86f917620fdc3a683070526318c316877d0e561dec48e87e3114e0fa41768d528df30e0c37c41dd87120772451c1411d3117fe8d48f948bf70de406941dd8ed217fc2fd81dd114631d446d8f4b2341236e2fd85ff114607743a48c47169e0fdc1498c5b0c6a136a451d2470d1a17fc0ee82931aa20bb47bc91a50eae228c59c8b410c6a3f6c3cf48a3914617ec6a882ed053e1a3437a88db104e1bb471248a3a48e17fc3b481dd052631742fd8b51053e35447bc91a5244e1db463986e7137e41948ad47e78ed61d14378c69b210d136e2a4878123461fbc1fe91650bf907762fd85ff04c60c1c63883c503ba0c1c2fd85ff248e136c2dc92231671136e376868d165a304c60e829f0c6a1aa48328cfa83bb077418385fb0bfe491c3ac868d0e92136c37887e70a8647f23f3cf2916811bc61c98395073a46142a186f089b7304c26d8c1c83bb0c1c0ee83ef05da0fac1fe861b197519ee34e82cf0dc117ee2ff87e70bf6274c5d445fb8fce18943a988a30bfe435c3b487851666260c1498b9b168e16d42fd854f1956139c0a584430cf62e9c48b8d4b09662dda2fdd0df08b217ea5a3c7e7052617fc59988a321ae2d1c7a59234968f2e6c5c884db8c6a4392149c29309b52cce4e987e78bfe1f9c9298ba88fcf1f9c2ff8afd2446228a3f3c8a30bfe2ccc3f39223165a171c50e4b3391461d647b182971d39299631a8cd8914717fc3b486f91755213e45185988df3274c18345ff909e29946088c650b7a17242e185ff0c5a1be459e8a231e962cca37cc7590e920a7c1fb906b0e4e1e041fe88270fde0fac0de85fd0e421ddc35445ff909e31946088a65168e491c2ff467b8ed642222ffc62d0b9216f42fb87491a26193c50c910302823454221867b08a22c6c26681bd09661be42ff83a11ccd36a639285fc968f1d245a34c11909e494c63285bd0b92170c6088b97146e3d2c5c54c11909e494c63285bd0b92170c9118c1099b323f447d88a91e2e459c2fe4c6594ca213c31690e498232be457b8f4b14212d1e3bb91ec94cb491c42792530ed2304431284db1b522d1c2da8a65028246f42c14b479aa23de48d2876d19b22d1c632829f1e431a2c37491d71e421aa26d4d13f209a4392608c84f24a61d241e28c111b5235447bc91a50eda3dac87891c718c93dae6088cd98eb23ca41248cd916893ca614f8e9d8dda47ea6d4cc11209a35447bc91a50eda2e7c66cc6e91e3132ee66c88fd11f6236478b8cbb1f3a12b4314860e982316f42e18c109a2716f42e18b2891273a7447d484fa48e213c2fb83070c4a1da492987491aa247747bc81bd234a1cd43b6862d1126344c3f78fb70bfa0a7c1fb87210e4a484a689c9230f020fdc8ad8b5a912718b45cc8bb51126433a427d2471a250a4e0ee884f1ed60fbc7bc82929a270c1c3b484db18d23104346862f1aa20bb47bc91a50eda319c7ed915a89b7154426d4a658b7a172453245ff9af612cc46088a70bfd33162e88caa92bf0aa415a802c915b1db416a869b09021b82183c2630ed20c1c618874b16ae31bc1e28c6324a649745d8430787121da41838b5124a62eac1fb8c750e921df43bd891d0faa174c9208c72860f3ca46d483890ed22d741838b4923ba06f466288ad0fde1f8c49185d324822d6a183c76903ba186c1f583ef109e3dac1fe8f7912be0a4e0ee83ef052600ac1f584090c3620ec2ab864b0c220c1c7bd84c892bf344c59f812121e6257a6d4cf2924a61da43a483c51b522edc634925d87ee1dec4539225198936a63b4868d1aa20bb492e91dd037a35441768ba3198a36a4456525d8e920fdc6ba525b8faa3e0a7d0c76f1f4142c622291c921613ca63a4876918562cd49298b8d07ee477479492471835494e1c190d70fce48d66a884051ef248ac3b792189fb73f6c37a52238dda351a906c07d094d46a68fc88fc9a8f1d246a3877d0ef646a447387d50e260c5c7c14d479a8e239c46188d91c4a0c747c15195a32a3e0a8ffc29f167d3ca60de81dd1e52308a8fdc7791e4238928f7c5c70b72299a4f5c54913d617f277dcefb11c946165cd83f7168145ae3b085490c6a35cc3d150d7804e435a8b0c09920d9456648e879ea2af18a48355151837a085a5a1cb9d07ee2d0a4a4c9490f4543c65d083f7168d354e6a986f487d318b41f483ef07fa06f483590ed8e3e17f286ec5291ad142ee0de85fc9a8f1a3438983190642351c7c150a587fa1e92809d0130ccd3ca679490ce849318b4124505f8c5a18bc5324f838d1a1bd226dc61b03ba136c3088f83249d3ec67a68fbe9e570c843894d758e561a346d44d5788ba129268bc47d0881345622c910293d748d42cc482f8a323fd426747678a5e20ba234c0650161108e3a491ec87db10ec17b43918e9246a2195c5ad0b5e146c32a426384c607742348d1504c6108c19583ed03ba494c30d87510f0a345c3b385df0aae192c3a28611072227aa68bc61b0f5207747c186570a2e184439a84b69a2b34541314d1391c22cfa686c4ad1f61) (ReplayFast.packedGroup 6 0x279c02a893b0792260c1c0900f148e3ebc3b6829713c23c844f1405584b6018c030805f0032008c02a81af077a0ff41bf86c505d20b9c4f183750eda403415f437f8fbe16d44a98fb313cd06be3ef837f035e3e421bfc7df0b6a254c4f3875d00c2017c0d88121028e26e42a0856b0fda24144a989e700c6017c3bc86ed05ce0adc4f0405580ca018402f8dd902f6096c2c589250196031c0318055077a204c0d88e450822195c74b8e9f01c20d241bf863b0c7a3f2a409c06300c20ef40bd87df00ca06bc73e806500c2017c6ec80df04b6162c49280cb018e015420286571d3e089c31d8259102e204c83e9085102243f435b83491d0a3a4c6c08e968fbf162c4a989e70196031c05f806300c2017c3ef893b0b82372c6ed8199079239fc4c183bd080a403c13a865718721cd41088ea30c1a18d44eb48f384ca05623efc06100be06e42b6c06300c2017c1de84df88220ba212dc58b0196031c032806300c23a2412d8e8d0b1a195c747425b80c601844798e43205a05ec2f481af137239ec2a0806100be018c6ea80df225a1f443df87cd0f621f1c3dc85b500ca3a244a989e71d220ba41738e87094a3a2c22185030a5a15b437586ed113220544f087df0566137c4b6808904b53a1e030805f00c637540328e8912a6279c06584991d0e10946ca86ed09a240ba479c06300c240b40bd80651d12017c6ea895313ce032c0908033036e16d42f4806f13721f242a087ad1d220ba4173929709323a1c2128d950dda23ca94bc95313ce018c0308e9100be019425284430dda27846ce82b7073a260a816c06100c6254c4f3858b1276170474685f51276018402f80631baa254c4f380c7017e064c0cc83c91c8639ec81689828f871f0c3bc5295918623644df92939f060a5c948c2ed067d4a3e0508342a51b1db4807528b89a62d52944c3670835411e37e90470b094a1e221852309494a162c59075138616dc4f3519386be0a4443649a38ebe268a17ec79505f9321604e8c84a1c31eac87051298dfa44a28bdc61522f50d4e30d8352855b1bf41564d218c2e3482808c74d2325068e08681a29933016480849e58f56279243dc225193113de1a4887a89eb13dc3cc84f49b2702046c95283808a3e5a940c665124e1e8a93fc4870bba12a293ec7490ef949ee1bb837101a549e60938d08a4ef1d742e08778a4eb184c9088f46a4e703ec850527187ea1df2405c543024e15ac4058f9e9b0b0d646c2526f80fa05c42ee81b688cb0e341c5876d201a1a544568f4708ca3eda6bfcd7f1f2949b60ba903ca4d73edc844526982d60f0a933c17123c61d0c45f52658e6a1cdc08f40eb81d6028a22bc69708ae184a045c0db0115323630d8c8ca4c31d0439983c0988f1d6462346d78dae1d1264bc26b192d32366a68611191a0904069525f8eda1b8292ec269084149562a8855503d90ab634c82ad0ca546068c08312a4a708d40f65227843a08640878d6c98bb01440ab4c41a44e310462e524f805a07648ce4b378ede2cda47ac8f518a92fbe2e48beea48f0bcc193517b8c8205f28a2d17b16a138e6259914492df1e0c4b74d1b9dd20c6c71c496f9f6e346a1a9c1db12dd0c3e1a9830e9a37155c68d524386a60c22920c3fd1f6548d611e81789b97372c0c981811bb5486611f81eca42710c401651ed899a1a5c2188584a3af0fdc1f88b0ea38f170c51d48f787e223da8dec743075146a61e183bf2343090c0bc4531818214c289ec74d2279311e3b08c46a337493c30851859b36314a8b3cf990702221a8b2c4c309e5221e44383bca2a7186c2af81db22a645761ae8610a2a7186c6a6860d0992076c7a8514d83ae183289fc76d1f6e1d12879c7d50de943c61e190e582321d1286fcfb7077d435e5b782f3176d42263b7914ca10f04dc016505f870a0e1c0164fb787163eda2d1c5a30b361d127edc5571a993ede1c6802c988318bc6204a71a2a629c27b5c76f0ab60e343a24f298c4a3c4c01681390b053c0e3d28d8718ce18b46394e9d813a3aaa74cc1710779399e3a183be99a31d346684c1d945e18d45164a71982618d460e4a67a0be29c431a8a66992701746494da38c3635de0eb86108223044408987449ae70e341df4c858c4e32126a6c61b0c1525be2af860c880f101c4b74d4b8c4232e265dc09106ee0d02638c019004a017c032846d094d31961fb924294db0ff43d04a6194c216e42e38a6c98c331842dc85c71431318659485c1142d298660c85c114c1316e3b586dc989b2cd459f85bb1449311e3af8c5298232d6c14f8bb496eb0a7c5bf4b558d1a1bca5a3c7ab04d6178a5a1c76d0db92cce4af8f6294ef35dc7ca49d38bae3c0a46dc8c322b922ae5ba877a8ed314d403e85ef095518ae3b0884f0f3d14e63b086350a9235cc3cf4531818a196214dc29b19b5063e29a818e89b71b9c6a343078a7214c40694293879229ea131ca7b0b82310a0eec38903ba098c1498c6d16961da4637874724a62e941fb877d0e5624743f184050ba648ac3b68c6a85270e2413181dd060e236c5d788ab0ed231e41498c4d1e96466a149c26303ba0c1c5aa88db175e0fdc455829318c21da463c87470c56136a46dcd4d11550a4e1c482929157491c131876903ba0c1c63c8c2f0e8e2d54626862f07120f1463088ab13a62eba183c389080a44846a88f79060e))) (q (ReplayFast.packedGroup 6 0x18c03089e28397019403186e11f4e26320d9c05507920484032806300c20ef41bf83fd11c21b842da8fa7128e17a44de4193815a01a42da8b1d07fa3e9c0d789d0815b02b44a989d4815b02b406580c70cae05fc02a806100be254c4c181b30302064c6ee41b39332018c030805f077a0f0c1fe837b071242e44d6891d07e2211c1d180d7852e0b9a056c0690196031c32b817f00aa018c030906f015a04844a98999077a0f0c1fe8743071242e447089ad123a270c0d98857028215ec30689db12c2070c4ee40ada0de01a42da805500c6018402f81b1049602b44c18667116a3c5c4f190b8815b17cc034c0cb018e195c0bf805500c2017c03481b7015a035c83785bf1b95035e7c489d4815b018402f81b7015a24d42e48dca815b018402f81b700ca018c2de8dcb1392409477f8ecb1d46392489a88ae80d3008400c806902ae0564030805f127501a60bf806913ae254c056897d13aa271c090806300c2017c1e48935077a46940a081b907fa267c4aa824b1f3a3e7c404891c815b01a44eb89530196031c32b817f00aa018c0308021204a0ca405689dd01ae252c0a0896103ce25b40e585911d5e070c8d289ac8397018473c81c323ba26b206bc5bf03123a8a056d02500aa031c032806300c2008400c85bd1dfe3b2c751913501ae07bc0a881e702f63abc35a87f71fc2241c16380ad000a228206bc0550b7a018c76580611d46019477f9135065240944a991910192031c01080190046035c0a881e702f63abc11481070d6a1fc43fb8fb91fc2072c6e283d11db60b1418483751dc9035e02a85bd00c23a8c812814101ae060c11190c900061aea06bc0550b7a018c76580611d46019477f8595204a3aec103820f1d5e38d406b827f079224da198c351080509fe2de87611b32199c28388b51e2e09fc5e987a2865340944a9805500c226642de8ea3065225340a089e0865325fc063802103de079c75781c323ba25d2034c0550196031c32b80210032154430b860d0a96254c4bd902500d226642de856900c23a8c4948207065224aa034d02512a6154430b860d00aa0184034892d12c20cc449482071d46252c194c1831d7501a681285510c2e18340de812100c2017c01080190b7a01a40f783f902a206e412581ff0652199a034c0631d96019477f91350aa2185c30680c700c20084034892903ca47ac4ae406980c23a8c010801902a2081c1058ebb1c6a060c111806892f7254c2a8897d13aa26744aa892912f526762a886170c1a24b601080191259152e2a880cb018e195c30b860d00aa05fc01080190c5e25f42a5892d83de15a60d981508a9715443178955125227241e48f8913050cc62da8055250a16fc494894a8207040c2a5859882ff05fc49683310ad226e24bdc3c9126915a61e4806300c21db44a383bd07fa3e9a0bfc92d02fe1dbc4bd89b9133a01543b68b1d07fa37642b48cdd0a86271a6eccfa7137933762a08568933b05ec06580c70cae1cd405f806100be008400c85e9051e3a8c6f989290142079c71a8eaf0062035c450492d92f60cc402a89b90e8e1dbc3ab873500c601842da85bd0b9241d449a892912aa0fe41de83fd20d524a63128cdc82ff01544dc876f125205fc2de85c920ea06cc49a417f82fe24a40de897b066226e43ab806300c206cc1de83fd080a1e8c1e4891d125a215c4ed41b3818e018402f8021163a10140d9417f925206f4065876f018e195c4bd833100aa26e43ab806100be00843b6817f163a0ff420287a303ca247413288570362276c090899f11c226720bfc77100ca018c030805f004200640ab85f51d963a8c6f98eff1cd605fc89a894692531dbc4dc877112f6032c06386570e6a183430b861b20ea24a4010801902b20154030805f163a0ff40d8824b0cce246445a4dd580ca018c36f4b1d80c601841de4929804200640ac89290bea39aa4f3c29f19b506ce0f28265028217a40d948a38c4a228a4edc37d07e20f7a4bdc76f12f618bc02a497b93ae18a419889b90e6a0154031806100be008400c83c9077a2724202897b036e06e41328c3902b2185c306497b80c601841de83fd0ede1db44e889b90b6a3e9a198c0550ede25f406580c70cae18bc4bd83311bde24aa198c17b00c60194764805f00c2008c46583bd1db21014198854c92f701543b7897d0c5e032c0638657137216f4031806100be276c7658de912f63a3a4f1c3fd077925ee4be85950b7a25ec4f0c189125525ee4be862f0bd215a44bd49dba26a1db44c649b99372254c4cc49b980aa26e44a9876f130627544e18541250a15a6032805f13b6247449188950fe615a4943866493af0154317862d138d2726317893493731dbc3a6805500c601844dc8953077a0ff420289ad07e21d5c83549b9963a260e31789d492db18bc6f7862f00ca018c0308e9f1d920ef41e783fd080a212c85c89ad200a3fa448e86b50d6e215c66548f380420064479493b84ca06e202ac05513921dbc49d87431f8123ce0dc88f3036d24ee4a989e7035e278c02a89c900ca01842d785b30b6a18a4899492587f63d32409c76f201d015602a81af13c51f7e15b82e686ff018c030825b8e821ccc1e1405580c601841de83fd00aa162c4a989e70196031c32b86bf019603240328fa70e16163c2c88f00835f0194031806121a101563ef85b512a6) (q (ReplayFast.packedGroup 6 0xd441644e438e6a399a442c6c506a2221271ac76b0cf6267c016471b9c6a1f8c37992490e36419a71ac9210e561c643d04df385aa0b8a453c62d1e2e229c876879e9bdf188c2c04de98cfa03ec3404ddb8e961df2421c7b1108537660c28199033a376a69ec4e31a79372e08881509b8f0a441844d9986360d1c1b64d75a20a0db26b4c5e1215534f62868f2299bb09040f24c898322092c7208dc6989b0ed420c42ff84f60c5c17f4bd5844635ac0b04bd381060d1c18b8fc6964309147984333a0c20ccc14a4b1d822a48d2573c04302ad2b7e6358c2d0b8631da56bc515086e0bda561c381009e0ea255cc6c517aa11d24f1ccb508ea271e007801510dd269e318879e8f53190c8ea860a8ecb05c40dc438792a62c9c3768b210dd62c8c34a838715ea0f2450a807d05aa1db423283bf05d21b841e1840b06f212144d344b780a60afa1c3c387164e1ea41c38b27138e2c8425b87650dce2c8a4e3c2b71ec61cdc3a084b70f22194a1c3c3870dd62c8a1c3c3870dda2c824b1d05f005a04cc1d4438792c60e1a4cfc69b09121b824cec5410b72450c2b5443f8e92333c38e91a68733051c2f484ee870f1a547d782b7070e0e141cc435d8e7e1834308843f06b923e647c8a1d0b86285a4bfcb3516a2171451248f98b92171c59648db98c2313231dc8db1c4915e64df897b11860ff44738f388633424c47c83cc832726744bf8ae30af21e643c8874703261bf437d8a9b15ca2b0c349863b06ce106c1fe8d87123a236437a83191b3518ee34986eb0ebe1c4c53b88e711d2239446c882d1e2e3d6c365915b095a12cc2c6862915be322456b41938af218ec3b8819292ff15e43c8897f103f1a5440f497f8af218ec79a819395ce2b8437687590f222b940c986ff153625fc473891d22de23c43d0497f918623647128f83053e0bcc55784b11571064e5728ae715c21bb43ac879115861c041ba841b07fa1e8448e8921118623643e08192903f0b543b6897e8c771e4431d82d50eda207c57086b112ff497c36e851d0e120d644bec40b0835207e79a8ae7052e25fc79a879108360ff44f1463b95c625f4557874d052e18ec1fe897b15c21bf48928a9a8c7725f4557879108360d9c1ba8a9b12a62b9c31d86eb1572207c1798ae492fb267414b82b715c21e444be83fd083625fe1b3897e92fb0adc57086ed052e271a478c3fd251115e64788579155e0adc57082af052e25f41b3897f133b254c573497fa2de1bb44cf88e692fb25f454d8ae70dda1d244f183fd133a23043eb87d512fe2ae41f9872a93c72b9c37689c78eb21e8448e899f918626767128ae492b30fcc93e474f85aa0ef22bcc8f10af244dc02a895315ce0f24503874f15c20aac15c895907fa267c16082d905aa0a84571899d15ae0f843a0838d24e926763758759133a45fc48187e10d9a1a4c572499f95ce0f245038055077a05ac016869724e925663ac874d1b491d3e3ac82970e9e25641fe87a112421f048b7807d2135256614b874f12b22b8c3b686ed0e9a01546b983bf071622b403e802d05d20ac41b3899e92b325ec4ab83fd1d322b5a3a7c2c105aa268c57145798f0a18ec573874f0af23e2c56b45799e6a2b8c14b857915c225f466d86e706ce42722bcc74d05663c547cd8a9b0e6616d41fb86130e4e110c2bc889720522b3231dc3d1052e0f2450384051aa20e24176828523b62b8c37583e115ae255c570863b103d255e375923c8c770d9c15086eb12b2255c15982b915360da41b5863b230626747d38f1904661414430499d8b6a01542dc8acd08be263678984e68c7725644ab88e911ca23fc78b917f1b0e456c2da86290466499c2018ad71fd618ec05e481f852e1c4c47388c3103e336c57082b315360fdc19348f1931a2b9c3a389c715c21bb44ce836706ea2a6c5238aaf053e267c1fb8d5105da0c9c3fe88f10e25267e54d8ab921aa0fcc3be499d938e2b844c6899f05c226344ce8ae70792278a4cfcae70dda1d644ac895705820b54571868b13461b343f0882d124223a48ad8d8723061c4c119834b133e25b24f1c07d140d2786282823322d9277612f89d7881a10624e4c3fd05820efa4e3c98d15ce1d6402a8d3d2422194c2c486890e821a5434b8faf15c61c0c55786eb1d8e0e7c7398051005a04341e183c105820ff43668d8713731f84490498d931a2b8469e8f14931b3cd457186e7131a0d9c1ba87131536239c4618cdb133f0a7c4ceca47155d263679a8ae30f52263449091b91b0d2636373868b0ebe1f8436682c105c5260e15b8a4692ff33341768f8315c925f679a87a915c6106c1fe897b9b0e419466d497584ca10624b6c0e90a0a3f1a4aac68d0fae1f8c94986a8929b457c379493b80a6484a49bc7491ae924b612783f51ad124ae1a490c68743230c44a877d0d5a0e842b749079942143c2d448ed86060772457c23501f6406a3f8c23503c9112e269844a8b2b142c48a410981ee017c12381088ad30d6c069454b8a0e10ac23944df8452058a1bdc23111d90ca620881b08397185c84641b3917a45a20c9c71125163efa056c7cd21e901a605680690b6a05fc0c981cb0792018c03083bd06fe0ff42da806500c61b840d9827f9f4e251a0d9c06300c2017c0d941cb84fe072a0d9c4df0361064e0c980ad00d205fc0d9827f0b6a072e1bf81ca84ff) (ReplayFast.packedGroup 6 0xeec03a816b02de01840bd8ca7194a146406980d500f238540d58e010fb2381c14587db105e21b436886088fb30894041834f017a1f647f581ef0d72100c6ff83d103c906b6041834f209d01e606a817b005e1f343db887d1c3101d60b7806102f613fc03a8dbf035a01e44698e1b1c0a0d8c06946738d6e381a27bc5030a0214147078e111c2e386c56b8d850ce638220d6c0751b7e02bc05d817102f606b470985030a02383c7088e1b091e2b5c70686bf0db243ac84c8e04835b13fc0b8816f0926383c28584f71c2d01d60d68074a1330be41644d9186920d347048d911c0d13de337865680eb06a403a8e1309ee382c24a8e0f20b3003c1b28e1a80eb05c403085030a02383c7088e1b086e2b5c84c876d0db201d486f407982e2416403c81baa0b335bc07c85030a0214147048e0f1c22385c3398ad689ef13dc07b81ba89ef13dc0dd48d3815e02ec27f8e1b01a60d7c703827d11a63fda27bce0102d605bc030817b017213fc24a8e0f0a0e142c7088e171c36034c1b1835f06b238147038e0904fa13dc03581ef20b237fa84cc5051c2e386c03c890a9abf10cc6af402f80c6329c65290fd21ea380c0178283006e00b42198e0c9fdb05ec0cf90e71c29220602f80f3093a08ec7068497093e383c70984250a06386470d851f01a60d141af83631c0e22047024fd7848a05e2488c47501571b1470c400f8a164a2470b4003922238140c68003001e02ec1a58e0b1c36152c23c8e110d7e1464471400380c621d443c8f550fa247540b281671c02000c055822f046243d47058e171b7e03cc6adc90b1c35003e0c6800f1b7e038487e87c7200a05940b38013017211ca007c18d1fae140c0748473001e356c70084711c313f5e0c68e131fae02e428581670fee1eec1e7887d0eb23dd27ebc91509363832488c18d069209e44889099104a20a47aa887922da059255ccab9253137c6071806c957311c470a849d1c1a109428182df1c062ae416e8e0488e303cc02f929b001e00542158e111c3637c428c8fd70d8a11c4702836303f2034c6fe823b1c2e19743878e09252e1fe43bb818d0f9617327ebc0f300be140c23c858b0b2216346fe8e17046e06a458e8fd71b0a242c6ff83631c12382c1158e0501d23fb294dce1b01e6140c6f8847508e61b142c8858d1c0a37f470b8363046e147c7eb52998e1e382294bc0f300be0d646c280d303f2385c11a8dfd1aca0dea6f8c8771fc21c3c70482df1c060b7470290930822382a302c5170c09359e0418df08a1b020c0428e071c2214346b352898a0604247094b0d892a383a240ce130d7e0d24367806706ce329c6528d030a0614147078e1b1c2e01943398e0101fe242c705883d1bfa091424046cf8002003458644818902121c36786bf00ca39147f487c7225a01b40bd802f02f2046489f42c5858a37f2339ce190476146c24386570ce64a22949c0ab045e37f42d38b1d02f606a4945d12d1b7d4a263878e12a50f37f40c587c4a50b386c641890a8123024410e49298b0624a40ad4a079406281c2e18a0ea0f73d8c7c8804f02a53c0e3d087591e0539fe2e385c91849378e2ee8e329ba7374c6f181891cfd374e0cf8dd292ff037c83d48f991f225fa45fcfb7117d49ae0bb92498ede16b2923d24724922a540958a8ea49304940938af6a48f285c4fd812d1421453630d914ca47b0b6420c5235806e2282905cc750b8a30da8f5c18302cd476e11b8178a3ab088c2c8816682b301440ac51d38f9a01ba8dcc3c1047e047a8b6c01308e539065058ad102562aca6e4c11b03c932267208c891b9145a61388418a2bf01f48884e7d88b639f28a1c5290cd544d61fb8089025a0812899c5410b7215aa7cfc45f121134a630e85e11a5133fe67f8f9ea1e7110c4844fdf8e923f7a41acebb05e643cc41a51258d260bcc37a87e321c5444616a82e8a20b3ccc48e50ed8e82161a868c49d0b11433639b90cca18f380c3528e0c90b71db416a86e10e820efa0e3c85b038e400a84ec5570969426e37d861282db04d40b685d5036d3376014855d19623374305508da43a3efa1b8c09d0dfe076c0eb802d06e244447a943718dfe0dc493d84c10c16042c27c508b8982190c3055075888a3efa837c661044e0962806d00d1719419e66d86cd052e0b04170502f8a3a07e2394c72d0e52121c8e9502d88220efa812c7510eaa1bb43758baca01b11145bf4fcb890616ba7a2c6071e893f1e13c82c69f8318a48ad4f4d873a3d327c4c26b0d0135c61cf8cda8f2f1e5c3c78d7101a53d36345839f234d36ae3458daa9e73147c36d4d718c8e35c2798cc270b92297a791c5c30b8e29f2790cad502562ada78ac6e718693c0613281ba9dff171c5344ee5951604ac5da4edb8f4241947124ed986ce2552302c43d0c0a133a765c753077e0f0c12190f11f9a05e2764ccb12116182a75dc3f3248d3abe69891269d4701240534e9f88ca0efa74bc2b31d271bf43294e9181e609d2747d26b0059361628f8d849d1b3edc9054e8b96022dac1798bb29aeb1e6410c4d419aea43f24c6c54f0ede05c42d7484f8ec2213c3d140eb8c4a2632020c04101d5012e0258d409a0f153c6834e899c6218742e78e8780a2139a742c171036d39f637d85889cf7043c089860c9cf3189425e4e678dce1d7c7ba4e4998a62a2c2dd8c349c8b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17dc10f80cd06260f440f08dff0c1a074c3a1810707d6090c6fe444b815e244c70b850b1c1e112c3e3912d09262212489c0131c0a087c1228247047637f44898e0a914302ec0098e050d8a0b22225cfe90176004c702844b0d7e0b22225d005015e004c702821f1142382c2258e17048a08ec6fe8913a1963802450c239048608fc1238e011bfa359470b883f0a12162c56b8e10889702bc05d80131c0a087c06786290a12384421b8ad709264a1c11e8d8e8027004c4508e01000608dc2258dbe9143004c12588a11b7e0b740c28dfd04861062450c1990025038607280e1110338040018dbe8b2b087c121823f048e37f46b290531c2d004e69a8dbf00260b6470480e11226004c16c90051a86275a009cd351b7e380c01a806f0f8e40144408d351c0638644508e171b7e00d416a80cf194e32948028d431c02004c8408dfd0f9a0ecc1dd81770f6e0fb443e83cf1c1e385437585949a8708dc11a8d419bfa1ad46ff48818472090c11f8e01110237f2656c0e1069635042018315062e32b269ac00305ba275a656ce0707a23c925e4cf550f9a44b255cc1891b7d231e0c28e008b2b142c11b8e0101be32548968e0d0f9a12643d885951c2522861228247047637f40098e00911308dc0ce8e00910b38540c5819b046e3802435c1991c0208dc225c1891bf9004e70d8dbf01be087c4358e03006a228487a8dff0f8e1f2412090050f5a385c8f581610b16165c2c780131c1e385436c848f15ae124c7068e110896384a440c8891bfd21d66df8e0b0696037c4358e031a820c5418b8e0705160c32436c48d1c1921ae125923c8d87123c70646c18a3a0bda2c9c6c519510f5e07c81f887a7386c01a8df10f8e1ee428c851f1c22385c40a854b0b1a165c2c986c30d82162c70a8dfd019e00d46f887cd0f621f1c0fb83d30356165470043d3994605e458e8101076a37fc8018e0b07a60f5c793459581c6066483744758e1e38620b3c2dd0831000e7f9847105a211d47078e191572384c02f80031bfa08dc656400388e20b6c7018e0d08ea383c70c805f1572384c5e48e0b0006127c70a4003845e16440b380030ff2382443c83550b2a328470b447581e611c423a8e1b06c640ba23ac4751c2e146c238805f01e608ec06987bb86c6386a23acdfd1c3611d43fb87bb08e22f247058e1905ba38244638e15031a21f223ac47101e6017c1b1851d01a608d46b2886a88e311c470a847509c7125c707447588e238544408e17093a383470d8e051c32017c36284250a1611d443b8fe11b8a381c1af84e31bfa08dc9398d3489c7381470c86c508e2385424e8e0d084a220470b850b08ea21dc7f088751eaa0b1c008837a88e3386c7028e1901e6017c7f98e0d08e2384c289886d1c1e10942718e071f760d7c7058ca11c2e142c44244e39c0a38644368e0f0d8a386c2388e131fe63834079805f09c60d941ac8e0b1c12350c7f58dc51bfa20a443c90c10b162c740358dfe9fd71adc41488790b224302436c4711fd5138e702827d069a144c9398ca103f2138a238ce1b1c0a3864079805f08e2383c28e886d1c0e0d3413e900101a607e411d84e3846a37f470b8dff0b1e43e427150019c3638641ac92989fe7127470a8e190936124470984711c1d3fae24a8e129a8709f41a48e1902f63fdc41287b710f92f261b0823901e6017c70c8bc901a6383c70d85131a6b2ae47094cada4e6386a5e4c05f01e608e41b080d312d3147470d48d38926384a463c22f0696125c6df80e122320624702901f05962114201836d07a20c547928e070106408c459c4ff1a6a386a0b3c591031a059a436c51d01e6017c7dd835f1c16034c0fc8351047608d46fe8e171aca21ac3fb8fe121f20b22435cbc90fb7125c70a46bb8d8a383c4638e1a801b08bc02c800d209e41dc84286ba801b002c006901489c7073c4b49000866f088c46942a5916637f213dce19018a0304061827b1b7e03dc08292991c2509ee13d82970db2383c70c86bf01aa031401a806d195a1f1c3e48e11066e1e747048317054a431c38784311c26138c264433781fa384c19b850310da383a19bc0f91c0203f470980d5018a030401a86bf01061f6c70783371be2162c3e687b110d602dc1a78e0b076a37f40c185971c2e350c32b4d79822e4392435c05710d62044469cdfd044a22ce1da8e0a8fb703f470980351be21afc3e38fe90fb63814436c6d91c351f6e13d8ff28163329c652811b211204040ae823f0b160d8403187330da202c40b28f550f9a21b469287db121521b611f851d01a620be03d80d5251502c66fe818d030a062470a8e011b7e220407980b10b65203e80283b51bfa06240b347d9a232381235dc011039d041602f81048c13385c407858d1c2a06ac70082271fd201d40bd805701aa182470583b51c0a44b43e687b10d7620440068ff68d77089c06a80c5018202fc6c887d91c251826113885d00ea05ac0bd805701aa030435d86091c1203f470986611166096235dc081016600046ff84030d760f440f781e4901f385c03a87b904da380403381bb02f603542398007084a43d470687cd0f62203c24c8e12901f089c0bd87d98cc2096225cc0fd1c2603e470080d5018a03047068d7921d61f1c3e8880f0f7e12e429685f70cb619843288e168c1308941a5881080f30ed470583630766) (ReplayFast.packedGroup 6 0x34c08280d501f236fc70081830446058464c8f55000202b208bd0b31c350176212880480b7037c0808029022a37fc040805d045a386c1ac836506be0d8c7048e0b1c0e381407083d900b6045c13d8e0f08e2385c23c8e112006142425d427b80ba386c1b18e0506be381c35b805d1c360d8c702805b022a37fc1b28e0b06be381c1ec83591c12038411680d10102037c0808029104242147dc84df209d045e02e8e1b06c638141af8e0704fa0d6470480e106ca382c06881151bfe046408b80df194e329435f86d51c1e138c16181ce845b017406181151bfe0084116822b1c2e356c705405d9c361c2402e89691c1d017602e8e0509ca09ec703827d09fe016c08a8dff0102037c0808ca31c36147c28c8e171c2208b405e904f10de200c82586c70d92400c2a583d507b6447a272c44d1c3509ee08a8dff04f608b470b851f1c3509ee27f805d1c0a016c08a8dff0102037c05e880304f6386a0f0c1e1225909ee08080270a3e146470b827b1c21138e11580df020200a41ec8d6709bf074c28385f7099e384223cd10b0d8111c62d386c0889b008400280d501c6034c2898e1288974114212c2cb0d710176010800500ba035407180d31c260d3e2898e1a80bb0d3c707805d022a37fc1da8e0b0456020406f8e1b084a384c2819045059608ac06f80270d72100c70383d11a89109670d8021000a49cc28980d301fa31321a7c1170232329c65283bb0e8a05d401486d30d82386a13dd00304ab0f441894169800a0dec0b081691c2e162c2c886571c2a19c4463421f9c2635bc07b8e011b7e060c89641c7806a061e3bf816081bf386c08080df0a3a147c28c8e0f1c2e38440c38dfd0b2e0dec7ab854a830f087c6538ca5022a04641dd83b51c16464c0c340df843e0d140108027000a034c0e383131c0e0d1c704870704f6037a0e3c3450042087c014801b194e32941c781c70e1a1b4436b41c780520f4410f83450202001408c855f023a156c6fe84cf1bfe384438686bf0db2383c0e386591c2d087e1a28e1b0e1238141a68e07068a009c1898e1b0a32384428e8e0f0856147c70b834d1c0e0d4470580bb02020f441f38dff20062004825891083ef386c00285131b2107860cf8e1482c7001470c816306f2222a0c3c34f1c0d058e28e83d31c1d041e01a80df85b2380a009c51d000a00461ac8104801b0d648504005800a384c071800d0a0a385c00889131b7d004606f8e0f0fb60014709800d0a0a385c1228dfd047638041208d6501c6198c0c38bd4801b001470980e3043e07dc700800d1c16090c11f82471bfa37fc6b28e170cc206140088e150b1e09540b181f50ff21f2c2e685cb1bb61d647d6401183c236fc06f84e2801b001470980e3020e07846df800d03ee380406f8e0f0026381402d821f06a202f43d880111bfa091470b866104b2125c4448e148023004c702805b000a384c071800d043e0d44827908501be383c0e78011092e3264059c1871c2900360028e1301c6037c70780131c0a02040598dff047a08fc1208dfd1c16385c006858f0fb507860fb8e01000a384c07181e1010200040058dff047a08fc6fe8e0b03061dfc64041e1800a384c07181070026381410f8d0306a2382c121823f03c237f46ff8239913644b20fbc0051c26038c0098e05043e11c411b82391b7e37f48aa8e0a81c7038c0738880820f1afc06780cd020d037e0028e130026381428180df1bfa090c11b8e0b1c020d4407381f71b7e0bee05587ae83ef0014709850301be37f411e8dff0102087c0098e0500b608dc70080e70486382c1a8904f2096091470b80cf019a0bec70a858d08f21afc083c70b1c35037e0028e130a06004c702805b043e037c70a81071c02039c0fb85971c2e091c1208e0b1bfe35941a88081209e326482581831b7e0bee24e8e1911a238320fbc0051c26041c70080e70a0607dc705823f1bfe0bec0c28d9285f7004c70280cf069a386c6a48e0683ef001470981071c02140c07380131c0a0d44055800c820f00147098503002638142388235047608e46df8dff1c2e382c071859710c5037e0028e130a06004c702859101be38042388235047236fc6ff8e0b01c6218a06fc0051c26087c0738663030e35ac0c391d4800b00146df80df03ee382470c80131c0a0b7c7018279020e0b1a06fc82910f238640028dbf0026381424f8495093638547078e0d0d8a43042c6859101be385a0fbce19000a36fc0018e010026381410f834901ca127c24a849b1c2a383c70686c5084a278c450850b1052385c43c824508ee16446fe41078d8a2c3206fc2451bf9001670c80131c0a041c06f8e01046e08d411c8dfd1bfe382c4358d4305f63d5400291d2820f112c0098e05043e041c70786c513c60d4470581e117921652083c86b020d078611c82431c02060c6fe4107820e384404289131c2e112c0f08e1503ee43ac36141f7810a004c70287c720fa40146c68e0b048608fc6a041e1802638144898e17225a1f1c83e90051b1a382c121823f1bfa37fc2c78d6509bd041e0098e051226112c249848d110a383489680370f8e1f243e781f70f5a1ef470d81e1069a0d247038e09020e323a0f0c8850026381402d821f1fce02046ff823d250d041e24386bf091a38342498e1523623d94268853509ca3d9c0838285218e1bbc87d844c820f)) (q (ReplayFast.packedGroup 6 0x3d470c805f000a02f408284ff00060d4470d8e0b0026004435d8e0f1c2210ac5eb40039c32001407b8e09017a041427f82dd1c0a000c7008e1b0026147c7078e170d8a089c4f140bd817a03de23a8e13092a03da0b1c16303c903de23a8e131c1e071407b8e1900be00143628e051c360d8c85041c59c1e07146fe84751c2607dc07b805f001e001427f80d31c360d8c1af8e051c0e01f424d8dc502f23834414858b10f243020fbc0031c0207dc7058225069603dc070805f000a386c28980d306c6278c70241f781ee10a470d41c586ce000c20c80031c02088c23a8e1301ee038470c805f000a14341168e0503ee1b1482c81c4845b001402f80f706c2087e1a780d283c7038412c40118a3200420e9c23104660a920cac96902c905a60568e1882cb001408b888a82c70f4464f411b8dd6386208bc2d91c0603f470981631c3502b605687cd0f6e067c43e40ad81aa02b2085c0d500d904062c883b51bf9037e1a4907d210a070205dc52301c21202058cdfd045e4a1a057ce071b1237fa056c19f2259016e1628dbe806b00d47f3400d81fa003202ccdbf015e02e405d805b000a01641ac810a80b7018c3ec40599c0236fc704805b1c0a02b46df8059023502b67008dbf00b6381427f8059015a02c47238e110a0e383c36c88e28163001427f86570b16060c057800f1aca20fc7aa83af076e1f3401740ad800a14ea02dc0af017202ec88c405986c620f4702400f805202b4707800f1bfe016427f850b0a0e140c70b8e111c26181c26385351c8d01660b481171c2e386c0b2819500b2016c6fe80df020202c4700822303a502c60568e0f016238140108e1b022e385c6c28e09000636fc055892a82d305a470d805900b637f406f810106ca0d7c7058e07045e1eca0b4c0e10179016608b8e1700b203840ca80bd845a382202cc0ad1c1e016c6fe85911c2a162c08b8e1704fa02b4707805b1bfa164470a858b022e385c06f810100b2386c0b28255118e326202cc1171c2e003c6ff800501a201640428e110c0e196202cc0b11c0a016c6fe805901be413c8428e1b06be19ca058c7bb022e385c0078dff023a016c6fe80df020200840028195017a386c0b2851f01a641dc111822f1c02382c05882730cad057e0c4912c817b386c02d8dfd03c6057c08b8e17032a02b4707805901be04040b2851f017a3d540b441e3822e385c0ca805b1bfa037c08081e31b7e000c70082231c36059464c41e3815a383c02d8dfd0b2238542c581e3022e385c0ca80df0202087c64c827d8446380470d82558a3e365a114c5171e89087e08b8e17001e37fc0148005010a000470890f50a2e181c26387d10ca213443df90ac83c7045c70b8195001e37fc0568e0f00b637f402c80df004200147098ca10a223804069822301ee36fc0c181e30b16164470a866f0ca2181c708808510221f1c10f41e3815a383c06f8c92832b008400280d501c6034c2888e12822f045c702819506c2016c6fe8231015a383c2cb800f1bfe037c08084e520ee020c70381ad87ce42fa0cac021000a09f470580ad1c1e040402d8dfd06f6405c08b8e050462165c02c80df20ee06b4703835b02ca386a08bce1b022e382402d8dfd046202b4707859701be04041ac844d20ee05960078dff0052009c04180851c0e0594708411780b637f411880ad1c1e165c06f810101c2045c6df80031c02386c0ca81d3830a35820cac0270106381c6a2800f1bfe02b4707805b1bfa04041e883e71c160dec17a8c9e822f038408b41658a320c4c0f184ce822f016c6fe80df0462446202eccb5138e11ea007c0ad1c1e016c6fe805901be0204114805d1c12003c07086bf022e44ec70b4117822e382c0109284822f01740b28e0880bb386c08b8e0500b637f411480df000a0d64226805d020a44646df405d9c36016c6fe8229010202b4707805901be13fc28c851f0fd2384470b88790856165c239400f9c12017408b8e05015a383c02d8dfd004200140b28e0b032a13fc281800f03a6034a0cace0902ca382c0708e1b00b637f41148081015a383c06f810120ee165c4878e1682cb017407081171c0a009c1618165032a095470342c3815a383c02d8dfd0042001427f850301a6384c07b81d39ade36fc41e8e0080bb038470d805b037a49946fe8229015a383c080800501a20d941af8e0b1c0e0f6402e816503a6142c28185f71c2e384c32c90970ab6423a08bc021000a045c13ec0d501c603847098e09001a386a08bce1b0102016c6fe822901be01640de827d017a3d540568e0f0202045a13ec0ad1c1e016c010800509fe142c70d8e1706c6034c1c6811f0abe156c298419580b637f4040822901be0164430416580b637f4040822901be0164225411b830621d208bc37b1c2e147c0b440b388ea3822056c96900b602cc7aa87cd02ca36fc0568e05022e382408d818b091e3274706411b81c244b208bc355022d02b60b28dbf01663d543e687f71fc2037c0e0811b1c1202bc0564165892a384c23a8e090026386a08dc0df032902ce02d8dfd0052329c65280b30462088c1148e171c0237fc001811b023a36fc13e805b1bfa04042c5859d0316059213ec2f70daa386a059c05b1bfa04040b080b3157109ee36781c48167000c24b80b31c0102b6056822d86b2386a056c05b1bfa037c0808021000a) (q (ReplayFast.packedGroup 6 0x35bc07e8e01107a382202bc0131166383a009c0071bfa004400185030a16384c6b78e1b00b2385a000c0071bfa000c6df8189000e37f402b80bb002235bc000805b1c0a017400980b280af000402d8e0500ba001c6fe801101aa000c6df80572041017604180811c0e06b46ff405b800636fc0038dfd031200040038dfd002203540018dbf00ae328c02d8e0900ba1f1c3e687cf00ea1ec44228e0106da088c4bf881107f6020471540759fd240140038dfd0022003c13486b70d6a02ba02ec82f0021016e0038dfd002203540018dbf01f2380411191188027001c6fe801101f2380411180d5000636fc005c057220100060038dfd1c1608bc00880d5017e000c6df800f0026381402e8083010a002c7038e110516016c706893b1c0600046b78e010306071a000c00f0106381c14580851c22004405f893b1c0602046ff800b0002001c6fe822f01aa000c6df852300da03fc0e3818b00ea1f1c8028ff10b16123c707837b1c2e19c41144075800636fc085801080b701740058001000e37f4117801101aa000c6df805b1c1203e47008183030d016e02e80811bfe002c0038dfd045e00440018dbf001e001402d8d6f1c02060c0b090c90fee07bc165816280b7001c6fe80031b7e016c802818902c1016e0018dbf0f8e016a02ec0071bfa08bc0018dbf00da408c70440158506357a009c00705820ef2003c011000636fc00380f91c02066402e8e05002a3fa435b8e0700261dbc008800701f2380407e8e130186000c6df8ca7194a0ddc03a92431b8e09dc2cd8ff71c2a02dc1d3407580ba381400a885d0022001c07c8e0107a2101470582250661017600880031b7e045c00340158f8e004400380f91c0203540018dbf033244b2003c0031b7e382403a8e0501be205c00384751c25001e00980071c1e169c70b85a11c2a38240018dbf002203ec700819b044e197c0f140079c1201d470283490026162c00387c70f723fa405581cf002a11da003c0031b7e382403a8e050026162c00880d5000e385c2cf81e0800f0d240018dbf0022142c02e82271c0235bc6f881c1000e2eec414405d8022035402e40759c12004c2c5801101aa000c6df8057001e1dbc1da83b31c160d2c03c8e0f00ea1f1c0178fed0332385c700850b03a635bc82080011be101d603c8e0f000636fc704800f00ea0ed4705834b0026162c00880d500ae1ee470c80ad1c2a439c70b850b03a6434a03cc0031b7e004c00885a102d2385203ac1710027004406a80bf000636fc0078005194e32940bc817b00ea004c70780791c1202c470283b507760ecc705802f0f8e1f3442e86090f6e0f3c0708e030506357c706811b192903860bd8011018a000c6df8005195a0cdc700826f0cad02c60098e0f015601e47048349000636fc0098e0f001e00140bc8075002203543d740798026383c007800502f201d40bd801101aa000c6df80791c160ed4702912d0f8e3fa40558ca880f3004c707800f000a05e403a806d1c0a02ac00880d5000636fc1a880f91c02089413d406d8022000c08b8dbe8027003c002817900ea05ec00880d5000636fc02b801301ea123c706806d01fe43ac25c87c71c223fa456b86bf0162382c7228e0500f2386a058c00f000a05e400980031b7e01d40bd8011091e03d403680ff0972384456b86bf1c1a035487587c71fd20ed41d88e050d6e3f1c7038e031b020f9c851406d8926004e007800502f2004400180131ade06ea009c00f000a05e4008800300da004c704406d8006148c007800502f200441b3826d01fd004e07c81ba802300440098e1280b700dc6f840118162016c7078065002201b47028349000636fc0708057000a143c70d80d306be381c04180f7209e41f407140f79c36016c70780650a1e001406983651c160d7c703806d1c0a08cc11582251c2e37fc70086b705f24a4a05dc2231c0102c60828e17002201b4702834901c2000c6df80f7017602c4705805b1c1e01946ad4105802201b4702834901c2000c6df80f7017602c4705805b1c1e019400285050a12384c70d8e1106ca406a05dc05b1c1e02ec70b850511a502ee02d8e0f0b3a234c0018dbf0172016c707801100da38142808e1101762b5a07bc05b1c1e01940018dbf002201b4702800f000a01d40bc85a71c2e14142848e131c36384480d835f1c0e1adc7f487c701c73274436405b801e001407b80b900b6038c2c5807502f103de0368e05015600441a480031b7e03843d740f5835605e2071c05b00c203d428380e31c2103d6008806d1c0a0d24070805d81560172071c0e31c26001480d801100da38140018dbf1c3638641af86c51c0e37144148fe910f21f1c23b80071935016e008806d1c0a000c02d40e3802201b47028349000636fc070850305f502f630181e680db1eec0098e1300c6001410f401388ea00467048e19000636fc00280111c0a018c0b282d91c0601b47078e1b001a004a036c003032a36fa008c011000a1b1470d8e0f06b211a2008c011000636fc036806300c237f41de81890652251a036c1af0023004470d401387a6384a008c0031b7e001400683591c26034c28c8e110a3a383c40a88790fa221dc7f084ff01c60044702806d0006041c6df40118006164c6df400381ee3824002805f0006038c709800d1c35000e07b8e0905be380c16e8e0504f2) (ReplayFast.packedGroup 6 0x213a19bc45109cd0cd62f2899313c90cb644987788637070c45541f58a8636ec2fe812122a105961b985fa800f1eac003404b81221bb40b24035856639f2003c32d176e07d401a85b511620cb45db81f5006a16d419c8bb3066a28dc37685d70bc22ebc5cb8b8b000e3d9c18d8ab50c42438413584991e36012c91343318bc22e2a196c5ed00690ca63a59278806b0cb40fa834d156a00d419a8a370eb20d541988bb30672171c19485c117162ebc5cb90f301550cc619a8a37069a2ad40fa80350eb20d543408de90cfa0d3c5d78331066e0d6c2e08b9706bf121c3b5854f0b510d6e5d08a37156a1d641aa8baf0662264c6678f9522260d6c27390ab00a2007c0c1838f233a0fbc2998fba86b71d0c2a78075172d0cc63ac8ab5146e2e2c0aa85c7024e333c7ca8ce10f860cc447e872116fa230c76a43558c3a18545c58ba10b8e150c09387c2869f0d3c1fd800716050d3e3a38dac806b19e45db874701221bb45d78f67000e2df458183fb09c200d48b9434d8c423e221a3c6ed1ece2eba19bcd211a7a33aa19ac33504e234b219ac1f50f321874310861f17162ad45be82710e9610841b3837516060fec14684e1052e110c2228589175d07d60fa827103ea148c34241f583ea2e2c30e8cd6866300ec55a83fb0f361bfc58141f5946e148c2b0874b03ea19f433f86210c2a092c55a81551742049c0c38b6d066239ac31a8b97066a121c2d5917523b90cd63818e6e8663171c196cf9b176d07f63a5812705f615ac6dd8571160614fc5d084430dfe183427e81bd010e07f20fac5b5146e17b42eb8bb7172e07d418d826b15690c8e3a8902a863715043a58127133a3424376809107f60c6a0fac5410e96158451b85230d063ef430a8ab502aa2e8409386351a12393c0fa853886372c0c0b2c007175d00d619185b50f320ca451b8993006a2e5c2dc8b8b08be34a48848145026a3c4c1558164806b28dc3a3872b0f8200d40b08d0f090e148c8c18bb2806b1abc3598a370e8e1df448e872b0f8226444ca807d06362ecc048870311d6460c8ad8d871d8e37ec1b4836b0a4a08cc01a43298b8e17045c58f9f172d0c8e3a3872711fe1e447ca881f01210c6e03e84870ed649fc169851323690bee1fd872680772ad43c2878300762db40e18ba085f309cc34342f596060fcc1fd8b6d03ba2ad2165c6fd06ea473a162c76b0b5d0b0e34986cc854b19348a6428d87f6022441c832e85171a2c8ad89b908910a0e77d871084fb188c273427b86fa0fc41d141fb83f6199a13bc3fd0c52499a137c40507120f8212ac5631e4d08e632e915a84631a2c3ad871111ce23a4461882d20cd08be8f08b3e845b2c2c19a8b1684530a7c4618847245e1aa2113c74d0b8a04ac113874d02562122113c7251a11088e00886dc843f0bcc66541f7803e1a7c7bf801d02a107ae9248f6902ea35f20f3cf9d123a215c4548da907bd078e1fd83f5162d07863a58d3a83a707940f582410c15073e6f684d51bd5071e70e8e9a838b39040e28127025a28d20e2ca5f024a2e220e0c0ed014906be3d58fd4835306a41de41ad85e643620d5c1132315059e0b383bc83370b442058e98832b1bd442c83dc831711fc3b7854f0ea611842488fb7091605b47d0828d0059061e1fa8cfe8307043c11a81e6809303b402480a082d318b4809416599e6161a0b1c5290e2105862ee920c822b10148ee81150781057e93a921119e63d1c372411ba1da3eba08bc5870e820eaa085c46720c5041e34a888c820b2b0c5234101890e03f207fc71f1a1103f616a86de81f30e0440d8a46803f00a400f815081ef2d442948b2681bf41fc06f85c70b92304a07acf231e6103c628b8d828007000c7178e27062e38b2071c7910835037e83f80df1891038629a8f3a81bf41fc2e28c1a818b30f43178c58817708d474840b981722a0453185b714dd02e605c91ef14b502e62e18a58816f292c52885c314ad02ce0598e8103123792059c199030a3772058cf590cad02be39a8743078102b6119896c81571b9c34587111e6e1a9a048c6eb176500560318014810b37646e9408387f60cb2040c4591bdd01e637e858480eb1524532406d8b7246da02ec74722560e744ce405b87e62d9a02cc7930f2213cc27d80f1013d015e3a58b8e805f1bfc74e401398821e7a008c7410e660efa007c6931069001e37e82b3207d001602f849d1e51000e0018ed3063e3b0a001c32306363b02000c02f1c0a001c6fe80031b7e004c70081830002004406a800f000a016470483470696381c705828b225a015c3e388bb1bfd0166017806d1c09015e1f38d891ab207b430d8090805f004c000800f000a0d441a68e0b1c0e00bc6ff83e71b1220cc0f6402f800e37f400880031b7e004c700818301aa08e2009c001002203e4704834b1c16386c1a48e05016e001c6fe80031b7e004c707802f0f8e203c2c581010b2e385412a8e16805f00440018dbf000e37f406a815e802700041a58e0b1c360d2470280b7000e37f400880d5018a000c6df800f194e329436c83af076e0fb40c4858b005e203c3e34001800202e40038dfd002203540018dbf00ae381400980f91c02060c3e240138002015c70280590a0a385c29180131c1e02e40038dfd0022035405f80031b7e03fc27b87c50b3a062a02cc0071bfa00440018dbf1c26)))) (q (q (ReplayFast.packedGroup 6 0x3edc2674259854e0ac401640e581ca0db44218258899f1dbc7ee88be898f153c10044bb912a36ea093c4bb1e42049c0928b8c8977298c507812d147108c6375823089731d041c691be892f171c5f74493996e248a248c09b02a112060bf902688f7324417044798932123481e447785262e9223ac3f907ea2d8a239d13708e62aba0e9c1d30c2111ce89b83f516cd11c609a8145005911a60b58e8c85871d7c161428b8dce0a2a08ac38d0229046e15b811a88bb130c66e444d81b63662225c6150f510d1e0138346811708ac045442b8a0e40e2190c5e906410d363d5834c884b140c48a43ef8c2a422a1eec5d513190f6e3b5899e87ab018c2b443d38ba2347a1d5c61719d5012610780488307081c0c143a78a9e3a2211ec23d1f910e3e39887390e061b8428e87831eca4154046437b80be4a0a1b8c55719190d961c690f086c71d1c89543618bca27921adc0e510f50d1e00d9152866b006c46242f58c3245920c7c61f031d0af630f89d285470e2c914424181da20c2106c04f1f2d01460a8815500a234820fec25f083102f6120810f041a02f20b2c735218905860a581390de1024630f86fb0a6a1692025c4450b863aba01fc62f250100ee19a8ba900762e5c1ad8953176e0cd45d4803b172e18bc1b18b7d00963c6201dc03f066a2ea40b08bb70b9228dc0488b8b0a9e16d401d91e282c344c401f4091807e0cd45d485c30b8a0a8a01fc1611f162edc01f804b868e024201fc1651f162edc3a383351f2a23f41b08f8b176e00ec0258ab502c23e5447e8895115224143f9803f1742155c8a68fdb0986189c3068fef03fa230c4c986ff013a49ec1b88f530686352485f8297057a316c5d786890d5100fe3138335175218b4333824b03ea00fa0fecf8b176e0cd45d48f9511f63c5c01d804b156a20ec9318ba082cb3e2c5db8bb31fa224143f988fb1e2e05920e6c37924b905965d98f8b176e012c55a81610c4e0cd45d48993039a1e443c7803b1f4e498c1fe8ba11fb6155c7f7860d098645340fe8165083107f60b08fef00962ad431383351752264c1258269041219ac069852305a213f4008845d12dd07365d98f8b176e05840258ab5066a2ea44c98fa724c60ff45d0841d08363fbc12e8269039905865be8161066a2ea4294804b156a1d1c0fe88fd120a1fcc33286290efa18b417a8ba083fb45fc5d9876b1f2a1bb42438baf05aa4022025c3351752012c2ef8bb7007607f45be852906c60ce43168bb317421dac2ab85dd23bd07f63ac803b066a2ea41b288fb1e2e498c3008ba0809707f40b088b911fe22dc3a38f9500963ccc58141fd866a2ea451b824f0cce19ac314862d0a4614a45d08b7d0c32245c5c58f8b176e1d641b288fd11fe202444a81fc85470a8c5db42f589a23f6c8d88557066a2ea429482f50bb62edc025837b1766479c2ed8bb70b6a0ce21bdc5db176e0cd45d4876b0b5216d41bbcf9506d3240c3e08162807718a43ac803a869f12ac21784a8815f14fc8a080ae807700ec19a8ba906b600ec19a8ba9069e2edc1b48b7d0a52199445a8f1713be3cd45d94369866a162c3278ba91f862e2c2a08f351766277c48e89230c5622543f9815d1362199c09081810496237c51b434f866a00ec5d4836316fa0d9447e88fb120a3c5c3f990b913be2ecc7b383fd066a2ea4333834f04960bd41ba841886cb45fc3bc834717650d8e3a38335175214a43328ead116e012c1b0c2f50ef90d6e2de85bf176e27dc51b40b1847602c2190c14508c213ba01dcb9700762ebc7c58bb7066a2ea44c9832101223c642da85c30b922e2c51b8d1f0a9e117c09a814519e63dba190c76b090e0b4e34a900920a21b6a01dcb9700761bb40b042a38bbe28da13cc2d7052905867c58bb6807f245c5c5403b8d4200ec1a79158807700fc5d98b970ed6121c0b08689066a0bd413c8375007509e666388c082c33ce4169403b866a1a9c3548443052e058401d85d10a9e34842508b210b5d00ee51b833505ea2ea45c58ed516fa1bfc1a1809d012a2ad401d8155049e049c6738f2f1ca100fe3a4833517521b9c8ad868b1cce0a2c48e891f1242149c461882d0f8226fc35386cd0e2600fc48a827910e21e743be832105450d3e93e8bae866b001c3d38bb686631d2c684418d8d121a9a003c0070c521d1c3ac8335031a19c411d826b06620d6c0ae834f172e2c741b081a30b3247741b28d01113e444c6ed8b8a869f0cc41ad818d04d62ad41258747000e18a43208ba122ea0d942a191dd17162db47188121030d0cc619a8a37031a09cc1358007047619b44c985c10b8e2e5c5c586471c62153c484845101a63a242058f61117d063619a8a3706620d6c3bb818d033a3a0a198c3351326001c19883550e8e18a40ae824506c60d943208b9702f20d3c0868d0117150d9655a8ba122ea47745b6911306350d8e003824513260cd419883550a7e0d8432081751742150c5c590ab1d1205421b0cb9702f215042a4810d171634045d04331800e16d41ad859f172e16d41ad815d069e0cc21adc00706b60244376874f175e02d4928435b800e18a478c43358bde001c19a8b970c92191c3ac87470c52264c3d5827106aa2ad44c9841d08420ff493d906b07f62c0a1aac7ab0c4225ac21c4335866a2e2c138834f02ba38ca1a7c7ab0b72150400386291352) (q (ReplayFast.packedGroup 6 0x15e600c896e880f0064203456d80323ca229dc01920bd0c1e00c830689db00647db44eb80321d9a240c01912bd11b600c9244882f00647a3441380323eea1b0c01906c10e6600c8cb285370064650427f8032235a10ec0191215034e00c80d283e7006429d402d803200b20f2c0191e25073e85d90c2836712b425a41b18d161d8c14d414997b2183a0a3c019013a353c81d8c85115e086a08dc6ed0bfd035e3908ed480971114025871d0e3e232435340cba3f2449a064c5c70651031e3e08ed90e2502fe3f990e8813f18a48704085826601a600c8b3280cb23bc0b14063a4a60872030c45504f9017e00c8149210d01560868178804b35e40bc4023839e3702010c6e70af100664a9806500c2017c012801900aa01a406380bf08da15b401085b5010a12a4498853520e100860318061077a027c063801900d2009405f846d242a189c7e980550046219448d84ed0196438431483fd019237540d982970042055c0d886711afd032e02f8065242a031c00c8069004a02fc236809f0c4e3f4c02a802310ca246c27684a90042055c40985f48193032c0648708817f006402a80690042008c3158156804715b401180c700d2027c90a8fd300c601840128019017e11b4313906d09e2246c1de40bf80d201542b690191262031c04f921506ea02fc00c845b0146325c8388146804748541ba806300be006401187550ea207ca063c0d704fe031a06bc1e5018e046c06b921500c6018402f83bd148e4a341fe8411036219c41bfcddf03323a0a0f2c0d7018e046c0f2827f80d201544a5837f102619b413f41e580c6017c173921500c20ef494683fd082206c4338817e81af018c02f80d68367018c02f82e6818f031c2da801900aa01a40108157013e48541ba806300be008c17382bf028e406420b826b0365031e032805f094d01a604f80cb018e18940f289090cce19bc0348d210cb20d320f2c45f242a0dd4031805f0032008c0f281f3857e0b9a0f2c09f029a3e420a3c37f04fd027e04f814700ca018c03081e502ca0dfc3b7827f0b6a16ba0f2c019004201540a881e4828f018403192150032008402a809f02a2051c0f94327879200ea0f9c1f30032008402a809f02a201a4031806102ca0dfc13f85b5215619b213fc06300c20ef41fe805500ca497c13f41f38032008402a809f02a201544a581e5a42a018c0308147828e406204fc06300c2260c1de8a47251a0ff414b809f036327bc4bd89f4813f031c010806300c20ef420281e5201e1d5c90a8a47052e104c20883fd251a260c02a805f0ce2027c2da8085128215e44a3409f803202fc90a8375013e0154030805f0ef209fc47e88c30d8e06c46e88e8303e6388a0d8c05f02ff06240c28de6828f10441de413f8a820cc202ac055242a0dd44b9806300be0b9c09f82b713320fdc8c8829706ce1c9c3c38f810ffa0c9c1768147024209ec6a889ac828f018c02f82e7027e0adc35a817e827f015490a837512e6018c02f82e7052e019400c802313de0afc3a4813f12c20fec0a385b5036212044e1854105f63424413812119b60ea486689f4828f0064031805f05ce48541ba8023057e1d54030839880ab4854030805f00aa1abc0a3875507330e640dc8fd300ca017c25484a718e213ac4d2414780aa051a357c055028e18ae031805f0fbd015636286af00aa17740d885b500c6017c1738f9102424a3415b82970ce21b3c47e862a8d9f230c44a86cf1362273466d89d08ce30adc37686708cff1eac73a41478cfe018402f88f3028e01a2367c9bb19b626f2364d21d0d591b1e4ad8cdb12b91b16357817e8d871eac82d41478baa051c82b427f84fe252a360c3f506351aee2a183288d6b17bc7ec46af8bde19fa09fc06100be099409f467f80c2017c13881b88cdb19b449a85b9126119e62dd90288ce7185c69746718dd627a22f9c09d0dfe0d0a0bfc17f00ca018403485dd203a3fea240c5f30bba27520a3c147090106c62f481471ee504fe09f81b08cdf17442f080688cdb171c2e089b68ccf05348de8e788cc7187466a46618d161b9c353465f8aa234ca328c74922c5192690f8aff07f62ac2315cfd10ef21d744e8460987e60fd455145f18bd20e660a38f730be21d0c304832112c611441cc4609870a17c208ec11d2085180e31285808b0b161438845fd8ea604442bb820c8bf7344c59c85b9165917de01480211f22235c52345eda17e0cf22f2c70f1dd1163e826858f1735177e57b83f11611176e04480008a5b070c8b54501880a42fa26ac7490e9630c2047c50109aa14b43ee808e8b9b178430e85808b973c4c25e40df966e3a3a05cc0df017116a623884ee8b4f0fd41c845a58f0616921cccf13073116963a2855f8abe157401641c79c3a071c70f84d91d41038637f80e08b3b044c85a459b8d0e08ec33e4597975609ec5f0459587ea0fc455b4593808e0baa2c8c73f22fa46c430543e5847e0f946e4458f8c6a2e422c2c4d30de515a61f88a908ac7155c2d6454b96ae25ec5ad45278c2a190c3074215842a087430d92188a4b1d141d481131abd10ae2158db70a95143e22291c91da912462aa84908a1b0b34173450b8bd20202284c5e91105141e3a48fb0897712ec47e45038a521c5a27bc5dd0ec913960b88de289c7192493544e1824249ba26fc175023d079e0e181e6899f) (ReplayFast.packedGroup 6 0x79a296c083007e10ee2eb807d04e21d921acc6eb010600fc1728ae90bae0d32172c083007e175c243876f05aa22b43d881010cf649b48be802d214e01dc1ac84a700a60b92217c64123cd073e21d84a682c304ec01640c987922eb2041c6eb0192312c0418ae9007e1d1c1ae8a8302c2317c2a4863507922eb467c8b5307f6468c3c086c107fa1fbc0e78be282c31bac625835d150617040b08bad19f22d4c1fd842f185a13de2a08328885f3e442f0813b1a4211443ce41618dd605821aec2710bde01f40dc816f06ba07cc68791f30d0a28fc23e842e86bb102c1b9916885130de420c40c98eda00fc06482d5115a0a2430080f88193020c01f835d23ee0b543b68747115a180406484f70a5a2e745b4855d8a9218d4360452da3ee1d1c1fc852d0b8229cc521831b8a9218d418d452da3ee17dc1fe855d079214b453945f7a3ee1d743a7815d079229cc5218635038627aa064c76d05aa22b430091f705262b3c27b85f714662e1c5b4854107ea03222fbc79f0bed1eb61e48a5c8f3f17042dc8a5c8bef0fe41e4813f14b913de55883db879228221aec03f05131db416a827f04e222b414485ef00fa1cfc39c872d05ce08340dd435788a211c2149c6150f061d4c2f088831a020144087835d022109fe1c692688107020c01f87590e8e1bac3d5826b083a10841fe8405081610341ba8be303e62d4c87083f322ad08562f7834c810700fc21c86c306ae10341bc80d303e61214870821d01f900fe01f80830dd631ac13f8ba523ee0854149427f8eda3e641c08f910bee291c16a827f077e0f0c1ed91a0896301f40a085e91e0100fe041803f1f320e043aa86eb0e8e3e4467c8a47024209fc0a688ad16a630b407a84b118961dbc3ac84f707e607745f144f78ab234243be854322b2317c31487830c363fe430544b18dd62a0c3ae8cd31b6900fe25886eb007e2eb40b0c3c9150500fe01f82d507b61db439487b1090e040439c87410d3a004405a90550a2634947a8807705ce1b44252403f89620584041803f01f329a41e48b92807f22b407c82d50eda1d7427b8b690c5e0cd41f98aff06ea37cc12c838d1ae60f0c1fe810d007e2524294824b1a9e2de227bc4f70abb0f2452144f78eba0fc419a44b182c2020c13286eb042a2f8c5d6807d07e21d6419a84f718950f863a987832412235219ac62f0e8e27ca10ac2d50eda099403e911105ce0dd4144873f0e721d04396869d00220f0c46a910702d604f410a428980fa44441b982d505110bd609c85ca832b0a5c2f94161810647740de840505020e2437591f7175a317c31687590dd60f248ac8a8311520f848678c4a81f3170c2e485bd14ba29a431287b102c23312041c0f901061bac8fb8c6a810703e4375808323ee2ba2041c0f90ee61bac3b88747032a33e42588d2b052e0bd45a991dd1aa2043c176879d01063ccc60391590c5218b462f86190aba201a17ac4b1056a33e43aa83890f0a1db416a83c3066a01a436b843b24bd06563b986eb07121d1c8fb8bad080a0f241fc8a8307c21ecc6254189a4da1b5a07cc0f905aa1db40c48abb15d622b43008ab107920fc41be8a0900fa44441ba8373153a0a24179868900220ff40ca418981f20b543b68747115a18040c48ba517ba0f2417a8a7a83131db416a88ad0c021dcc3a3818916d20f241fc8a430efa01f448e91110f420dcc1fe8011051118061c08f9122921e720c4c3f505aa1dcc3a386010efa1eb448e8189172518061fa82d50ee61d1c1e482f50f5a1df4534891d03131ec40c487a085eb0df41fa82d50eda01f488882e706ea0dcc14b87270ef63e0483983a3025a0a2439f87390e5a004446a83fd064223dc59782f3185d0a263b686dd0f72497a07cc6eb18d61bac5748be307ea1d1c3be891d0ee21dcc3bb87af22b21e843b792630c520ff462f87830c022a0c1e4824f125a2eb43cf90dd0a46291c07c82890d3e10d4603879105e91ee624287088f5b1dcc3a387ac86cb0d948d447b38c5e27ca3cfc6eb0f3e1ec48128bad1ed60e047e6907a8f630b5458c479f8eee1ebc3b682d5115a1e7c5c98a330c5e467c40e47af8dd61dcc3a38be318961eb6317927122b11ea6206816f0e9d1e7e3aa83650f3b120452347978f32139a3bfc2731f191d9e08781528e97110c0908e78828f189c0a344c78b9e131a38fc3fb24f91c7632085628e2f187c343470d8c5e35fa383c2f31f051bc61ba83558f563c421a6c26b06aa0d32364c4430d911bbe14f827a8dcb0de41b980d28db70e6419e44d7a4b62302269ce7b00a106261fe8010830306240c08dcc838f189468085830aaa018a011c1c70312008c26b84d309b2370a031c063043517f66fa81891d4903be07780a4803300642fe45cb8032172a36cc0192271169600c85a48abf00642af40df8032037a2d4c0190b51083600c820c8a4b0064292425980320962238c01908e1133e00c84ce88d3006423444b9803212e20b0c01902c10d5600c8354831700640c540f1803203c20d5c01903551b5e00c86f08da700643f341eb803207aa368c0191abd1b3e00c893a801b006400646c7803222fa362c0190f2d1ad600c913e8d5f006467946a78032453a075c01901d519c600c8e348cdf006493d466d8032241a333c01912c5057e00c815e8c570064927437180320dc22ffc0192425))) (q (ReplayFast.packedGroup 6 0x117c3a38bf508f229f448e85e12476348453a435987260d6223cc3f90ef911ae2f091090f2e154c2aa882e88af17841a6442f88be01f42f488cf0d2e154c7b74359800e00fc0b5c76f0a9e117c2e883d31f3e3dbc88487990c4a1d0422b846b103e0f02003c16b007e1bac00389830a3a2e22003c03f130610bc375816b000e00fc01d8359172a13342c48e9722521a2423c4589906a2c041fd83f315662d1c5b544cd8dd605ac1ac842f0b8e001c3ac8b95066a2e9c01f84f7156605ec21c86c30f56102c2068379117a034c0f986130c86438223cc4430cf222643f186f505da0b2a217c359007e05ac37584cd007e05ac1ac86eb000e260c217840f06ba20d2217c16b06b21bac0038b950f720d745d3416b87921bac01f816b085e0fdc1f8851d0b1110be0b58359000e1d643758a5f0dd6305c1ae8335184d05ae0b583f107ee1bac01f851d08f2103c1fc83f7153e08542c3440f856610f20b5c359000e1d640b5840f0b721504375835d0e8e1df43fc891d141620343d0440f8dd60d74535416b86b21bac003816b0fce16e4622416b800e0d643ac816b081e1bac19a8a7c881f001c1ac87590dd605ac2a0803f0e8e1ee4217877d0ff21e4448e8ae3081e1e820b5c6eb007e1d1c5358c450efa239c48e87a107fa1dcc5fd845b02d51dce29490dd24b21c520b5c6fb2136057c0b592608a3b49443b682d52012147482a8e9e887b0dd4796442f8a8216e42178d9d0d1245e2217c74723f90d6601f876d05aa4944804851d20aa00fc0d9c76d05aa3a7a003c03f10621c0c1ac81b3085e1bac26687730b8e175c1c3898306b6001c5bd8b9f09663c148d88c3f08791dce01f8831085e1bac4c18b888c27171c0038b7b173e150c25983310e3620340e244cd930628d221ec4cd087a3da22c4cb310566184a29fc3750d8511e651082b30a7d10be01f88310dd606cc1ac87030bae1ddc1c9834d02aa071473743878ede1bec24c815f02ea1c721adcc7f236210ba0d9c03f10621dbc3a3835b052e0adc15981b300761bac5d38b01106a1d643c3877b0efa1ff478b91590f42498c31483fd173e48ac2ab8b6b1d163aec6938367095a0a8430541b3807e0d6c159883103661bac2c341b3807e0d6c1598359007e20c4375876f0e8e1e1c3bd877d0ffe3c5c3b983c914fa2a2451091590f4218a431683fd14ea48ac2ab8a4505e6087c69381bd03650d6e01f835910621c0c3a383870dd603d41ad8a471cfa1a5c344873f00762e9c51a8b7b0a52293c5cf8833106a1bf42c4815f02ea0d1c23c8155038a39a241acb0107e60fec5b581dd156520ce3bd90dd1e3e1f5412786290de62acc2568d4c86b700fc41886eb06b20d6c1f88587079214fa309c6fd0b12118c3098bc48a7f1bf42c484630c2629121adc03f106239f437583870d120d641ad86fd0a7d161e1fb83f107f22c4c0ee8a9e86b703d403f87470ef61cac78b87d50f821d641e48a5514fa25145448a210a5243744d387a10dea1c54179835a8a7f00fc1c3874102be05d43b787470ef63c5c3b98a6d07810e1e01f8e7d06b220c43b787511d2e194c2c3878b0886118c2298a4709da15e43a2853f0dd603d41c38833174e00ec5bd8a4f173d20ce1fb8d9d0792297a1c3c387169a2d145278b5890631a543d8482f85720aac016449988b614d40488f650941123613881ba85a73c6c16984990919123e0898c5c891b40fc3cc87911e361a1c247868285a740fc3cc87911e361a1c340848d05a506960d281648f2f161c2c4873f0f2d045e2c381170d2e1a640a7480f89d6203c25246138dfa0ab474986130e660452247c48f05a520a66ca8f870a79138e2a785cf09c5207e48485d10c2e207c2d64613882e1abc309481f848e0caa40dc5dd1f9516ce20685b28f8b10343e24815978216f45e14813a35e2b32407cad709e911ae0868151009e11aa2d4d1d90681115e22b86130e7e1a642d4446b8b12194c23586ae90132f342e08a428f3f1e7c77f8c14900f28245298089143d201679f80410955200e4018c170b82297a401c5c70b7229aa400c4b321fd1fe61fc812d06611fde2e487ef8b7a29aa3f4cf7f1ed51f9e2de85c3182d0d5e2f48d0106ae34823efc3fb03fd1f762a0862f109e23844a4812102ba40c23edca7b0b8629723ecc4510ad91e6e30a879a8fa32c741de47cf8036028a3e5d21718ad145e0e5851703a51f260d183bc83af097430d81d71f090a962ab82a48f8f18040a847c584ba10720e9c5510c2e074c08786108f7f299c1e4858e8f7b1d4c3c185510e89010e230804309551eee3a981e50d69010e02184ee8f731d1c5fa43e987d230922d9c16f07790ece3a183b30b6505861c08179021a0ea20a7c14f02c11ece31187af0b06139c22a84708f5f188c2a981e508e2119c2c046858126034a300ce870b0517de2fb8a2b0b822e022fbc5b90b8e28b2296c4ad07550f862a883e0807f1bb401f435982e2177403e819b1f461d9412f80d30906461c14d91f285f3114401642e583e60be406941e7915a1802064c389080a45dc8ee40838c4a1d0c276846119e900fe041803f0dd60d64172852d1506079c30e8909198a1144064813b0f39079e3758a830bae07bc3b783c9175a0e0452381051f2233e483d82a903562d4c0148175022a07ac1fd871d0d8e2f8c3148c5f07fa) (q (ReplayFast.packedGroup 6 0x1ae3ab829700d60ef416c84190e06232405883ed000e31040f181a39b7227ca035c757052e068c58e8fd7077610640e58d810e060fb40038c411dee3adc768806b1dc10fb644f84da8167291c15782b5014e053c0b083a5056e0a5c3aa86bb07fa103411f817911a60f0c32782d905b642541f68221000e31044578c4701661c0c3878eec87db3d6420a83ed10521292110c64f02fe299c71d8df71d7e088475a46bb914a068c1e0414f948e0e9415b87550ede053c023804f07860f0416a90950fd1195600386bb0a95053e52382b5055217442a788e11eb223bc206814f03d6185c32a48ef948e0e943b788e305520a840a748e385b240b2470c13b055223842108793029d238615a82a905be00b446fc5d108a211fc25344fb883613ec3c48ff489f7189c0718419041e13ea304c8df0c11218e4318c0e91bf0fcc5f348d78a1e235c8a188b7117f230c44a88be91af2ffc6858bf28a1f30ac6028c6f0a1e31ca45fc8bf11ae336c54348d7917e336c6318c6f1b7a30c246ac49d05d1234e8cd860c80b30164275867709e9234624284a0919f315456e83fb0e35232661c80b1039502ce32787cb01664a0453d430d88323334061830c9137226c20c48c7951630d42e28c728d7713544638aef151630d463383fb0d75231e6c3897b220a2bb2457c97b115d23160f1906a8fd7184c66d80f4829f04ec0a78451121110260ea8408854b0a943f58370917f319c6dd8c34915f319c54588af18e505a60b48c629177113c27584a491731b9c3768aef051a2d6a204c4092185136e6208f0e8967218c2598b4918c6136c6334863986e31ec2878c78830b3a9443181851d7922d66208f0a9167144c6ca48b189ea008c4588c0f164e351c60448b18b8217245fb45178df2145c26d8678915f18b405946099b3631da0f1c60903c62b02455c759113f227c66745218a42034a452d23d077d193632680d2867314a419c48a188f209d446e480b95da318c5f3880b186117f65338f08833337d40cc85fd03463af244fc51723f61be244dc183218522668ee84050fa11fae26280d28cef41843f544cb9a42139c13e84cb0f263d64210437f8cee229206cc0d91a7d05fe0bf837e90ff21fc544488d911a17f23b3cc55186e276463a41059f2204143b391dc8187030c066827491270f2c465884b1bae22ec6f0488d8702013a445ce371dba113477340339eba3892018c033006200023bfd0950835042e3d5877e80d3188c42b827d0b06115409d810b00d117962f28f0c911319d469148859f2648fa1d4c2f31669013e7b183a9009e3cf2440cf9102422bc461b80470a82043c8ee887d17d521fe0108a8490fb0fd4198450f8dce1a2c287435b8bae0d6a43dc88306b521c646188d91f7e307c5aa41db8aa221c4218861080a7130c0ed802c805f17cc7a9903b005e0a1402984310d9e18ac1a9918c81ff03fc66743a18eba16f466742558e8e095466740d781ae0e8243cc955124121de30b8f9e90eb131468b483390662e042de8b8489e71bfc27584f290e315448ae81ca8c07110c090860290df280c2dc8a0490db28ac2e18a3090d72fc42948c248d5f052c09c86ae90cb40ec2ff802e8e6f29dc7d98cfb13c21c42336c1e5060a21fa1c1c0d10cd9042e3a1810a810b0e0c04243b38e6e0eca025c5c3009508a61fb822882a70fcc0a9448f8aee123a22ec61908b90d1e014834689ab1d1c26a43a18e9a0e8238cc74d1e991a9e3c286a681ff1c6407f4047870241ea002c0470009218692a892890271864764480390063922369c8130b8616f456545178a2e0fec1f98abe8a2f2c541fa8aa083a7074c2dc85c71479074e51d85c11781056e0e984c9019e056c28b453b86de0b8a240c75910c10eb63c185570da50e167d988f114ed053e0a784810759042e1c2814f021614ea431cedd11963b320b0c3810eda0b541df83c304860582333c53b0ccd079e3b682d503cd21860038cce90b3093c86e48578e8615542a98068909f1184228814f03ca35a2424c2b306ea0baa2f2c5e51e0d04763cc878b0e8a044408e484787ee21161f883c914251be637c8abb07f62c4237cc3f307ea2a72131c6f904c5075e06081d69087292c2e08bec8ccf199c0138068907f178469088830aa2112c0b5845109910d7e2e8835e810b02146954143856a050a41ec2b9020d063e3d58271031d16262c48a8f07e62a9241dc5e91a1d20e655983fb160120d609691329067170c2dc8b90901b06ec08681b8900b116427e47e788c2013c2c047db83ca0cdc0a8802d08a2172a19bc5e90b0617a419b84708ce3121c33847cb98761f2a3b9cba50b862e1a375c5c30b7a306224ac4952499007600e82a7251d0f8e34983e287d343ec1f440c5818a18b48a5469795ae424233cc679153e0fd4589467987f60fcc55e46139cfe1f6a11fc3e5047e056c1d44117822e2da41f98afe8b53171c566458987f60fd457945878bd23482266d0bd100911e62d4833e86b3161c41a43358c5214b20b5c1d31a01054e1fd83f71549045e1f883f7162100fe0888152800f00fc003835908be44a408b816b0a3a1d643758589172a11ac19a8ba688d7117c2354117856e045a1acc3c906b21bac003803f0e8e117c894851d085e288453583f708f2282c5fa8a7d1a52178488481390f2e154c41744798dd6) (ReplayFast.packedGroup 6 0x254c52383a5056e0abc154829700b2042c3d587550cee022c0be804709aa013c0a683fd081a102c06981f3001e187c01187171a3a18a485380f10c8e146c00480fd09ea3dfc292875700422312011c17d008e016408587ab148e0e94027814d081610340698113001e0fbc0f983fd12a60adc26a82a901160abc33b8297024216d42eb81610046078c2a5803f09ea110c05e403f87fa12b4467871b1101008e00388aa801f05f402380590f56291c1d2804f029a102c20681f30216034c1fe8953056e1354154808b055e0ad414b875503e2003c25084830a36121433e8f7f0f1a00fc3ab802103c63692010c021029d003e02c8a47056e0abc38087ab074a05f4027814d0bae0584381800f08420024444400f948e0a5c15b817d00b21eac1d2804f029a0ff42eb81610552022c2da804703e2102c20681f30216034c157867712a60d9c16f8411094a1454011887f029e152c524800f1515022e045810482fb016452382a90115053e003875909b5053620d82d90779008e0bf8023180d008640180210f3d033606981f3090a12a205ec1e118362b54611831b178d022e30e884f10ae16c2035c5c71085016602c8f9080d318a43d24059948e016409b8069080a0a04204889b05b2459a034c059029a04dc4a98121148e0ad415b82af05520a5c3aa806902c217d405c806b000e1e7404583fd081a102c2a68c7d0a9605f405e861b0abe234c381870104163b7c48d8d1a817b02e40a7408b82c204dc15782a90726022c1848703079a3b7c779884b10ba3fa435c86b71d663b3c61c923c81170334168916680d7254c02c814d00d217d409b806b0e66068a035ca470242016409b814d00d205844a985f5017201ac20682af0552153420583fd056e135414b879d02fa022c52382b7055e01640b08953029a17d4206840b026e1e740be870102f231f41fe80b9074a0ad41548755072602f430d85a511220edc0c2417d889e13ac2508ad708fa1a1427a40bd9afe3e9c062406b826e0abc15483931de201ac1848f25019a459a035cedd00d6210442f86b91d62082c61c8b1d11160b640c2406ba10a206435b83cb1d9a0b6c0cc406980b204dc52383a5056a0aa43aa876f00d2102c03580bd0f3a06ac0f58c7d08fe10cc0598109094104ee3af8282817b291c15482b500b204dc034840b00d60abc20683fd0ede05344a983a502420adc14b85b5017a1e4c3c6861b0422108416c83c30276001c0a740bd8b6a291c15482b500b204dc034840b00d610341fe876f029a254c1d28121056e0a5c3aa80bd000e1e740d5847f18fa1b447fc814f06e2182c03d8629117612943d284930a1d053e78188bf123902f62da8a4705520ad402c813700d2102c03582af081a0ff43b7814d12a60e9409082b7052e31f409d83c305b6053c34f847f117602f20a7c75501bd04ee2da83fd0eaa167c2d085a3238a1c0c7ed9219017a3dec2758520817b13547d9808b8a96073c431406b890e1ec416a86df0d363d4438440698ede016409b8a47074a0efc16c82db08361e240598a470ede0e941df82d908361e2402c88a5042230e4157900704960b5479283c1056e0aa43aa85b50b3e168c0be869f086613ec4a98a47056e01640a681ef02420abc14b8069000e301c25988d680d31c0c77c8eb91dc638fc0458eee80b3254c52383a502420adc15782970eaa01640238105009e043c089814f02c217d405c806b07fa103403487990f261e3409d83c30eae1c0c11086190c9e195405e422189aa088400381e30a1e2fd48c2422189aa227c2a58767039f351c304413b85b20b6c2108f5906fe0d3a034ca47055e016408283a5009e011c0878113029e01ac20683fd12a602e42fa8161056e0a5c469865500d20f0c3ab83ec817b227c45a40698c9e291c16d806880d7254c05c85f502c2291c1de82d905b6106415080b10e0618340348007116901a644685fc80b3291c15a82a9027601648ee84050f3a215c2288069039e139c05e81ea80d3101452382af0552174444c82d90619016602c806900b23e6c09d814f02c2291c15a82af0552029c0d187350e621d5c03581cf07fa10342a6823f07720edc17c86170afe1c0c3278221000e0eea110c6170c9e1e4c3cc8f9b148e0adc157875507260884265842110a20dfc06a807b1162299c76888cb11263b5c74a92351d510be617c84e6839f04ec523879d08a2139c3c982a1083a0b643e4406b829e04ec02c8a47055e068c3ab82b71f3605840e780070f3a078c2288d2100d6193c62083fd1b5e41aa0e7c14f0276016452382af03461d5c39a8f9b02c20adc14b81cf081a08fc21b86170e06136c32788b4886f234c1f641cf9f3601aa0d1ca47074a1aec206817907860b6c84a80b385521d543ce86d1039d016609d814f02c2291c15b82af0b6a15f42f380b300b21d5c2bd864f086e001c62081e30e06068a2bdc45d0f3910de327843718821c0c7874437852e227a02cc14f148e0e9415a82af0d761034205817907860b6c3ce8059086e22ea059c5e70aea15ec2be85b50276053c0b08a47056a0adc1578297014e02cc3ab806b07fa103411f88d30c9e0fb40038c071882078c2a5906b0e92330c0448aec87db0ff414b83ec89b71de447e88c3199e1be466d867887db193c381889f077731040f18db920d5088616f84110441))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c27480ee80f3054c3be405980b216d418680590b6a0c04202800700f21a543b682d31d26133420882711f9e000c4188c6080f30c04202800f000e01e41b38375063f054c1dc4241882201f40dc83b505cd01e618084050f560c7c37e833f206a1a641208078863f003c02c85b506020d540aa8703080a001c7e784cd0006491c739430180b216d4186830106ea0164003800f060219fc1b38525077102363498da680b3135c046837500b1023604685d70bde003c130c0070eb2079c0a98cce811b003c003808d046f1014077c15306c5023602c80ef001e001c33f808d061e0c7a046c7ab071235447b68f79004e0ef42f18237110d01663a883230bde1a9c37e8677067e01648f6808d08164602046c7ab083e0234130867504e641e2353c00f0602101434dc153090112be17580e321a10c8e3d5869b0dfa19dc19f8343192212bc1918241054201e434c90348d37003c00383550d0b0b8c2668f79063d1a0e16e81b882b705ac6808d210862056a33cc26113ad16c62a886170b61132e2a8861709961ef233bc7ab2375199e2a886250432184407881ca8caf48642f3c7cf0bcd195613586211f0916a661085a88b131e141c484052456079c3998fcc83cf0e242028d511ef2079a264c65709920eaa18fc1551dba3b1471b8e6d063e491a298c7ab0c3a1a0c34385cf0a6115a60e8867282a716240a983f90ad109e61c582788c5742fc74982ad206a0042307c54f0baa1dbc0b8832a8c13102c20291808b5307742d445fd880a40d20d4c1a905c1179e1358fe48b731d643a38da4835306a420c45b190c2234a122c245039516b6132876484bb09744eb406b908601ac2dc8a4c84830d0c120842088c7118c229862a8b5316a41f883f723ae058c58345a980b6058c2d145a58c4a01e435790468b472bd41f98b5e80b7016c57e45a181122bf22cfcafb07f62ab223ac475155515fe554927116c1091e3d586810832091c32c41d1803e056a05ec2e703a202f22bdc07d05d6157e1b383b88a9b14842e1854b89b62aba292c5150b8e148629083f907ee2a52290caf707f62aa207fc12d01fd135626a8aa68a2f16d418645158a2a0fe41fb89fa8a2b28441fd89fc8a1f2a6c1fb8aae89b70fec26d44fb80760fe4919803a89b70fe457e44d788be17843cb44d587f60fe457a44cb9b92234a072c34b01c912ce3b586a680b31eac02c44a78b7e48fa012c025163a3f5c06784c90c1d129636a84a6886710cc143432d8eba0cb2250c4eb09f9124e2e18b2e87230e448a2445d89ae389221bc4f50982034a143c287177910562e491c68813171c52043ed940e17242d443eb9782046c5dc43bb920a1fcc8a143b98e8e23aa1d4c1f30d0d0e962228daa872746ac6144391872217242de8a18872328742e08b38870311145fe437f82c6296a032c06522850dc6615844518090d76313855f098632c46a68d7704162404755408b866204fc392808a82e707a40b991b8865f314c5e881ad18a90c6e3b0875f18950c3622f87968613313c61889b118dd0bee3c0872b0fda1f5c35587210d1615bc61a4137826e31e217ccc53186a16dc63942b7865e2c5a15ac5bf1f510abe39a8d68855330c42e28c6e84872d742838b56847f11843394221805a06ac08685ac84231a2467b41fd8ef223f444a88c323f626fc6288c0b236e30ca0f3c7d107d5078e4bd89c91345077e3ae875b1895073e3888d0d197d068e34586cc83331c442918870830b20542dc85c3179505fe63c8c0918ee38e4631417da2b64a5448e41619b7615c42228bfe829f436461b411f83be047a0a1c4a51b2a0baa09bcbe705e62d5a051c0a300c502ce23f85d70165028e05180c103d904ce34586cb131e1aa2089cc3707522f1a082c72b03c236743eb8f8e819b1ed425240bd895222cc17540b38a6a113c250408b97a223d459f40858d1600aa02fcc730c5e314a02cc7830f3500ae3a491a680471b9c5ad400f801e01f401185ef021609c433f835503720dcc1218765019a0d72011c00f00fa008c67e808500563544027cf6d1ef20ba2023cc750c5e315201fcb5d07f62bc2011c00f0be2050c67c8983148e3e647c88953052e0aa409984d500b200fc02381e700be013c2af81e3180e1dec3958c471e2e1f04011404f801e3e6467c8143148e0aa47c88133007e017c0f38953008e078c2f882971306013a02fc45d0059011e01f8059001e291c14b8cf912a63e644c185f10286001c0f3875909aa227c36983e90bf6199c1fd845d124a011a01fc00f1f3233e44a9803f03c617c402c898309aa050c3bd8f170cce22b4009cc47002500fe02c800f148e0a5c67c89531f32260c2f881e7000e1d6426a803e80b3003c7c88133148e0e0403e876f0bba1d94688841511c61dfc05940238f420ff401183670e2a22e42948c6e809f135439587d70ef61f546d6804701ee2f9c63b81ad18f1011e1c88f4f215226fc2228c32807f227c2fd86d307d20bec01f88270e461aa201fc6d307d21d642fd85170e3e488c48e8cfb1ac6031453885431c41008e20c82a103fa1fc4469400f801e3e42010c41b083a0dcc13080d2801f016408587ab0eaa291c15482af074a003c09b834d08721b0c135805f0bae1014206840b05b20b7c0bc80d303e60f0c23e8fbd0e62129445d86431a96402c90c8d74801f) (q (ReplayFast.packedGroup 6 0xc547ca890311f61f0478b836906ff25444a7873682370d8c1fc83f70a42046c549431d8dda01ac065831d087a003c3a3854d0efa239c796836722dd0c76007806b1f2a0d8c47e890311f6135c46188d90f823c5c18a803b063a33044bb8736819701ac001800701960dfc1d283f907b50e96309836286ff032c035877106fe0fe41f683c91402046c501437f8ee201ac06580070e8e0f241b1872b0b6a02e405b87c10a6203d41d2837e8197001c007806b0006032c5d2877314662de4558824f07763e52065c00f00d6001c20980cb06ab003c26b8375000e1d647ca8355120610141fa4413801e01ac003836301971d6443684970b92032a1fac0e3018e00ea1aac7470ef223f42bf91f9082d01ae035829384e201f42f781b90cfe0ed40c6c07d05cd01ae0038a470f56000c0358375197a042c2108df307fa1014205840d082614cc0c6829307920a4c187c3550b710a4e1498bad172628cc2e08fa685271d643d5874705120a4c33183f522ad0a4e3ac87ab0e8e0a24331803b0c521a3483484750b8249dc84688fd12061f0418742898e8e154c2fb84751f2a23f444a857f00da105a0c6c5330f5632f41ba85d70c8e120c33e85ab0f320ed423d9122822309cc144406b948e06341e4851500d6138c00187ab0e8e04445348a090ef61cac78b87c1099e2a0c3b691f70526290c26ec55d14e5133e8c1915b0a4618a43314111948e06341e4851500d6138c003874706c61dec39385b51e2e1f4c7c08827048227ec50c84cf0eda47dc0888a130aba286a267ca210d1611268ad858d0891090614f90370056110c39192010b9906362718a47031a079c0a9418d8006291c00384e3099e01ac120874709ba28441e58a2913fa212c044871f1fd20d8c48e85b5031a1afc16a8e291f8e389a0c6c18d146a34842218daa89bb291c00384e30e8e1e041b187e50b8206740cb8b73155647c457c406b89c6000c0038a4709ba0f2428a806b0a2f1e7c1b1406b948e001c00184e309ba0f245238515000e1d1c1b1806b18c221bc14f828d0a2e16161b38df289bb17dc26e855289af135c29045538bee0d8a271c003000e291c110815509c6192456785530792201c000810b0149154e5c38a330b8e0d8a271ca470442154c29085250a2a046c2714553948e08842eb84f7079214c400387470a2f1c9c41385168a6337cc24387b102020dcc853917c8a2f14c428b8a1513ce2952298ca1713ce297a28bc445074a40dc51044f7800e1d1c1b187810e4e1f9441384f7145228ac1d28ed5146a1a243d844f78b8e06740cb8af716e247c455444e387921352267ca33172617041b142e585aa1d3c6b98fd68443178430e87ab0ede131c27183a7195611440a88027021a0884267864705c913a657c83fb1555104e20986da87530ea488b44dd8a42192426bc11b09a90c3e1878416831b30748ad8a3482231d4c3c18d011a420144221818d0221016e8eb805a89a7173c43d41db8c2e076a030c55300c112e63b087dc895f153c40f418b83160f72249c6e90e31123e2dd84f683631d240d84463871612e2002c4510009114e30b84d31a01107e26d8192839708d40e543f593fa0fd45134417954e49c45af43c795fa2bd40258af6875b110c2e540d79186035a1d4c3f907e22aea1aac3f907e227fa196c3fd12e9032e5c280cb14610c7e461803b1f7e1a34187431da0ea058c5c2430f91b21612065c5c701950c0625684dc85a7058c570427996f611145c442419e7e42f40e08ea3014a19cc298411d94a62b142538bf881af111406b41078c921df2072c493169503760ae832c817b1dbc0ba855b0655023e06e808e80b308cc072402597f616f46014003801e016400186951e36041c81f876d1d2602f40ee80251f9e09e4229875109da047420b40a384ca1082012c7990f221e2c229876d0d2a1d446d086b509da123c08e804d0146105c1d6802505ae0f1a05ec76d04d60b4a001c0590006117c2d280590006003c00384d7061a16d405e42378c4a1eac13585e1075101e62a886731872234a001c05900061bf489482cb055a1824231862a800701e402c800f000e1dc43a38237081610142068fcf0e06000c1b3837904820106069865503e643843218656800708dc2028fcf00f2016400780070ee20bac3618041000623e405e423780b210e40ee800f00f208dc1878367000e1dc43a38703048302f447c87131dc63b1c473831d0ef908de21c81dd05d60a8407180770ca6057c9308347021a08f482140bd8e8e3e542d48fc480f30164003826500fa3cb41b38a770b6a09044068da10f22057a02cc00f0ee2016405e840500f21a5478d845f1d26054c240831f095d01e605e8405001e001c03c845f061a44a41804079817a101400780070e8e08dc1b3837500f24352180c5b501dd08de02c800f000e1c0c11b8f2d02aa0d5211bc0bd001e001c11b86fd0c120cfa05ec0bd0a2e0c0405e845f001e001c3a38f9511fa44a42c48078860302f42f4830c817b01643b883010b6a107c05e84af906202e220fc30100b2003c003831f02aa1c0c1aacec71ce6065c1cf886c863f003c003807d1e5a0b9c42483671ef2354418f43018602003c003835506ea03bc89081e686ab12bc17580e323821a12191c03b07f22b940b18ac6817b01f405e92508603003c003807d1092) (ReplayFast.packedGroup 6 0x440c2f488a308c2114439f87430aaa15b412c82cd052a0b843368d8b0281038622c858701c10c8e3a483230e4d0cde02c81c785620a9c0e3833383ca0cda0e3c3750f321e4c1508fa5080a40d423c40e18dfe188c22c807d0bd2142c2738061026a1cfc3a187af04b20b3417083331eed02062f0800f08b20a3c04080e10ed212420a0c5e90282071a203c285057d0bd615382b105ea09621c9c6eb07250fd6030856c87df1d647ca8ccf0f8623f41cd872112e10f9e393923100550f7e7ca89030f821f8447e88c30eb21a2c4df86e323063e9c36686cb2126412421241999f2a0e1447e89030f221f040cc41eda33207b2049c07b01250f6e31384f12441028e1ba80a2874b034c27590f686f31cc4672413d827a4582049c09306f214da1bfc86d0b8e17245c240b78ee2125c05b4335882a10245e1432587e21df2180c9050fe6240c3e088fd104643a42818629064a0c041d5406d97222e140368b76864319542f381ec8423084471042038f0e1ffc3fa877d123a070c360818707be3c74101823307fe036217fcf9511fa054c93e40218f56042c1f78407004102a63ac8f9523f623f448188fb11b21f0478b8cc1244629dc7c1873701520bfa18ec5350c3e116433185e1221217343438605200e13d2171c59f07f2167c1fb8a9885a718bc874404b974e012c5c4428d901a42d211cc2cd1f41062e0c584c684230e5c015406f89763e5201bc03700dd06a62a78fcd0422139a0b6c91d11ce08e48c140e580221ec2065c3c914a50166003805880d728cc2e48ba480b301640078003019601ac0728b7907f22b12035c00300d6003c02c81070c92172421e8a3307f22822083cae107f22e92072c059001e000c0658649062a01ac7ca890311f61f0478b80e51312261c39b40e587f20b4a065c00300b203940358c010eb2032c66783a10b922fe41bf8a5281cb03943ac806b0006016466783690b6a14c413140e58eb201ac00180590196003c3a38107062a333c3bd877d1e2e239c0d4828d074203944e789cb02da312a083c75900d6000c02c80cb001e1d1c0838ccf11ce247414681a90b7a14a48c1837f189506a60078759199e0a342da8c6b1b0e456c1dc83fd0c520d9c0d49267059a0d5c3e5428d88ee172454185292305063657f83c9143d016618e877700b1039603e84e524de01241d2405981ca0dd4796831d00b217240c687590e8e0a3450083f91b5a19744f9428d863a01642e4818d051a0fe42948a0d073618ea02cc05901ca0b3e1ba8df280b30634035819307f203941ba83150eb2032c3a3823100fa0b84160805918061a2c366877d1199016618a823102f6064c1fc83750e8e1dec78b805913ba0b341ab8c590c1e48ec622429186ea470c17582e301c63244280833c8463064c1fc87470ef61df41e48f1711ce29f449e893902d90636072837500d60c740c68f2d0b6a003c2988d54831b0c7406580e5031a17241ba800f04623cb45144231863a032c072818d0b92003c1ba87590b6a0a4403e8529046200ec3468a4f129a3dd419a8b9e852314a47ba86290c5a114c517418d8006003c0358375031a11cc6f9800f1e5a1e142da87531aaa153c6a8921b080a1dbc148869f03ee0a842288580831b003c4c2898106ea0c543a3877b0efa3c5c473816d1be62e9a0b6d1831b0e456c4f083b881cb0c742da80cb0ea6003c035818d01ca054c20f83f907ee17242de8a9713f62a4c294854f00fa0c840b682cf153e1dac73b88df08d90b3e0559257088618b46908a9881cb0634035831d01960f2407285bd059e0f6c1b485bd0e8e1dec0128f17053e2c6c5918fc11a0d00963a3872700563e04391868b0746138401243db863a16d43a38a15149a1c9c14f8531104e26fc52a437f8a9e1dbc1ee817103160c8423f84af0d8d0b3e072828d8e8e0a2e3be88e702c503960c6831d0b6a032c035828d163e039414f828b17ee255c1b48c028517066c68383dd02e218a4237851b1f460a2c06987a918050a360358193031a0f243a38727104e0b3c146805906d22d3202cc7470efa239c3c087e50ef63c5c8c186510926361c8ad83b909b20164102428d853e0f6c14642cf87921d1c50e829f19b60a342c28a7c831b01ac18e85b501961d4c007837f02a6107c26a85c90b7a14a428a84e900fa153c0b683211e5a0d9c28188e51e2e0f9c41c818d0dae0b3c46f84b287cf02ac93184431a42167a1bfc00f06fe17241f3857b14510f9e1bf87470efa239c1dd850307b70d9c79643bb8b92003c1bb8a1086ff003c0358afd06ef488c01d431f833a065c102431d8dda0c740358f95120623ec3e08f17063e0fe41fb819306ee0dfa18fcf9511f63c5c48187c1063a003c18f84d512ee25e418a8736863f3e5448187c111fa003c18f431d8dda0d8a08dc29f087d03961e48a508197001c08d80cb001e01ac001831d0b6a0fa403e8e850eca01241d2864901c90e961ba82e122460cf42f680e307ce4772072c003063a046c03580e501961dc403e800f0ee60fa42da87470f0e1cac3fa87c10eca14c41258adf0776170c1d28c00877721ac8c143a58b8644d4570431d8236032c007800306c610f4324411b8dda046c1ba831c8237046c007806b074a14842e1841e874b157c18e436985aa063218ecf2d0195046e18e806b001e046c1b183f90326))) (q (ReplayFast.packedGroup 6 0x4522025c333016e0d02014c375005201b42f9825d002a0c54003833305d6012c312807f0f22038c21085fd067a025c17e80050b9501fe19f8343012e07940028e79041e082c20c91dd206901b61ba802900b21bfc1a1809b067e005419983eb00da01fc076406d8c4607943ed845920c6043c8ee831280530dd4036825d002a001c3b886a1054e0ac40148627013a3d4c05092270e0609a405d85fd197a1e243c787e902ae219412c821b0186127c1b784ea81871564432876f0706034c47681eb089e494c3038c84817702e42fa8f0c81430ac4153825d07ea027431386ff012b116481d84a1093e0dba014c01500da097418a80070d42012c3a9862500521e2c3c880e308420ff420280950ede153c2e88cab09ce081c0ed832b076210ca04ac62505620a9c04a845101d601e42da8412805301b40038315002a012c15882a7005201262e880ea8053001c00a806d062a012c04a82b1054e079412e829700521064202840b01d616d47ca845111fa230c35486890092034c81a8cba809311f422084c5082900a612e802902f218943a9826901420ef416880d309fe012204ac62505620a9c12c856d0272078a024c25d000e00a40bc83bd05b601242288e78809309a402482070cce1efc3278eeb1dea38ec6fb8ea7195e0d2c433406d86ea0054153806d0dfe02ec0aa80ed012a275c20c8421080a102c3c980c301e6034a061c2b11fde07a4061825909da03ee2ad84de818712fc22784f2812b1bfc15882a7030a32f415087890f1e030c04a80fb09fa13e421886cf02ea1b1a061cf5901861dbc79781f907821b1c1de847f076506161538405081a03cc13a40ed802a10f205dc06d122e01b400a82b1054e02ec20c840501da03ce81a8d5c81db106420583fd13ae00540f280070c461bfc14784590b6a0e9420940bb85620a9c0f286230dfe030c7ac80b10e1602ec04a80fb100902ee00386d90c1a1efc78740a198fa2242036c01505620a9c18a80070d4201b4025878b0f221e543cc80e30842103413a80f303ca0ba41db83af0e8a0a1c0fb84350b9501b600a8315000e0284025c06d0b16012a050c01505620a9c00381e501761dbc050841908420ff463e879301da23043eb8f1712063e542da877503d618a43d140ed8ea60ac414b86a9075a1a246e540a185620284061876f0ea60ac415386a1068207240c283892436101408a81f705421b442e540bb802a0a5c18a80070eb202ec20c83fd01da3e5448188ff0f8247ec19140ed9aaa0f24118897b0fdd02ee15880bb014303b405040bb81760a9c0c2834081773d640618007080a477415080bb0db203ec15882a70fb60d3c08781e38b6a472c1d6418581860c4a00ac6f10029028e0039240802b0dd48af8014804b22543a48727082e07ea00ac37513ba01f4796836f03c600543b781710bba49bc1928fa30b3a061200ac3751e5a078c14b807d05d20dbc003848b13ba00940fe80a304ca25d404e878f1a9e0edc1d7880f026200520fec6ff0eb2001c0fe877911fa333c20b842483fb0e64369402586ea078c0fe8265004a25d20f1c14101c20cda059c76f052e02cc27681e286670b3482e42d7821a086a0d2c459066612ac16b81a487db1db416a827f115a09641b4436f85a20dbc17441a584fa06942c043eb85a214ea11dcd0707ba146c2ea860f216e08ec74c82db0ec9050668a8140875b0a5c15382b1075a1ab21a8c45104b109e6069866f12f9061640d80d281af061436985a7072502de8fb9035015502b690c835d005902ae16a876d08321d3c6b991da8097003c0558f9511fa012c1f68d3107be09e2025c8c3009502ae0078775016e0dfc07a83c90d160fac49c8a5b127a111406b80ab119a239c48e86cd22de456c6c3835101590fae07a87490d4214a40b68dad11860e6c3f5432580fa17742d6406d801e1dc405c8f9511f63c5c48187c111fa2254461832500da058c1878b7a864b1dc405c804b87920d8c1cd839d137e0fbc52f402587fa003c003802510663e9c0258b7a804b10141fe8007004a1d643bc88fb1e2e23f44618749199e0c941cd83eb21723322012c40500fa001c2da818503720fc462682e1052e009212ac8cd123a112203fc0f10b16095403f40f186ea1bfc08587ab0bae03c203fc00f06fe001c7ca88fb1e2e240c3e083df001e0c54003807f13161cda1f6c3df171109561ba86ff000e0fb42da825502161eac078c61f0a6a32f4210867d0b36102c32380f087db1d247ca88fd11fe105c393425587921dc43a483ed01ea0fe43be825502da296a21ec759000e1dc405c8779120a1fcc47e88d9112a0d8c20b842503f60a5c19f82ed21b200ea20bc39b082d07ee5d38b9517122acc31781fb1361109600391fb0075105e44a88c3137e1aa493e872107f20e742b58ad08733003c41983f9000e1d2439580c7072509563ad868b07f21944015839704a903c607883991cc90c3e4ef83de8513175c06986c50c8e120c0f5917d0e86037a0fec00f000e07f437887ab197a0ff4202828907920c3a0fec75900b20a5c0038771082e02e40fe44178eb2016414b800f000e00940fe86d307f220ca012c00f087e20cc012802b1e9e1a2c2228c270742305a20ac3fd08271efc6bf42958e6a1ccc273829508860bb48ca4409804e0e2c16691a881d71f64075414180fa) (q (ReplayFast.packedGroup 6 0x5400487710c4a01b42da80af0722153c27380f30886005400480070b1203ba057c06d002a002405785b50c4a001c6aa854f09ce110c2c480da815f16d400383f7053e3194301809a80db028400a8009000e01b47ca88fb1e2e02bc57e926315f502be1b181dd108901b600481dd002a0284076806d000e3e5447d8f1711fa00241b1895900b6498c5b2406d800e3e5447d889d11fa230c3ac83c9053e245c03689bf0f7e1cd439d873f0e8635fc76583fd05aa02bc53540ed8142002400381091f2a240c48287c10fe6043c57e8afb01da2bd2087c0150012001c1e48a1d02c62852084c00903ba02840038009008a3e541b1890500b60fcc2d187f316ca03b631690e88143154430b80a10b6a1804680801500121a84076805180a2009c15f888300b1040e16a91e881db02842da8d21088600540048007078a03b407780f39422172457e40ef879221142838a2281db0f1405085b51a42110c00a8009000e319406dc03b1f7e23043ea80db0b921c1c5b340db877628c206bcc650075028600a8009000e02842c480ee8143028430b80150012001c06b80db0792030a06dc1991445035e0038f9511fa154430b806d0187066401d40a1802a002400386a10142016414b83e124121d5c15f802702a21b2433940a18c2e1e0c00a8009000e0f147ca88fd11860d8c02d80a11a3217442288083035102867ca89050fe602844228af905a62bd2050c3f70602168a03fcd010ce61184228849d00e714340164015801e01cc00a836104e21eac06b80a10b6a01fc30f842100b20b7c061407f84e21eac340872f0a2201fc0b8819b0eca04240b340d780e600541b082710f56185405085b50d021cbc32186450dca45a420583070212031602c80c3851a1232050c015001201cc3d582710bc61a6a03fc271048e19642d9816f0d05009614f809a802b01cc0048015004a16d4061807f0ede05c40cd8fa324de139403e825f065602f4069859d02b2120c02c84eb094501fe06185b500fe01f405091dc818716d400380a90bf620cc211839281531dbc0b8819b0ac63e8c325864c80ff001c2fd8833053e035a012c01500e6001c004802504de03ba012c0071f2a24143f988fb1e2e23f446c88ff001203bc8fb8389004a174c27d8362802b01cc00486a1002a01fc2da80a9018610148ee917501420ef416682db0f660162061c6a100120054039807f01521dd43a48153018a030c2c789f2818b1df448e80c503262d04587855d167103161248cfa818716d40038749053e3d3c04d802b0886048424986890e4213bc2c087350e861e4c7d280c5032601f40db80c318b22f7c2ae8c44818b16d427787430e6a16f403e81b701862f3c0628c3d0d822b6a061c2d510aa20ec21486dc815316d435080a91aa2028c28480588153340409a85510c2e180469085b102d616cc16685fe814345d40dc8183036d01fe3508009002a01cc003807f0142001c7ca88fd115202a48ee81bd008a0d8c1fc841f05c6433c54b40a9800e0bfa03fc0071f2a23f446c86a100120054039807f0d3635441768f830075028e904840680ff154430b80071f2a23ec78b88fd001201fc34d83d123ee02a45ac8b4f13be2cf204dc74907cd01ce10a84b104ca002404d85b501461dbc0b88029033616b40da8fa300e6059c09881ab081a00b4152832a814716d413280070e9217ec419807d07ee0a7c0dd812107cd026e19280071f2a23f4454889511860994258817b00120d8c04d80a30186036c2c783c715f6189c0fa40db87360e747da40c3965229c42ef8b2b0a9202ee1c48cd88147001c02280a18b1e3c6204dc00706c63e5447d889d11fa1d640f78009078a016c04b85df1a62111c04d83cb15f221344ce862f04ae040c097409b87e20e744ce8b0a812f01141bb404b874e38c40a88027057e012a03fc8c30452483c81b406d918608a43a59036808b0fdc08d4029871608e200ac9171e9617c43b78007031601641f0823a8013003c01487ab002a001c1ba810b066632f436183fd00121bfc02c91d90bfa0a5c022815500da1d6476d8ad280db397c72d8001089a210483e90850d6e395c16d83b51b9a392c0c089a0808b001c01487ab197a0ff400486ff06ea1b0c7d985b500b20ac414b840d08160ccc0f28201088607cc3568663118218a448c400980521eac65e840d08160dd436183330216034c004876d05aa17f4242847901fa1b8430f838f0e5a32e2004c02906ea1b0c00a8007008a05543d58cbd07fa0ccc08585fd0e060cfc23c8009052e187c65c8ce712f60712022c3750f5610843618cbd06661d4c30e82bb0bfa0de42458be5067e011416d806c80530dd4014404b922e0162014c04b04ba00a43b68015066644446f982d523ee011403f87910f321bfc071833b039a102c06988ad1ea213b41a383c3047a0b5a03fc0971be6444402282d5062a01fc16a86bf000e1dc405580b90bea36cc6d88ee71d9a0d24164908510820db418580db1d7a38dc1098890812f37cc8888333000b1894456800505e9012e0148df32222011416a804b00ff121c080867100f6216c10e8d24809700a400a804b0ee202ac05c80a2809700a400a911100961e440718421081a3a42025cdf32222011416a83330eda0794036804b0ce2121c2e88175058901b60f28c910c46463c22c85cb071a) (ReplayFast.packedGroup 6 0x30e1fb839d16a2341459f40af92a601f40078009007e02141ba80af010a2eac01b8b9916de12e41968594815f0e6c1f8839517d22f442a081b0814716545b783f9158102165c683f1178d00fe01f8b0507e62dba01fc3f707e22c5a015cc35171a021459a4027801a029c350809f12a6002400780af004e2eac6248c730dce15043b1803e804f003c4a9802700fa003c004874901460dd4004817b079e206440b874901861b9c3a4877b0fa61a2c015829705c20b0462386cc818705ec62982f900be150425c91b30ff2223c073822504a502be0048749186a306c91c8c2a814f01f4007819b064a49bc27285dd04be09b405480bd01a6056424191870536128a013c009004e2eac5a88c73010b1b9c14f8084804f02843a480a7004e48e45cc40278d161b9c3a487270056225c01340a78e92314c02f8b2481472e6491c8bb4814330d460d8b8d18562cd434586e713be0a7c83286a8813f01f4007876d05aa0fb488883690b660dcc37284850cf603f425b80cc812f099409e40759ffe1662038c74923e900fe3458210804f0a7c1cf8026807300ac1cf8330806f2eac88a8b8c805303dc2948b7480431d2439587270fae225c3308020804f26c459f4021986a46245da400d86c2003200cc61700410036050800902f60f3c3db87cd096200340708375026a051404f817b07da1c0c03e8029003231043278eed00e237e200cc5e906ae056c1828d50801b0284004817b079e1edc3e6800d013e05ec00c8703122e01f428484591882193c77e80371bf10066311814505aa16cc00c840b09d617a40d2401985aa21543a78e430e7a069c04b827c801b12c40508145014e04d4090809f001205ec1e787b70f9a0034381807d00520064620864f015d00662f4809f0d42003c30b835702b6009c1c582cd1aa2479401f835901461b9c14a400d826a051404f876d05aa47dc03a86d70b66132c620864f00fa0da445691110072006436e800d1075028604f800902f60f3c3db87cd01420dd40bd83ed0bd201f493787031a02193c6208df91dda1c1473840a18a16027c004817b079e1edc3e684b10bd201f49378d01037606dc3278c410382028438180af9bf2268471e40a1a2220dcc20883d7090a216a039c45100e5027e2f58f9a805300a41ee847f0059026e3a48f4f1b560e7c5da4097828a1d4c22a857709da11a4081407580520f74244847080df141c35080d7048501163a4872b0fae26fc04d8bb4804f1d243938f810e561f5c03e800f06ae161c166844305ce0a5c35587230d160e8c5da40158e9200546d58b5a804315444694017973245ac5d140158e9231946d58bb48013003c0108009004e005402285b5069a14943a4806f002e0f240ce81970b8e2bdc5548b830f02061c3f28b61244a1f7a00bc045004216d41a68027002a01bc00485250f561d2400b83cb13fa28bc51585f71096150c27b885d0c3e14d415e867d0b3609cc314864701a641a402b86c1068a08ac2014017808a00842da834d004e005403780090a4a1dd400387490f021c9c3f680171436491c50b8543013615bc1cb86a3106d005e3a4872b0fae005c003829f18ca026c01589bf0ace1a243d88a5e80df00842da8027008a005401e85f70792009c0108015008a16d401e85f700120d342928016807b18541a687ab0ede19048bd85570e3a1a046f4844b190e07e416891a4802f1d2439587d70b6a001c3b88c6110de0a7c632809b005626fc01e856702461a3c3488803126624bc00b886905aa20842688089099a0b1c7144021804e00540048007012e008405783c900ea162c1b1852105c6054c1ef806f23ee071203ac0071f2a0d8c27482e302a60e2403a4021812e009c0228009000e02842ab809f07920d8c0a9802106a9028604b80150012098204fc097002a002400380ae812f01143d58009000e09ac3618439039a178c1b983fd081a034c025832100db0c1c04b404b8c8607cc8704027802a0114004806d0b6a0d3435087ab063a012c2da861d00b21f9c15f8027081205441574051869a18742a88d010c02014204bc09f1afd01b602287ab000e0e12022c00f00da00540048771008a0dfc47c83f7053e1dc405c8007013600ac24986890f6203d2022c0150012001c02280db01de3e541b188fb02a63c5c8fb830f107101160048007008a025c0508b9b1f2a0d8c02d838923ee01d41ef8ba6814301b402280970012005405080071f2a23f444a89050fe60d8c06183f303ba03b2061caf701862bea076cb6116ca030e6de80bb832234da050c007145628bc0508f950a8618b405d4097808a186c003806d0012025c06183c68143284451383f306c5011603680150012001c1e480a1008a285c50d8363073a01ba050c0150012001c1e28045108a0d8a036c0a1002a00243a4806d01da1dd40798d550212152c5578a310f021f9448b831f0b422dda084c7490b9214540848a2e81e703b43ba806d014200540048749079214540798a1b143a042631689f281e70f242da8753000e0a7c632809b0056110c09084930d1213bc66f87350e761d0c1b280f305aa29f2079c2d50fed03b603680a1002a002400380db015e03bc0768afb151e1d64316824f1ee103be2a5836281db01b40038009002a036c7ca836311f6054c1fd8f1723ee0c3c55940db879202be28a836280db)))) (q (q (ReplayFast.packedGroup 6 0x1c605c804d82021ca41c780ce804f0b5400780271ada2b9c173402b8e921df448e8727105a209c015804d1dca1a2c3af8d8700e602841cf807080e726fc03981a2809b00ac3a487271f021e043f68143136201343a4877d123a1c9c4168045002a3044351875f0d96361c4d381a3122a4124849406984f62922033cb8d178e1bbc59a402980260034004806700520dd4034876d05aa22b48888df3192201dc12c84ed1ae6040c08d8f4111b901a6004800d0026019c014800f12a6049c0318297052100a60148f3523ee1a84007812702aa1d243be87810ef622dc3f687d500d2022c79a91f70eda1a846708ce3019e10241888e59022604fc1c081e080d3003c09382d50b6a17d43d881010e7e004412d8fe3016a321c25a806902c2044c7c14029801e254c093802880cf004c007800d02aa00243a48953024e02ec18a83750dfe1e043fd80c70182444403380d501721ec424380770311035616a86bf19c2338c72a8e5d06920b2441290850f6e21041e7836d0616068406a8e4d02ba214c448874e818f1d243be891d0e561bfc007812702aa1c0c0798e6f118e1b9c8ad8dad018e197463a40f38e06003c0aa81270b6a39cc03cc0791e2902ee009800d001202ec0078953024e05543a486a10033030400c808b81721ec43948739019d006606091f70eda338467180cf0812006418886191cb203dc08983fd0115033e456876d001e1ec408084870a621cfc3a0869d24da12dc1bd84a481830b542fa88ad0f620404243869d0022096c641905502ea10a47a880771aad02ee006800f0012254c09381550e921c0c393877d104e20b448e80bb1cde231c47c86e719b6361c345875f0d9a0a7c18c40bb801200344a98703001e055409385b5005601e4739409b9ae24032041c749118e19848ad83710cba1b9c6d6407f8e921df448e87810fda00840b0909f06e248dc61140298e921c9c413806318221b9c330802906e100e677286e71dca1a2c3a487810fe6026c2b3856500722eac51c80bb17450136026807981421d243938f810f021fb401086a522e101ce1cf8318805300a46d640638e92011417d8f15088a3d7a026c6e7118d00663278c411cd5004e4a9800d00121d2400984051aa247dc2c482ed06ea0a843be8937123a31d463d881d0ca243cc62a4013801a002400c804d00c6004c48b804c80d331d454691471f522bc2009c00d00121d243c0877d0fe6247400985510cbe204c2568fdf18ea2a3462a8047056a2bc2031c04d122e006e3b68623001e102422c801b0fb6009c2e5404d809a018c3a4877d123a004c03480438ba2153c3b780730182033c0bb853d0b5e11fc02186c680e717442a7800f016202f43e38cc480c703b43a4877d123a0b543b6804d1882018c206910d0445018e3b6840900c60dd488880b700f62282031c6a1005a4294058402d915a1db420482d5001e006c0f2802d057e009c1738583093a12f2026c00f0ad2076c643812f03a2056c3a4877d0ba2114424e891d00e613247ac8c89150220745374019801200343a486250efa247400c804d00c6245c0094063922e197c07a8078809b013448b876d0c4a10240308063232e11644568e79004e00b2026c7530f061544151891708b203ca00cc0090e921df448e800d009a01fc09c801880ff004c3b7854f0ba204f4075838b059a0efc034c3fd1e0500663a4877d123a18943a98347021200643b785d11a3203ac228838b059a15e41df859107fa01a200cc109003203d40418375021e01fc61c820b11ba046a03fc67306a201fa08dc34106860a142fe410f877a038c20c90bf04120d02041c0f500321a843a4808307fa311c6d240838aa2003c1de9261059a0afc016807f08a230e420c88750dc901363b682d5009a103404183be809b003408780ed05aa1db43128409115a020c00d81030ada0794026805506ea235473c410f8c4a03b416a811b021e03da0a1cbab16a20a7c2cb411f96a228941278aa281631e4c0a282a080e71034067855105ee03d41de80b113ae059c6ca82d9028612a4230857d09da047c03940b18162072a0a2cc8b0839020e4568082827b052c2308e78809b189411e817900aa15540268e78827309741ba81d6826b175c01e412f85aa47a41f2874e8247190c260814880971eac025411b85aa2d0c39f825b163a234a087d0550a3e1464305835302f2059207bc2d50eda1d3c1728e43163a183204cc00f01ed024e00684570f56134c41f8405197a079a031c5550ae615d42e5809900c501e622c89170aa20f1407982cd077a102c20684eb11a601e41058093086d012e36187c506e6012c372410d829648242c986728213052c11f40f78b9e0d3411040f5963a091400c40f38ce6154430b9197027200b4261835d075618446d183db120213d2077c27b07fe100414f896c80c301842b6846702961602076c2d50f6204041af80b50021006e16a876d003601dc23091a905ce1d0c9034027871a0434081400d801a009c138800f01cf085403e85ef01b70a4c14681ba81af185432191d10a4d02be2b791cd0a8247fa050c6e71769009e006800f00121a840138953013e029c05784051aa20bb4050837512ea038c0668bab17322ed401d881d0dce21e2066c39b07f22bc457786e708b902868ee81bd001242bc05080c317322adc29c83c51745) (q (ReplayFast.packedGroup 6 0x40c1df882f071e046448640378eda119416a869524a20e3c1b2402580c6254c0128b99079a1d84317884b200a207448e891f008e2254415807d00de2e3401b89b10a8201d425c4047973228e42df862f160a247449188d90fe643a45bf845b21361a240f3803b21ae1bd2012c06312a6019c012876d06d222b416a827f105d0096037807d0e9a00940238d511ef2013c15582e6808f1df4395891d0fc6311c4f9881d00be011c59f81ad17a101be2f4842f061a3eac456883d0d2a0aac3dd40678e9a079c01f851d0e561f8c3be891d03ce20741978b3e80c7254c0049011176200245ab83f7189e019c04f806280cf00245ab83f7189e18bc54385bf1e3e30240098aed0c4e019c034d0db1861019e0048c4f005a018e91c8c7680a7008c5bc404d87922ac2019c13718f21a4c678403194fa0f245d3402b8fc606b2013c75d0eb63112012c3f701862cd2011c0cb181100863178665124e456a00cc23d00aa085a00bc0a3004d004e1fc8d38801b1d0c1c5838d0c02160c07581508013004c0078009001a1eac4a9801506ea32f4361840501450056857803f080a10e49168ab6801b004c0078009002a0dd44a98023175600ec00683fd0816005c6f988ad06660964202803b01460c4c7a98b7f068e293c5d140178032005c37f852916fd00360078009001a0dd4071802100332ed405092950032233448e82c30632361a011c013002a254c1ba800d001e00241cd83f1073a008c1fe84050816028c5f08a4917d625ec5f491111be60ccc0028313010a3d4c2e290b1177d008e1fc839d07e20e6c4a98375062a0034004841900460e246a891dd23ee0bb411a8703019a07641038209110e39847318e5300020d2c16d88730062373a011c37501c62f845f5801917d2008616a80e501550066373875f02fa18ec01981330c5e18b4294842a802f2ed4050813a802b004c4a9800d001e0024857803f071210148ee91f7037a00545d58ab7160a2ed405081d9078a07544438ba30582229c4d188e51e5500568ee81bd00120fdc1cd8b5115462d6c1e28cdb1692229c460401380261eac00780090e92254c00a826b0d8610e431085e31b3e0d9c1fe877b0f0e41cc3ea87fd002e048464b8217010e06f4045839f13b60ada00bc7ab04d6178c6cf8749001e1dec3ea808b0f5609ac2f18d9f0e921b0c3bd90730e4e3e043c087ed069a16d41b987c5002e2c5c14f9171046e2f1a00bc7ab0f8a1b0c1b981cd01a610e41fe834d0b6a09ac6cf89db04f606f414f80d71692115c6dd8b34802b254c00987ab001a003c0048749002a32f41fe84050032049c04c877d0ef6024c48e90730042008c5b7801703862e8a011c125149229e40e189da8043492c56e40198012004c4a980150f560dd433c810b04f213fc65e84051b3e092c1fe865b001e1d243c087270efa1dec3f28f81123a41cc0108019079a2adc3d0884b030e07fc0df87610c7e1e92010cbeb15821c6c0ff87a5095a06f42fc852717b500661ba827b11ee0a5c176833d010e08146f98d8715dd00564a9800d001e00243a480450ef61f54039808b002a04945608af10e0e2a8a00ac009001e00344a986a1002601143a487271f02005403387ab003200ac0aa87810fda008416a8023053e45c42da804c80472c5c13d82970bae14c2010c009001a004c02289530e921dec3ea80730e4e3e04007870300f2008c0cf829f1b9e09ec729806300ee02cc5f440198e921c9c7c080670f021f9432d801900de0094222844715462d745938dad057a3f7c125808f040900564a98009001a004c3a4800f008a1dec3ea809901260084029861d001e1a840168014804b1d243bd87d5004a014e01d870716dd00860108b48808b47943b781e680571d243938f810f021fb401380af0d4a09ec5248ac1091e2f4200cc019004a009a014c76f0bae00f4064402794722adc2478b988033236c00c40158e921c9c7c0801500460a7c13d86e717d100563a48727104e3e042f080150482110c0108d21169100865518b170aba2cfa00cc13f045d004e0148013001a003c004874900320dd412e89530e4e209c01091f7059e0a5c013802b008a065c2b38d7b151901163a48727104e3e3c090800f020a480c2218039201a04ac52b40398c4e02740a38c8500a6086c06881ec80571d243bd87d50e4e209c3c087f314c630ac5c68c370322065c094868d1af61bcc3358d37084d009e14b87490e4e3e040078597004e00ac01c85c500d2443a01cc7490e4e3e043c087ed001e07846dd9171088640340298ba280572e3413d8bc68043002401489530e921df448e8727104e00641ba8013001a003c0228021088600e401584051aa2477418183c50832081c0a3807e8073110c007812100e23b9401c809b00a7186c7a9809d0be63214142821b0562014a038cb8d1ae230d2022c8c70106065466d402b8e921c9c7c0877d11ce2474038800f004201e42228045052e17cc84f900d136a26cc0158bbe80e3003c3a48b8d138227145e38f15186a00ae6d6915b0e2603bc6c340198052004c006800f00121d240ee89530ef61f54015801900e201cc095808b80762dbc3838b0480e72a345248707144901c60898f83186d006616a81dd0d421d243938f810f021fb40078067003201cc2da807080e715c48068445240a45c200cc0270031) (ReplayFast.packedGroup 6 0x7e008801500b2002c00c87ab000e1dc43a3803102a6007c00bc0170eb2333c39588db03a6200c0158a60803f002c008801508d6006602c8ffd0f56001c004864906c60064110803b02aa2b3c2e38807000100663a3800901f200c440485c109ba282200ac00b0032012c00f8015001600640258027003f006400581350012192400880f9006e00ec567879f0a82007c194804c806f004400c800b005b1784028401980161eac00c88bd0032002c013800b002a006600c801100161eac00380090eb200b4135834d0bc616d408b8cce805b00243ac8561000e1d1c32d8649159e00b41b180f90b8e1dbc519893f1286282453980c90a86290c1be82028033002c30f87ab0022001c01e87510df606bc020826b0d8600dc3e28d4b00320de439e83c305ba122a020c00b007a005401e8027001500f6008800b0f56001c004803b007a0d3436184390f8a16d41b983fd00d900f6004802d013203e201dc7ad170d00b600486490f56001c2c5831d0a2d00a61c680fa803f04fc53440158bae0e1a008c00b0f5600442c585d9002a00dc01685d708d600a4418803d227a10ec3818499024e0554737803b099a000400f8aef15922004578401f808202245df81c3003d0106512822d033a061a01dcc6918ce2d240468bda805b002c00880370bb2005432d800920222ec4576802d1862175c014803d17ce318c0e18543025a2d5c4f689f100ae21f4668911d030e18dc31c82ef033a036201bc7ab04d61b0c0e687c50bc60dcc372804b0c8e0c8418390e0805b0d8404c40279ece00b200fcb7f177e30345938c0f06fa0f8a008c00b004e11ac008827101cd004623587ab002e00443618439039a22f43e281e706e6010200bc751006d00460168953002a0114623812702aa44f439580111b4a1f8c1fe8111014a000401d8017003e436c59f808915b9007e00f8a248077013c61a4031a3ba101458e814c805b14d404886fb08b61a5c79d40278016009c13882150bde01f41b080da804f254c0048c4f176240440058015150e436c3bd8c311e2e18742f0802d08ae31dc8ad86290c6a00962298c62803f295c0aa8127014a176c507401196fe2fcc52b90db17f9002e005805f0076002c3b791e50022009c0128047000e1d1c4a98031003e1cac1b187e306fe23e419a83c9035a29fa005c0110076009c012804712a6002c021402780b6136c0ee850e801701bc03e817b008e009c003874709021cac3bd87e31e2e1c0c67d8393077233a43d08dad1bf603a41a582330a0a002a021c0070e8e00c4021877b06c63c5c2da80b908be456c69087be8087079c02d403b802200940048ba5079229ec02f8011001200945d283c914f62d2c1fb8009013e31ac62180070e8e0d8c3be82550d2631b2019c7590c5e26748198f7080230044012800700c61dbc023805f23ca007c019837f1f660ff43ac877912061f0401d8a7702c60d8c1b383590b46038c150845b00e100ce3ac83c9108e420c52f87470065007e02f876f0ea2245c2a7845f1f3e21dc1e985d1000634643c6801f041a010c20680bc80e31de448187c1039d018e0128011008e018c003803f15f201c427483f303ba2d8a023c7510eda22b47b3846505aa1a5492880470005018e01283c90022001c03183f70f7201c63ac874706c61df4841816d182e10bc3fb40638eb2001c01f8a1912ce25940378d130ef2240c47d87c11e2e1cda01fc007223500ce1b1877d02d90046012800712a60024019805f007e0b5407687b10c264904008403f801206343ac80070e8e00fc0358bad0ef23e9c78c88fd07fa18b47998b9d199e2ac41408116807f1d643a383c907ee420c52e89170516008a019c025000e0024019809f007e019c1fb806280cf446c5c9406383be1d1c667877d074205b4625403fa2362cea019c025000e002413187590ef223ec78b803319da2e4a019c00700120f2450f8a6907ee0e82012c953004a2d445d5800918de00cc3b7883118e631d489291e517c100ce012895318922d445d583f70e9a0024637803302f60f3c425885d18ea1d843958da513e61f8c1fe863d007e06cc639403f835a4364178840280672eac5a88a8118ea079c5f082f318921d841fb874d13e6436c6938629188214b461540258066254c0128009176220c45da805f0ebe00ec5828997133601141e690d716de212c86c87e311b22484473915b1b0e269c31983ff10220dac0384033804a254c0198831004a00fc02fc5dd09ca029c12f80a90c1d00fe4a980250066011401f874d0efa1e1c395891d0fea1ffc3f1805f00c62fa463d82f3043e1bdc6a981bd095a17e4314909d18cd018e3a6872b0fc61df448e88e7008a1d7c6c3915b134e0ff4314863300c6013c03389af135629245f585c5044e04ac7ad90d906620a7414c842d05e20c5c2a3826700e314ac38a40678e9a1df448e915b0c661d7c4d387870ffe43bc89283ff151a27e4905822702560cc414b829d053215142a38e7d04ce303c12890dc80c717442a7845f1f3e49ac68c80b080bf00fc5ad8b5d162e361c8ad8f5b21b218a431684ad07b22d241d58fdb024e2a8c08f81fe806700cc0048b5707ee1d343d881010d123df463c8cf11aa204da019c00916ae0fdc3a691ad006617744f982771b4900ce0048c7716ae0fdc3a680450065013e089814e808f))) (q (ReplayFast.packedGroup 5 0x1400083ed0012004c6278c4317f2312c1f48338802700240098ba518de309400383e900b9004e004831b00fa00741ba8012803b0fa42db8c30802718bc004801312ea0ff494084b910d5004e004801280370014000814100220014000807d06ea071c175401793ee0012008c00500021bc400080050022005a009c03f0025005e002800101c227dc03e8009002e313c60a8b9315b2001c1f483f901fd005e004801707d2004a00bc7610012004c003877911fa225400b801b174a20d4570401b8a8200cc31780dc802f446c612401398de2ec45768c31025a3412008c627013a1bfc1ba826512ea025c8918d4f043210141538131015900160008013000a1e9c00080090f560dd465e810b0d8619e41fe840b080a09e40f983a9002e006c5678011189e2ec40348a8680370ea43d58663107e429c314851b20d203f40bf401780121e9c3d58cbd080a0dd4210824b0cf21b0c30f808102462b3c0088c4f150e30c42dd880a802b1bf43d58375059632f4085801d0bf90016000800500270acc37e815f055a3a5c1f5873300170b2c08a8312800b002c000800912a60dd400a8019000a005c1318013189d00161ba825d0eda22b48888df30156102412c807b081600140f880d30bea23442898494802f002400b8007180e313c63b85290041005e00b824b08320ff400d870d01f1006e8d68c09189e14a43178f7480332e9453d83c918dd005e00b80f91f2a019c3178905017e008a00bc065181100561ba825d0dfe02743138f530be6046c14280b708321c0c134801500c2005c05c85e4802f3d4c29784eb07aa0dbc18183bd0936015401c40158c4e027437f80950be9004e2da85bf1f362a1a005c0010016254c00982b30521004e0049011002a31bc6278aed17622a1c31785bf00250056004800704c603e47ca89050fe60d8c08382d30239002e00080090016254c05c8035159e00446378c4f15da2a1c44283088023002400380f9133a00ea005c0010dfe0024311803512a6116400d91ad0016001c13180f91f2a23ec4828f170fe600446358a83247e2ba2008c9df00e231b2005cc6f189e2bb45438c77094e249c4ef400180160004008836104e208540c785ef00fa0312000c00b0f560054000826b0f8a073402585e3064100060058019026a004400a801f0016006400080590f56001c3b887470062054c00b401f8016004400a801908d6000602c8ffd000e00243248759005a00ec0aa8acf0002333c2e388068033004400a8059001600643a882b90556007c3b78099019205542eb80270f161acc3588f6b01be20bc3a18cef187e07aa013c76f02be118c2ad81730051) (q (ReplayFast.packedGroup 4 0x437880990bb2049c1ba87ab08361014210824b227a00245768be7030e03c41ad8c628007000400580070566000a003c00500be002c00480070ee21d1c000800500320dd43ac801300a614a4008816305063dd46d688e711d223941fe862911b223fc78b82a10ef216d4309806b0b9200341af83f11506174c521401380121dc4000875906ea006400380050022245c01d861321061de47d98f1911fa240c1fe862911b21f04009912f005d004e00486130076001c56787c30d7a0ea2008c3271509002e000800500221bf4159876f02be0ab41f5800a80230014004801112a640445d8801300be0024604801715da30c4637852913da2a1c154812b18f2293c63183c517ce0fc4871822721ba223c19887c1049a094431887210e2a2f4c678401798de0fe40538a8705522162009c0090022254c6378c090a5200041ba800500be004c63c8a4f18c60ccc0868048802740445d88aed07f21e043f98a87049e19ac3348f430b6a18a40124011800a017c0048001000a254c8088c6f1762245c6188375150e0aa4008809d0c4e17cc14b92270496089c1f88be723ee0f148d68168802300246378917150e0aa461886ff06ea2bb41fc8c790ff2089c3908297252233c2001ce7d000500160008011081e0012008c00500021bc400b801b0022) (ReplayFast.packedGroup 1 0x3c00080030a7e001400180010f560dd433c810b0836102c0048007001601648ec82a705623d24144400b800203c40024009806a0052003c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40187 : (runProg 6 (evenMask 217) (s40187,get4 s40187 0) p40187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h55 h56 h63 h64 h69 h84 h91 h94 h96 h100 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40187 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z676 u46 46),Z4740,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u63 Z1569 63),Z5732,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6886,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3666,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z827 1),Z4887,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1794 100),Z5926,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2503,Z7199,Z2503,Z2503⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨Z1049,Z5203,Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6224,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7831 u55 55),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u28 Z549 28),Z4285,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5373,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2183,Z6580,Z2183,Z2183⟩,(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z707 7),Z4779,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z5764 u117 117),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u126 Z2390 126),Z6912,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R Z295 u69 69),Z3719,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z884,(R Z4933 u117 117),Z884,Z884⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6028 u55 55),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2560,Z7278,Z2560,Z2560⟩⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,⟨Z1087,Z5262,Z1087,Z1087⟩,⟨Z2024,(R Z6288 u116 116),Z2024,Z2024⟩,(R u57 Z2945 57)⟩,⟨⟨Z568,Z4390,Z568,Z568⟩,⟨Z1305,(R Z5393 u117 117),Z1305,Z1305⟩,⟨Z2224,Z6664,Z2224,Z2224⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z746 71),Z4819,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5794,Z1706,Z1706⟩,⟨Z2428,Z7038,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z320 71),Z3775,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z917,Z4977,Z917,Z917⟩,⟨Z1899,Z6084,Z1899,Z1899⟩,⟨Z2616,(R Z7510 u116 116),Z2616,Z2616⟩⟩,⟨⟨Z479,Z4026,Z479,Z479⟩,⟨(R Z1126 u94 94),Z5285,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z6368,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2962 121)⟩,⟨⟨Z606,Z4581,Z606,Z606⟩,⟨(R (R u91 Z1390 91) u92 92),Z5542,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2252,Z6723,Z2252,Z2252⟩,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3610,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z794 96),(R Z4864 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1753 100),(R Z5824 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2463,(R Z7127 u55 55),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z340 7),Z3809,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5036,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6154,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2663 u116 116),(R Z7686 u55 55),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z514 u27 27),Z4114,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u71 Z1172 71),Z5330,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6460,Z2136,Z2136⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z641,Z4650,Z641,Z641⟩,⟨(R Z1471 u61 61),Z5570,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u100 Z2279 100),Z6767,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3452,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z680,Z4745,Z680,Z680⟩,⟨(R u96 Z1582 96),Z5741,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2339,Z6890,Z2339,Z2339⟩⟩,⟨⟨Z267,Z3677,Z267,Z267⟩,⟨(R u65 Z847 65),(R Z4894 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z5960,Z1805,Z1805⟩,⟨Z2507,Z7220,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z404 1),Z3868,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1070 u69 69),Z5225,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),Z6240,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7849 u116 116),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u28 Z554 28),Z4291,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5377,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2188,(R Z6600 u55 55),Z2188,Z2188⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z716 7),Z4788,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R Z5770 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2401,(R Z6969 u116 116),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z303 7),Z3735,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z892 84),Z4942,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6036,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2582 u54 54),Z7340,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z454,Z3974,Z454,Z454⟩,⟨(R Z1099 u54 54),Z5268,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u56 Z2044 56),Z6304,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 Z2949 121)⟩,⟨⟨Z577,(R Z4407 u117 117),Z577,Z577⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5399 u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2236,Z6680,Z2236,Z2236⟩,(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z754,Z4824,Z754,Z754⟩,⟨(R Z1734 u36 36),Z5800,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2434,Z7050,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z328 71),Z3782,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z942 u20 20) u27 27),Z5010,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6104,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2633,Z7615,Z2633,Z2633⟩⟩,⟨⟨Z483,Z4031,Z483,Z483⟩,⟨(R u7 Z1135 7),Z5290,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6392,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z618,Z4594,Z618,Z618⟩,⟨(R u28 Z1410 28),Z5551,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2261,Z6733,Z2261,Z2261⟩,Z3352⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3632,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u96 Z798 96),Z4870,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1757,(R Z5833 u117 117),Z1757,Z1757⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7166 u55 55),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z3828,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5042,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1957,(R Z6168 u55 55),Z1957,Z1957⟩,⟨Z2668,(R Z7729 u55 55),Z2668,Z2668⟩⟩,⟨⟨(R Z519 u27 27),Z4221,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u56 Z1186 56),Z5334,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2157 u46 46),Z6476,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R Z649 u69 69),Z4674,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1495 u94 94),Z5579,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2283 100),Z6815,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3458,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z691,Z4768,Z691,Z691⟩,⟨(R u96 Z1640 96),Z5753,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2346,Z6895,Z2346,Z2346⟩⟩,⟨⟨Z287,Z3696,Z287,Z287⟩,⟨(R u65 Z854 65),Z4923,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),Z5976,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2516 57),(R Z7225 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3876,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5229,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2012 71),Z6258,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64)⟩,⟨⟨(R u28 Z558 28),(R Z4297 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1280 121),Z5383,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6620,Z2198,Z2198⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z723 7),Z4792,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5777,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2409 63),Z7012,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨(R u7 Z308 7),Z3750,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z902 84),Z4946,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1876,Z6048,Z1876,Z1876⟩,⟨Z2593,(R Z7393 u116 116),Z2593,Z2593⟩⟩,⟨⟨Z467,Z4010,Z467,Z467⟩,⟨Z1103,Z5272,Z1103,Z1103⟩,⟨Z2058,Z6328,Z2058,Z2058⟩,(R u121 Z2954 121)⟩,⟨⟨(R Z593 u92 92),Z4535,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u91 Z1379 91),Z5406,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2240,(R Z6694 u116 116),Z2240,Z2240⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z776,Z4852,Z776,Z776⟩,⟨(R u100 Z1740 100),(R Z5807 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2449,(R Z7080 u116 116),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z332 71),Z3789,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5016,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1924,Z6120,Z1924,Z1924⟩,⟨Z2652,(R Z7631 u55 55),Z2652,Z2652⟩⟩,⟨⟨Z487,Z4079,Z487,Z487⟩,⟨(R u7 Z1146 7),Z5296,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6416,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z624,Z4602,Z624,Z624⟩,⟨Z1447,Z5557,Z1447,Z1447⟩,⟨(R u100 Z2270 100),Z6748,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3644,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u96 Z803 96),Z4876,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1779,(R Z5843 u117 117),Z1779,Z1779⟩,⟨Z2487,(R Z7171 u55 55),Z2487,Z2487⟩⟩,⟨⟨(R u71 Z364 71),Z3832,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1027,(R Z5052 u117 117),Z1027,Z1027⟩,⟨Z1969,Z6184,Z1969,Z1969⟩,⟨Z2738,(R Z7792 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u91 Z529 91),Z4235,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1210 96),Z5363,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2162 u46 46),Z6500,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3071⟩,⟨⟨Z653,Z4687,Z653,Z653⟩,⟨(R u62 Z1507 62),Z5711,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2287,Z6869,Z2287,Z2287⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z702 u94 94),Z4775,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5757 u117 117),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u126 Z2382 126),(R Z6899 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z291,Z3712,Z291,Z291⟩,⟨Z869,Z4929,Z869,Z869⟩,⟨(R u100 Z1855 100),Z6012,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2542 121),Z7262,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1078,Z5258,Z1078,Z1078⟩,⟨(R u71 Z2019 71),Z6272,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u28 Z563 28),Z4306,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1291 28),Z5388,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2212,Z6644,Z2212,Z2212⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z739 71),Z4797,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z5789,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2417 63),(R Z7033 u55 55),(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨(R u7 Z315 7),Z3760,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z906 84),Z4972,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,Z6068,Z1893,Z1893⟩,⟨(R Z2610 u116 116),(R (R Z7397 u55 55) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z473,Z4021,Z473,Z473⟩,⟨Z1118,Z5278,Z1118,Z1118⟩,⟨Z2071,(R Z6348 u55 55),Z2071,Z2071⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z597 u92 92),Z4562,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u91 Z1386 91),Z5533,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2245,(R Z6705 u55 55),Z2245,Z2245⟩,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3594,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z783 u32 32),Z4859,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1749 100),Z5818,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2453 u127 127),Z7114,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z3803,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z997 84),Z5023,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,Z6140,Z1937,Z1937⟩,⟨Z2658,Z7670,Z2658,Z2658⟩⟩,⟨⟨Z491,Z4095,Z491,Z491⟩,⟨(R u71 Z1165 71),(R Z5303 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z6436,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z631,Z4631,Z631,Z631⟩,⟨Z1461,(R Z5562 u117 117),Z1461,Z1461⟩,⟨Z2274,Z6757,Z2274,Z2274⟩,Z3376⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3651,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u1 Z814 1),Z4881,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u36 36),(R Z5858 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2498,Z7185,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z368 71),Z3854,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1041,Z5199,Z1041,Z1041⟩,⟨Z1974,Z6208,Z1974,Z1974⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7796 u55 55) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z541,Z4271,Z541,Z541⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5367,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2173,Z6520,Z2173,Z2173⟩,(R Z3092 u64 64)⟩,⟨⟨Z663,(R Z4713 u117 117),Z663,Z663⟩,⟨(R u62 Z1519 62),Z5719,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2310,(R Z6882 u55 55),Z2310,Z2310⟩,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z677 u46 46),Z4741,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5733,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2325,Z6887,Z2325,Z2325⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3671,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z840 65),Z4889,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1796 100),Z5934,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2504,(R Z7200 u116 116),Z2504,Z2504⟩⟩,⟨⟨(R u1 Z389 1),Z3862,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1051,(R Z5204 u117 117),Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R Z6228 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7837,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z551,Z4286,Z551,Z551⟩,⟨(R u121 Z1268 121),Z5374,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2185,Z6584,Z2185,Z2185⟩,(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z710 7),(R Z4780 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z5766,Z1659,Z1659⟩,⟨(R u126 Z2391 126),(R Z6915 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R Z296 u69 69),Z3722,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z885 u20 20),Z4935,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1866 100),Z6029,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2570,Z7287,Z2570,Z2570⟩⟩,⟨⟨Z446,Z3885,Z446,Z446⟩,⟨Z1088,Z5263,Z1088,Z1088⟩,⟨Z2030,(R Z6292 u55 55),Z2030,Z2030⟩,(R u57 Z2946 57)⟩,⟨⟨Z573,Z4403,Z573,Z573⟩,⟨Z1313,Z5395,Z1313,Z1313⟩,⟨Z2225,(R Z6668 u116 116),Z2225,Z2225⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3548,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z748 71),Z4820,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z5796,Z1712,Z1712⟩,⟨Z2429,Z7040,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z321 71),Z3776,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z938 u20 20) u27 27),Z5005,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1902,Z6089,Z1902,Z1902⟩,⟨Z2621,(R Z7520 u116 116),Z2621,Z2621⟩⟩,⟨⟨Z480,Z4027,Z480,Z480⟩,⟨(R Z1128 u94 94),Z5286,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z6376,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z609,Z4582,Z609,Z609⟩,⟨(R (R u91 Z1391 91) u92 92),Z5544,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2254,Z6725,Z2254,Z2254⟩,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3611,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z795,Z4866,Z795,Z795⟩,⟨(R u100 Z1754 100),Z5826,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2472,(R Z7144 u55 55),Z2472,Z2472⟩⟩,⟨⟨(R u7 Z341 7),Z3823,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5037,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1951,Z6156,Z1951,Z1951⟩,⟨(R Z2664 u116 116),(R (R Z7687 u55 55) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z515,Z4210,Z515,Z515⟩,⟨(R u71 Z1174 71),Z5331,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2138,Z6464,Z2138,Z2138⟩,(R u57 Z3032 57)⟩,⟨⟨Z644,Z4654,Z644,Z644⟩,⟨(R Z1472 u61 61),Z5572,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2280,Z6789,Z2280,Z2280⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z683,Z4746,Z683,Z683⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5743 u117 117),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2342,Z6892,Z2342,Z2342⟩⟩,⟨⟨Z268,Z3689,Z268,Z268⟩,⟨(R u65 Z849 65),Z4896,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5964,Z1817,Z1817⟩,⟨(R u57 Z2509 57),Z7222,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z405 1),Z3873,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1071 u117 117),Z5226,(R Z1071 u117 117),(R Z1071 u117 117)⟩,⟨(R u7 Z1995 7),Z6244,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7850 u55 55),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z555,Z4293,Z555,Z555⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5378 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,Z6604,Z2189,Z2189⟩,(R u126 Z3197 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z719 7),Z4789,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,Z6978,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z304 7),Z3737,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z894 84),Z4943,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6038,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2585 u54 54),Z7367,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z456,Z3986,Z456,Z456⟩,⟨(R Z1100 u54 54),Z5269,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u56 Z2050 56),Z6308,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u121 Z2950 121)⟩,⟨⟨Z579,Z4413,Z579,Z579⟩,⟨(R Z1339 u94 94),Z5401,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2237,(R Z6684 u116 116),Z2237,Z2237⟩,(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z758,Z4849,Z758,Z758⟩,⟨(R Z1735 u36 36),Z5802,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2438,(R Z7051 u116 116),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z329 71),Z3784,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z943 u27 27),Z5012,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6108,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R Z2634 u55 55),Z7627,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨Z484,Z4042,Z484,Z484⟩,⟨(R u7 Z1137 7),Z5292,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),(R Z6400 u55 55),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z620,Z4597,Z620,Z620⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z5552,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨(R Z2264 u36 36),Z6744,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3353⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3633,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u96 Z800 96),Z4871,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1758,Z5838,Z1758,Z1758⟩,⟨(R (R Z2480 u46 46) u64 64),Z7167,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3829,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5043 u117 117),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1961,Z6172,Z1961,Z1961⟩,⟨(R u56 Z2671 56),(R Z7730 u116 116),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u91 Z522 91),Z4222,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u56 Z1198 56),Z5335,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2159 u46 46),Z6480,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z650 u69 69),Z4675,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1496 u94 94),(R Z5582 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2284,Z6857,Z2284,Z2284⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z693,Z4770,Z693,Z693⟩,⟨(R u96 Z1641 96),Z5754,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2347,Z6896,Z2347,Z2347⟩⟩,⟨⟨Z288,Z3707,Z288,Z288⟩,⟨(R u65 Z856 65),Z4926,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1849 100),Z5984,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2518 57),Z7231,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3877,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5230,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2013 71),Z6260,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩,⟨⟨(R u28 Z560 28),(R Z4298 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1288,Z5384,Z1288,Z1288⟩,⟨Z2200,(R Z6628 u55 55),Z2200,Z2200⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z725 7),Z4793,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5779 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2411 63),Z7023,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u7 Z309 7),Z3756,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z903 84),Z4947,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,Z6052,Z1879,Z1879⟩,⟨Z2605,(R Z7394 u55 55),Z2605,Z2605⟩⟩,⟨⟨Z469,Z4011,Z469,Z469⟩,⟨Z1105,(R Z5273 u117 117),Z1105,Z1105⟩,⟨(R u100 Z2061 100),Z6332,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z2955 121)⟩,⟨⟨Z594,Z4545,Z594,Z594⟩,⟨(R u91 Z1381 91),(R Z5408 u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2241,(R Z6696 u116 116),Z2241,Z2241⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3586,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z779 u32 32),Z4853,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1741 100),Z5809,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2450 u127 127),(R Z7094 u55 55),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3795,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z950 84),(R Z5017 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,Z6124,Z1925,Z1925⟩,⟨Z2655,(R Z7641 u116 116),Z2655,Z2655⟩⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,⟨(R u71 Z1158 71),Z5298,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z6424,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z625,Z4603,Z625,Z625⟩,⟨Z1450,Z5559,Z1450,Z1450⟩,⟨Z2271,Z6749,Z2271,Z2271⟩,Z3372⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3645,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u96 Z804 96),Z4877,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1787 u36 36),Z5845,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2489,(R (R Z7172 u55 55) u116 116),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z365 71),Z3833,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1032,Z5194,Z1032,Z1032⟩,⟨Z1971,Z6188,Z1971,Z1971⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z7793 u55 55),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u91 Z531 91),Z4246,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5364,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2164,Z6508,Z2164,Z2164⟩,(R u28 Z3080 28)⟩,⟨⟨Z654,(R Z4695 u117 117),Z654,Z654⟩,⟨(R u62 Z1509 62),Z5715,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2288 100),Z6878,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z703 u94 94),Z4776,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5759,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u126 Z2384 126),(R Z6900 u55 55),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z292,Z3713,Z292,Z292⟩,⟨Z873,Z4930,Z873,Z873⟩,⟨(R u100 Z1857 100),Z6016,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2547 121),Z7266,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1079,Z5259,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6276,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2935 57)⟩,⟨⟨Z564,Z4307,Z564,Z564⟩,⟨(R u28 Z1299 28),Z5390,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2219,(R Z6652 u55 55),Z2219,Z2219⟩,(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3534,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z740 71),Z4816,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z5790,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2418 63),(R Z7034 u116 116),(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u7 Z316 7),Z3762,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z908,Z4973,Z908,Z908⟩,⟨Z1895,Z6072,Z1895,Z1895⟩,⟨Z2611,Z7483,Z2611,Z2611⟩⟩,⟨⟨Z476,Z4022,Z476,Z476⟩,⟨Z1121,Z5279,Z1121,Z1121⟩,⟨(R u100 Z2074 100),Z6352,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z2959 121)⟩,⟨⟨(R Z598 u92 92),Z4566,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u91 Z1387 91),Z5534,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2246,(R Z6708 u55 55),Z2246,Z2246⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3596,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z784 u32 32),Z4861,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1750 100),(R Z5819 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2454,(R Z7116 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z337 7),Z3805,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z999 84),Z5024,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1946 u46 46),Z6144,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2660 u116 116),Z7682,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z492,Z4098,Z492,Z492⟩,⟨(R u71 Z1167 71),Z5305,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z6440,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z632,Z4641,Z632,Z632⟩,⟨Z1464,Z5564,Z1464,Z1464⟩,⟨(R u100 Z2276 100),Z6760,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3378⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3661,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u1 Z817 1),Z4883,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5864 u117 117),Z1791,Z1791⟩,⟨Z2500,Z7189,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z369 71),Z3858,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1044,Z5200,Z1044,Z1044⟩,⟨Z1975,Z6212,Z1975,Z1975⟩,⟨(R u126 Z2815 126),Z7804,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z546,Z4274,Z546,Z546⟩,⟨Z1235,Z5368,Z1235,Z1235⟩,⟨Z2175,Z6524,Z2175,Z2175⟩,(R Z3118 u116 116)⟩,⟨⟨Z664,Z4734,Z664,Z664⟩,⟨(R u62 Z1520 62),Z5720,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6883 u55 55) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3447,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z678 u46 46),Z4742,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5736,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2332,Z6888,Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3672,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z843 65),(R Z4890 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1797 100),(R Z5950 u55 55),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2505,Z7208,Z2505,Z2505⟩⟩,⟨⟨(R u1 Z392 1),Z3863,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1054,Z5206,Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R Z6232 u55 55),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7839 u55 55),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u28 Z552 28),Z4287,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1270 121),Z5375,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,Z6588,Z2186,Z2186⟩,(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z713 7),Z4782,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z5768,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),Z6920,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R Z297 u69 69),Z3732,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z887 u20 20),Z4938,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6030,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2576,(R Z7288 u116 116),Z2576,Z2576⟩⟩,⟨⟨Z452,Z3947,Z452,Z452⟩,⟨Z1090,(R Z5264 u117 117),Z1090,Z1090⟩,⟨(R u56 Z2033 56),Z6296,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u57 Z2947 57)⟩,⟨⟨Z574,(R Z4405 u117 117),Z574,Z574⟩,⟨Z1322,Z5397,Z1322,Z1322⟩,⟨Z2226,(R Z6672 u55 55),Z2226,Z2226⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z749 71),Z4821,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z5797,Z1729,Z1729⟩,⟨Z2431,Z7046,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z322 71),Z3778,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z940 u20 20),Z5006,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,Z6092,Z1908,Z1908⟩,⟨Z2623,(R Z7562 u116 116),Z2623,Z2623⟩⟩,⟨⟨Z481,Z4029,Z481,Z481⟩,⟨Z1129,Z5287,Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z6380,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2964 121)⟩,⟨⟨Z612,Z4583,Z612,Z612⟩,⟨(R (R u91 Z1392 91) u92 92),Z5546,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2255,Z6726,Z2255,Z2255⟩,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z796 96),Z4868,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1755,(R Z5828 u117 117),Z1755,Z1755⟩,⟨(R (R Z2475 u46 46) u64 64),Z7155,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z3826,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5038 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1952,Z6160,Z1952,Z1952⟩,⟨Z2665,Z7727,Z2665,Z2665⟩⟩,⟨⟨(R Z517 u27 27),Z4217,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u71 Z1175 71),Z5332,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z6468,Z2145,Z2145⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z646 u69 69),Z4655,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1485,(R Z5573 u117 117),Z1485,Z1485⟩,⟨Z2281,Z6790,Z2281,Z2281⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3455,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z685,(R Z4747 u117 117),Z685,Z685⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5745,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2344,Z6893,Z2344,Z2344⟩⟩,⟨⟨Z269,Z3690,Z269,Z269⟩,⟨(R u65 Z851 65),(R Z4899 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1845 100),Z5968,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2512 57),Z7223,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3874,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5227,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2007 71),Z6248,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7851 u55 55) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u28 Z556 28),Z4294,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5380,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2194,Z6608,Z2194,Z2194⟩,(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z720 7),Z4790,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),Z5774,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2404 63),(R Z6980 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u7 Z305 7),Z3738,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z897,Z4944,Z897,Z897⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨(R Z2586 u54 54),Z7373,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z459,Z3994,Z459,Z459⟩,⟨(R Z1101 u54 54),Z5270,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2052 u36 36),Z6316,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2951 121)⟩,⟨⟨Z581,Z4414,Z581,Z581⟩,⟨(R (R Z1340 u92 92) u94 94),Z5403,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2238,(R Z6688 u55 55),Z2238,Z2238⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z765,Z4850,Z765,Z765⟩,⟨(R Z1738 u36 36),(R Z5803 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2440,Z7078,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z330 71),Z3786,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5014,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6112,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2635 u55 55),(R Z7628 u116 116),(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨Z485,Z4058,Z485,Z485⟩,⟨(R u7 Z1141 7),Z5293,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),Z6404,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z621,Z4598,Z621,Z621⟩,⟨(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),Z5553,(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32)⟩,⟨(R Z2267 u36 36),(R Z6746 u116 116),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3355⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3635,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u96 Z801 96),(R Z4872 u117 117),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1763,(R Z5839 u117 117),Z1763,Z1763⟩,⟨Z2484,(R Z7168 u116 116),Z2484,Z2484⟩⟩,⟨⟨(R u71 Z362 71),Z3830,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1023,Z5045,Z1023,Z1023⟩,⟨Z1962,Z6176,Z1962,Z1962⟩,⟨(R u56 Z2677 56),(R Z7731 u55 55),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z523,Z4226,Z523,Z523⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5336 u117 117),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2160,Z6484,Z2160,Z2160⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R Z651 u69 69),Z4685,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1497 u94 94),Z5708,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2285 100),Z6858,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z699 u94 94),Z4773,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 Z1642 96),Z5755,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u126 Z2377 126),Z6897,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z289,Z3708,Z289,Z289⟩,⟨Z859,Z4927,Z859,Z859⟩,⟨(R u100 Z1851 100),Z5996,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2535 121),Z7235,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3878,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1076,(R Z5231 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6264,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64)⟩,⟨⟨Z561,(R Z4299 u117 117),Z561,Z561⟩,⟨(R u28 Z1289 28),Z5385,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2204,Z6632,Z2204,Z2204⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z733 71),Z4794,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z5781,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2413 63),Z7031,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u7 Z311 7),Z3758,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u84 Z904 84),(R Z4948 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R Z2607 u116 116),(R Z7395 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z470,Z4014,Z470,Z470⟩,⟨Z1108,Z5275,Z1108,Z1108⟩,⟨(R u100 Z2067 100),Z6336,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z595 u92 92),Z4547,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u91 Z1384 91),Z5410,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,(R Z6700 u55 55),Z2242,Z2242⟩,Z3321⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨Z780,Z4854,Z780,Z780⟩,⟨Z1743,(R Z5812 u117 117),Z1743,Z1743⟩,⟨(R Z2451 u127 127),Z7103,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨(R u91 (R u84 Z952 84) 91),Z5019,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1928,Z6128,Z1928,Z1928⟩,⟨Z2656,Z7663,Z2656,Z2656⟩⟩,⟨⟨Z489,Z4086,Z489,Z489⟩,⟨(R u71 Z1161 71),(R Z5299 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z6428,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z628,Z4614,Z628,Z628⟩,⟨Z1455,Z5560,Z1455,Z1455⟩,⟨Z2272,Z6751,Z2272,Z2272⟩,Z3373⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3647,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z806,Z4878,Z806,Z806⟩,⟨(R Z1788 u36 36),(R Z5848 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2493,Z7173,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z366 71),Z3837,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1034,Z5197,Z1034,Z1034⟩,⟨Z1972,Z6192,Z1972,Z1972⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z7794 u116 116),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u91 Z535 91),Z4258,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5365,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2166,Z6512,Z2166,Z2166⟩,(R u28 Z3081 28)⟩,⟨⟨Z655,Z4702,Z655,Z655⟩,⟨(R u62 Z1510 62),Z5717,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2291,(R Z6879 u116 116),Z2291,Z2291⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z704 u94 94),Z4777,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5761,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u126 Z2386 126),Z6909,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z293,Z3716,Z293,Z293⟩,⟨Z881,Z4931,Z881,Z881⟩,⟨(R u100 Z1859 100),Z6020,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2548 121),Z7267,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1081,Z5260,Z1081,Z1081⟩,⟨(R u71 Z2022 71),Z6280,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u28 Z565 28),Z4382,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1300 28),Z5391,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2220,Z6656,Z2220,Z2220⟩,(R u63 Z3230 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z742 71),Z4817,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5791,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2420 63),(R Z7035 u55 55),(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u7 Z317 7),Z3763,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z909,Z4974,Z909,Z909⟩,⟨Z1897,Z6076,Z1897,Z1897⟩,⟨(R Z2612 u116 116),(R Z7484 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z477,Z4023,Z477,Z477⟩,⟨(R Z1123 u94 94),(R Z5281 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2080 u120 120),Z6356,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2960 121)⟩,⟨⟨Z599,Z4570,Z599,Z599⟩,⟨(R (R u91 Z1388 91) u92 92),(R Z5538 u117 117),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2248,(R (R Z6712 u55 55) u116 116),Z2248,Z2248⟩,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3606,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z787 96),Z4862,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1751 100),Z5821,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2459,Z7124,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z338 7),Z3806,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1002 84),Z5027,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6148,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2661 u116 116),(R Z7683 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z493,Z4102,Z493,Z493⟩,⟨(R u71 Z1169 71),(R Z5308 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R Z6448 u55 55),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3021 57)⟩,⟨⟨Z635,Z4642,Z635,Z635⟩,⟨(R Z1469 u61 61),Z5566,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u100 Z2277 100),Z6761,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3380⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3663,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u1 Z823 1),Z4884,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1792 100),Z5890,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2501,Z7195,Z2501,Z2501⟩⟩,⟨⟨(R u71 Z370 71),Z3859,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1046,Z5201,Z1046,Z1046⟩,⟨Z1976,Z6216,Z1976,Z1976⟩,⟨(R u126 Z2816 126),(R Z7816 u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z547,Z4278,Z547,Z547⟩,⟨(R u57 Z1242 57),(R Z5369 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,(R Z6532 u55 55),Z2177,Z2177⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R Z674 u46 46),Z4735,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1553,Z5723,Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z6884,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3451,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z679,Z4744,Z679,Z679⟩,⟨(R u96 Z1581 96),Z5738,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2336,Z6889,Z2336,Z2336⟩⟩,⟨⟨Z247,Z3675,Z247,Z247⟩,⟨(R u65 Z845 65),Z4892,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1799 100),Z5956,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2506,Z7219,Z2506,Z2506⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1060,Z5224,Z1060,Z1060⟩,⟨(R u7 Z1990 7),Z6236,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7845 u55 55),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z553,Z4289,Z553,Z553⟩,⟨(R u121 Z1271 121),Z5376,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,Z6592,Z2187,Z2187⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z714 7),Z4785,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z5769,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R Z6957 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R Z298 u69 69),Z3733,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z891 84),Z4941,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6032,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2581 u54 54),(R Z7290 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z453,Z3955,Z453,Z453⟩,⟨(R Z1098 u54 54),Z5266,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u56 Z2038 56),Z6300,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z576,(R Z4406 u117 117),Z576,Z576⟩,⟨(R (R Z1336 u92 92) u94 94),Z5398,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2233,Z6676,Z2233,Z2233⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z751 71),(R Z4822 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1732,(R Z5798 u117 117),Z1732,Z1732⟩,⟨Z2432,Z7049,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z327 71),Z3780,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5008 u117 117),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1919 u69 69),(R Z6100 u55 55),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2629,(R (R Z7566 u55 55) u116 116),Z2629,Z2629⟩⟩,⟨⟨Z482,Z4030,Z482,Z482⟩,⟨(R u7 Z1132 7),(R Z5288 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z6384,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z615,Z4590,Z615,Z615⟩,⟨(R u91 Z1393 91),Z5549,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2258,Z6731,Z2258,Z2258⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z797,Z4869,Z797,Z797⟩,⟨Z1756,Z5830,Z1756,Z1756⟩,⟨(R (R Z2477 u46 46) u64 64),Z7160,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3827,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5040,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1954,(R Z6162 u116 116),Z1954,Z1954⟩,⟨(R u56 Z2667 56),(R Z7728 u116 116),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R Z518 u27 27),Z4219,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1182,Z5333,Z1182,Z1182⟩,⟨Z2151,Z6472,Z2151,Z2151⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z647 u69 69),Z4666,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1487,Z5575,Z1487,Z1487⟩,⟨(R u100 Z2282 100),(R Z6791 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3456,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z689,Z4749,Z689,Z689⟩,⟨(R u91 Z1591 91),(R Z5748 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2345,Z6894,Z2345,Z2345⟩⟩,⟨⟨Z270,Z3694,Z270,Z270⟩,⟨(R u65 Z853 65),Z4921,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1846 100),Z5972,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2515 57),Z7224,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5228,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2010 71),Z6252,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u56 Z2897 56),(R (R Z7852 u55 55) u116 116),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z557,Z4295,Z557,Z557⟩,⟨(R u121 Z1279 121),Z5382,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6612,Z2196,Z2196⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨(R u7 Z722 7),Z4791,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5775 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2407 63),(R Z6990 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u7 Z306 7),Z3739,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z901 84),Z4945,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1873,Z6044,Z1873,Z1873⟩,⟨Z2592,Z7392,Z2592,Z2592⟩⟩,⟨⟨Z461,Z4009,Z461,Z461⟩,⟨(R Z1102 u54 54),Z5271,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u100 Z2057 100),Z6324,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2953 121)⟩,⟨⟨Z585,Z4415,Z585,Z585⟩,⟨(R u91 Z1378 91),(R Z5404 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2239,Z6689,Z2239,Z2239⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3583,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z771,Z4851,Z771,Z771⟩,⟨(R u100 Z1739 100),Z5805,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2448 u127 127),Z7079,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3787,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z947 84),Z5015,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6116,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2651,(R Z7629 u55 55),Z2651,Z2651⟩⟩,⟨⟨Z486,Z4077,Z486,Z486⟩,⟨(R u7 Z1143 7),(R Z5294 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z6408,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z623,Z4599,Z623,Z623⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z5554,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨Z2269,(R Z6747 u55 55),Z2269,Z2269⟩,Z3357⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3642,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z802,Z4874,Z802,Z802⟩,⟨Z1765,Z5841,Z1765,Z1765⟩,⟨Z2485,(R Z7169 u55 55),Z2485,Z2485⟩⟩,⟨⟨(R u71 Z363 71),Z3831,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1025,Z5049,Z1025,Z1025⟩,⟨Z1963,Z6180,Z1963,Z1963⟩,⟨(R (R Z2690 u20 20) u36 36),(R (R Z7732 u55 55) u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u91 Z525 91),Z4230,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u84 Z1209 84),Z5338,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2161 u46 46),(R Z6492 u55 55),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨Z652,Z4686,Z652,Z652⟩,⟨(R Z1498 u94 94),Z5710,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u100 Z2286 100),Z6866,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z701 u94 94),Z4774,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u96 Z1652 96),Z5756,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u126 Z2380 126),Z6898,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z290,Z3710,Z290,Z290⟩,⟨Z864,Z4928,Z864,Z864⟩,⟨(R u100 Z1853 100),Z6008,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2541 121),Z7241,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1077,Z5233,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6268,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,⟨⟨(R u28 Z562 28),Z4305,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1290 28),(R Z5386 u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2207,Z6636,Z2207,Z2207⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z736 71),(R Z4795 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5784 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2415 63),(R Z7032 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u7 Z314 7),Z3759,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z905 84),Z4950,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1888,Z6060,Z1888,Z1888⟩,⟨(R Z2608 u116 116),(R Z7396 u55 55),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z472,Z4018,Z472,Z472⟩,⟨Z1114,Z5277,Z1114,Z1114⟩,⟨(R u100 Z2069 100),Z6340,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z596 u92 92),Z4554,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u91 Z1385 91),(R Z5413 u117 117),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2243,(R Z6704 u116 116),Z2243,Z2243⟩,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3591,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z782 u32 32),Z4857,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1746,Z5817,Z1746,Z1746⟩,⟨(R Z2452 u127 127),(R Z7105 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3801,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z958 91),Z5022,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1931,Z6136,Z1931,Z1931⟩,⟨Z2657,Z7664,Z2657,Z2657⟩⟩,⟨⟨Z490,Z4093,Z490,Z490⟩,⟨(R u71 Z1163 71),Z5301,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z6432,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3018⟩,⟨⟨Z629,Z4622,Z629,Z629⟩,⟨Z1459,Z5561,Z1459,Z1459⟩,⟨(R u100 Z2273 100),Z6752,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3375⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3649,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z811,(R Z4879 u117 117),Z811,Z811⟩,⟨(R Z1789 u36 36),Z5855,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2495,Z7179,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z367 71),Z3840,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1038,Z5198,Z1038,Z1038⟩,⟨Z1973,Z6200,Z1973,Z1973⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z7795 u55 55),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u91 Z538 91),Z4269,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u96 Z1222 96),Z5366,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2171,Z6516,Z2171,Z2171⟩,(R u28 Z3091 28)⟩,⟨⟨Z657,Z4703,Z657,Z657⟩,⟨(R u62 Z1518 62),Z5718,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2295,(R Z6881 u116 116),Z2295,Z2295⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z705,Z4778,Z705,Z705⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5763,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u126 Z2388 126),Z6911,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R Z294 u69 69),Z3718,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z882,Z4932,Z882,Z882⟩,⟨(R u100 Z1862 100),(R Z6024 u116 116),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2556 u117 117),Z7275,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z436,Z3883,Z436,Z436⟩,⟨Z1082,Z5261,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6284,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 Z566 28),Z4386,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1302 28),Z5392,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2222,Z6660,Z2222,Z2222⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z745 71),Z4818,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z5792 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2423,(R (R Z7036 u55 55) u116 116),Z2423,Z2423⟩⟩,⟨⟨(R u71 Z319 71),Z3764,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z915,(R Z4975 u117 117),Z915,Z915⟩,⟨Z1898,Z6080,Z1898,Z1898⟩,⟨Z2613,(R Z7486 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z478,Z4025,Z478,Z478⟩,⟨(R Z1124 u94 94),Z5283,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z6360,Z2083,Z2083⟩,(R u121 Z2961 121)⟩,⟨⟨Z602,Z4571,Z602,Z602⟩,⟨(R (R u91 Z1389 91) u92 92),Z5540,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2249,Z6713,Z2249,Z2249⟩,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3609,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z790 96),Z4863,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1752 100),Z5823,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2461,(R Z7126 u116 116),Z2461,Z2461⟩⟩,⟨⟨(R u7 Z339 7),Z3808,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1008 84),Z5029,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6152,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2662 u116 116),(R Z7684 u55 55),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z500,Z4103,Z500,Z500⟩,⟨(R u71 Z1171 71),Z5329,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6452,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z638,Z4643,Z638,Z638⟩,⟨(R Z1470 u61 61),Z5567,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2278,(R Z6762 u116 116),Z2278,Z2278⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3665,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z825 1),(R Z4885 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1793 100),Z5910,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2502,Z7198,Z2502,Z2502⟩⟩,⟨⟨Z386,Z3860,Z386,Z386⟩,⟨Z1047,Z5202,Z1047,Z1047⟩,⟨Z1977,Z6220,Z1977,Z1977⟩,⟨(R u126 Z2818 126),Z7827,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z548,Z4282,Z548,Z548⟩,⟨(R u57 Z1254 57),Z5371,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2180,Z6576,Z2180,Z2180⟩,(R Z3120 u92 92)⟩,⟨⟨(R Z675 u46 46),Z4737,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u63 Z1568 63),Z5730,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6885,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40187 ok40187)
