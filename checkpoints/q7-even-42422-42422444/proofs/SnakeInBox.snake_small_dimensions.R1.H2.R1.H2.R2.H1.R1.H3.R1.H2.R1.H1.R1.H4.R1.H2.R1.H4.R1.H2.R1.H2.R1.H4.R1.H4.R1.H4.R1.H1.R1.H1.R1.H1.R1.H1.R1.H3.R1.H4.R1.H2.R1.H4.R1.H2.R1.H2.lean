import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s24412 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16643981364) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 1130514568150859812) (lf 127005875364007) (lf 127005875364007)) (node (lf 52232641372183) (lf 909828290133966874) (lf 52232641372183) (lf 52232641372183)) (lf 3391797)) (node (node (lf 1155211) (lf 15301640264) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 1130525565817438282) (lf 11745452199) (lf 11745452199)) (node (lf 7181492323) (lf 7969885260326791331908) (lf 7181492323) (lf 7181492323)) (lf 3506553)) (node (node (lf 12282159251) (lf 137999850315814) (lf 12282159251) (lf 12282159251)) (node (lf 864796144030826654) (lf 7305649318299359805448) (lf 864796144030826654) (lf 864796144030826654)) (lf 13503516619794991923246) (lf 15436144742)) (node (node (lf 8117414155484147122316) (lf 1130507970007253012) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15436669062) (lf 7305631306099873546252) (lf 15436669062) (lf 15436669062)) (lf 7986733119) (lf 1116978477548503068))) (node (node (node (lf 1204359) (lf 119852807929908) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1130525563401519142) (lf 1400875) (lf 1400875)) (node (lf 16644776148) (lf 7969885242734605287460) (lf 16644776148) (lf 16644776148)) (lf 3178821)) (node (node (lf 385035) (lf 128657491050586) (lf 385035) (lf 385035)) (node (lf 3691421747) (lf 7453115184498247565320) (lf 3691421747) (lf 3691421747)) (lf 1892455) (lf 3539327)) (node (node (lf 12416360585) (lf 1130496974085505032) (lf 12416360585) (lf 12416360585)) (node (lf 106115691323553) (lf 7305676339897124077576) (lf 106115691323553) (lf 106115691323553)) (lf 2056439) (lf 136348770959432)) (node (node (lf 14966595743) (lf 1103490770423824406) (lf 14966595743) (lf 14966595743)) (node (lf 12175328513094792527882) (lf 8781505939988143390732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3449251) (lf 1026915279751774252))) (node (node (node (lf 4630618117) (lf 8043645207327418089526) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 1130514568956166192) (lf 26941055082509) (lf 26941055082509)) (node (lf 9224371956382669815962) (lf 8191210143922015158310) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391829)) (node (node (lf 3288604689) (lf 8412697187890150195264) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503480342) (lf 5903633718300100444168) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6913040457) (lf 981879286095626284)) (node (node (lf 85232590831888008332066826) (lf 1130534357481406472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 7231979435594699227144) (lf 14161584323) (lf 14161584323)) (lf 2007269) (lf 1117012563684425818)) (node (node (lf 1335331) (lf 1130514567479771162) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 999900282278887444) (lf 7449731147) (lf 7449731147)) (lf 3293455) (lf 8043645201829859950636))) (node (node (node (lf 319495) (lf 8412697182392592056374) (lf 319495) (lf 319495)) (node (lf 846773498580074636) (lf 1130514569895690302) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 778327) (lf 972885284000301124) (lf 778327) (lf 778327)) (lf 3514795)) (node (node (lf 46732801187861) (lf 1026937269984608340) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 7453178234893030866952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13355929156955920744490) (lf 1035927979182309430)) (node (node (lf 10478164982626875817996) (lf 1130511268005314572) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14295801989) (lf 8191327221019652587528) (lf 14295801989) (lf 14295801989)) (lf 1693419988264583256) (lf 1035913683047710748)) (node (node (lf 3557138469) (lf 1130525562998865952) (lf 3557138469) (lf 3557138469)) (node (lf 102762974726248130400632900) (lf 7305766419586253045782) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3375389) (lf 9150566939844758159404)))) (node (node (node (node (lf 155659) (lf 1035933474257109044) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 1103512761596231716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1777753) (lf 6494001599448057430048) (lf 1777753) (lf 1777753)) (lf 3359031)) (node (node (lf 1155085) (lf 14227783764) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1130534362850115672) (lf 16040452263) (lf 16040452263)) (lf 15369789603) (lf 3375485)) (node (node (lf 10134659209) (lf 1103463281693196296) (lf 10134659209) (lf 10134659209)) (node (lf 864796144030826654) (lf 6494001586253917896712) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407344877742) (lf 15704580202)) (node (node (lf 2214846487) (lf 1130525562193559572) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 7010510422517748121612) (lf 40136939708425) (lf 40136939708425)) (lf 210014640521278) (lf 8486457122796149047324))) (node (node (node (lf 1335435) (lf 1117012562409111604) (lf 1335435) (lf 1335435)) (node (lf 10994736874783114616842) (lf 138001058709546) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 50033349713947) (lf 7010555472807673069606) (lf 50033349713947) (lf 50033349713947)) (lf 3211591)) (node (node (lf 81605370723245044590002182) (lf 128658296356966) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703204) (lf 5534689829625983565832) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 56631493189671) (lf 10470121500)) (node (node (lf 14563942537) (lf 1130507969201946632) (lf 14563942537) (lf 14563942537)) (node (lf 106115288670369) (lf 828759097586614280) (lf 106115288670369) (lf 106115288670369)) (lf 2056419) (lf 1117009264881107028)) (node (node (lf 12819095703) (lf 1130525562327777302) (lf 12819095703) (lf 12819095703)) (node (lf 15772377291) (lf 8781541968785162420236) (lf 15772377291) (lf 15772377291)) (lf 3211529) (lf 8412535047308448284716))) (node (node (node (lf 10000343173) (lf 100061330079798) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 138001461477438) (lf 97318390292621) (lf 97318390292621)) (node (lf 761941) (lf 8191246172719034187814) (lf 761941) (lf 761941)) (lf 3359063)) (node (node (lf 1812127763) (lf 116554004594760) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 7010438362724686807048) (lf 101717107859607) (lf 101717107859607)) (lf 843849) (lf 9060286516)) (node (node (lf 120407060603027) (lf 1103469879031496716) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 8191210127429340741640) (lf 15235342531) (lf 15235342531)) (lf 8121147479) (lf 1117019160754192486)) (node (node (lf 11208532131) (lf 1103472079396962336) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 8191246162823429537812) (lf 1728595) (lf 1728595)) (lf 3277077) (lf 981879282807144492))) (node (node (node (lf 1368199) (lf 8634103147273783115830) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 1103490773510832196) (lf 4228259887) (lf 4228259887)) (node (lf 14967062686) (lf 999907981276201030) (lf 14967062686) (lf 14967062686)) (lf 3211631)) (node (node (lf 10537312403) (lf 9150566961834990714964) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 6493974564656153624584) (lf 16711688377) (lf 16711688377)) (lf 1126030764498763946) (lf 1105992)) (node (node (lf 86322065875085) (lf 1103500665357533196) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 7453160222693544607756) (lf 1630279) (lf 1630279)) (lf 1121531563521802424) (lf 8486322014807327686684)) (node (node (lf 125905692565667) (lf 1103475378200330276) (lf 125905692565667) (lf 125905692565667)) (node (lf 117112149942421) (lf 8191246163922941165590) (lf 117112149942421) (lf 117112149942421)) (lf 3244321) (lf 12214255668)))) (node (node (node (node (lf 548899) (lf 125351037042740) (lf 548899) (lf 548899)) (node (lf 319525) (lf 134702523793446) (lf 319525) (lf 319525)) (node (lf 5973401673) (lf 828753601907441700) (lf 5973401673) (lf 5973401673)) (lf 3277119)) (node (node (lf 9887652990688889487364) (lf 128657088397396) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477613) (lf 5682227753418909384712) (lf 4362477613) (lf 4362477613)) (lf 1876069) (lf 3473789)) (node (node (lf 12416458903) (lf 1130488177992351752) (lf 12416458903) (lf 12416458903)) (node (lf 175926223028272) (lf 7305658325498614562824) (lf 175926223028272) (lf 175926223028272)) (lf 974899) (lf 16644137080)) (node (node (lf 4228112411) (lf 1130493676490096662) (lf 4228112411) (lf 4228112411)) (node (lf 5973286981) (lf 8781397853597086302220) (lf 5973286981) (lf 5973286981)) (lf 3219847) (lf 8486484144393913319452))) (node (node (node (lf 1597603) (lf 12214403126) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 1130514568553513002) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12765561280206010400794) (lf 891813892429758502) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3342663)) (node (node (lf 1433735) (lf 1035933474257174592) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 6493920521460625080328) (lf 1499191) (lf 1499191)) (lf 131407143297191) (lf 981870490002604060)) (node (node (lf 972865490509791368) (lf 1130512367248523272) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 869299194036617376) (lf 7453277314084833198088) (lf 869299194036617376) (lf 869299194036617376)) (lf 1859763) (lf 119856096297046)) (node (node (lf 1318945) (lf 1130494776270176282) (lf 1318945) (lf 1318945)) (node (lf 1663117) (lf 828747003763834900) (lf 1663117) (lf 1663117)) (lf 3178765) (lf 11543314476))) (node (node (node (lf 11074117765) (lf 1116992771199664182) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 138002266783818) (lf 103915728511141) (lf 103915728511141)) (node (lf 1810651) (lf 999900283755282474) (lf 1810651) (lf 1810651)) (lf 3359067)) (node (node (lf 10403094675) (lf 1117009263874179144) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 8191029983444245594120) (lf 100617327796375) (lf 100617327796375)) (lf 991305) (lf 136348770959412)) (node (node (lf 981870491076804746) (lf 1130494775330652172) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11953868501719538221060) (lf 7969876220142187741192) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 974903) (lf 8043555121041219354652)) (node (node (lf 11476983971) (lf 1130500274231050272) (lf 11476983971) (lf 11476983971)) (node (lf 14698586323) (lf 8191048005539336503318) (lf 14698586323) (lf 14698586323)) (lf 3277079) (lf 8043735273822407524396))) (node (node (node (lf 4899086345) (lf 119859653066816) (lf 4899086345) (lf 4899086345)) (node (lf 7449468971) (lf 1130525565414785092) (lf 7449468971) (lf 7449468971)) (node (lf 6376103969) (lf 1071975470918910040) (lf 6376103969) (lf 6376103969)) (lf 3482023)) (node (node (lf 14295408773) (lf 1053962166686400598) (lf 14295408773) (lf 14295408773)) (node (lf 12684992669) (lf 7305631303900850290696) (lf 12684992669) (lf 12684992669)) (lf 7315742765) (lf 14228217940)) (node (node (lf 88521223348365) (lf 1130534357749841932) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687883331) (lf 828747003226963980) (lf 56630687883331) (lf 56630687883331)) (lf 2056411) (lf 119857237147676)) (node (node (lf 1026915284114751620) (lf 138001058660388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9002984002601856041108) (lf 828753601236353050) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309863) (lf 1026920777309929524)))) (node (node (node (node (lf 1204357) (lf 981901273039798324) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 1103490771497566246) (lf 3288637449) (lf 3288637449)) (node (lf 66526426865737) (lf 7305703376888051138596) (lf 66526426865737) (lf 66526426865737)) (lf 3440961)) (node (node (lf 253969) (lf 15704342614) (lf 253969) (lf 253969)) (node (lf 12953460911) (lf 6493884492663606050824) (lf 12953460911) (lf 12953460911)) (lf 134155788370116) (lf 3383707)) (node (node (lf 14564139159) (lf 1103472077786349576) (lf 14564139159) (lf 14564139159)) (node (lf 106115691421873) (lf 8781397851398063046664) (lf 106115691421873) (lf 106115691421873)) (lf 2056437) (lf 116557292929096)) (node (node (lf 6375858207) (lf 134702523662358) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 909828289194442764) (lf 1663051) (lf 1663051)) (lf 3285391) (lf 11543150636))) (node (node (node (lf 2483101701) (lf 125356540198966) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 138001058758704) (lf 1417261) (lf 1417261)) (node (lf 9224371956933029675210) (lf 1071957877524906022) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260747)) (node (node (lf 2214731789) (lf 8486457142587358347328) (lf 2214731789) (lf 2214731789)) (node (lf 65425170161687) (lf 7453151213295266594824) (lf 65425170161687) (lf 65425170161687)) (lf 1108012517094375590) (lf 1116978478555529244)) (node (node (lf 972878685320413320) (lf 1130522262853320712) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5033730115) (lf 891813890416492552) (lf 5033730115) (lf 5033730115)) (lf 958565) (lf 136348502523990)) (node (node (lf 106113677910173) (lf 1130507970409906202) (lf 106113677910173) (lf 106113677910173)) (node (lf 1810573) (lf 828753600833699860) (lf 1810573) (lf 1810573)) (lf 3162383) (lf 128654404042796))) (node (node (node (lf 13221798021) (lf 981884780365398070) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580123812) (lf 138004682702958) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1810589) (lf 891817192172601406) (lf 1810589) (lf 1810589)) (lf 3375457)) (node (node (lf 12013756563) (lf 1035953265466703944) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 6493947543058389352456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 61030211084331) (lf 100064886849590)) (node (node (lf 18143888236557) (lf 138001058463756) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295802051) (lf 7969885227341442498568) (lf 14295802051) (lf 14295802051)) (lf 16712130791) (lf 85766739230748)) (node (node (lf 15235113123) (lf 1130511269347491872) (lf 15235113123) (lf 15235113123)) (node (lf 14698569875) (lf 8191102048734865047574) (lf 14698569875) (lf 14698569875)) (lf 3195163) (lf 1035922479141011500))) (node (node (node (lf 106507) (lf 136352327729216) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 1103500669249847366) (lf 11879702699) (lf 11879702699)) (node (lf 1585318752055656480) (lf 7969885257028256448574) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3375481)) (node (node (lf 10256777031044682629126) (lf 9150612001129799385178) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592311) (lf 6125057697579801018376) (lf 4362592311) (lf 4362592311)) (lf 7449960527) (lf 14630469643)) (node (node (lf 6936696433977169445004) (lf 1130494775867523092) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821735768226848774) (lf 8191048000041778364428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007261) (lf 8486367050803601473564)) (node (node (lf 6912663591) (lf 1130511269615927332) (lf 6912663591) (lf 6912663591)) (node (lf 52232775720983) (lf 828755800259641370) (lf 52232775720983) (lf 52232775720983)) (lf 3326251) (lf 14630469684))))) (node (node (node (node (node (lf 548869) (lf 105557948629044) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 1103500666968145956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 65426780905495) (lf 7453340374375221149722) (lf 65426780905495) (lf 65426780905495)) (lf 3424565)) (node (node (lf 1269899) (lf 15435874376) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 1130534361910591562) (lf 12819226795) (lf 12819226795)) (node (lf 15504023779) (lf 8781560015069509140550) (lf 15504023779) (lf 15504023779)) (lf 3539321)) (node (node (lf 12282224791) (lf 138004682154094) (lf 12282224791) (lf 12282224791)) (node (lf 105565935550638) (lf 7453223270889304653832) (lf 105565935550638) (lf 105565935550638)) (lf 16040943847) (lf 15435874315)) (node (node (lf 8117414157133615890572) (lf 1130512368053829652) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 126457193447558) (lf 6125057699778824273932) (lf 126457193447558) (lf 126457193447558)) (lf 7449862207) (lf 954848888681562140))) (node (node (node (lf 1335431) (lf 125351037157428) (lf 1335431) (lf 1335431)) (node (lf 58827026571307) (lf 1103512761730449446) (lf 58827026571307) (lf 58827026571307)) (node (lf 1794139) (lf 828755801064947750) (lf 1794139) (lf 1794139)) (lf 3195205)) (node (node (lf 647179) (lf 136354072559706) (lf 647179) (lf 647179)) (node (lf 12282388643) (lf 7969624018563054534664) (lf 12282388643) (lf 12282388643)) (lf 7449927751) (lf 85771235328007)) (node (node (lf 14563844233) (lf 1130500272620437512) (lf 14563844233) (lf 14563844233)) (node (lf 106115557171377) (lf 7453250292487068925960) (lf 106115557171377) (lf 106115557171377)) (lf 2023651) (lf 116557292945492)) (node (node (lf 10671579287) (lf 1130512368188047382) (lf 10671579287) (lf 10671579287)) (node (lf 12175328519692063694858) (lf 7305793435686459179020) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 3547567) (lf 1035922479140732972))) (node (node (node (lf 2483200005) (lf 8412580088802280210486) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786243596) (lf 1130522265537675312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1810525) (lf 8781505954281794551846) (lf 1810525) (lf 1810525)) (lf 3424597)) (node (node (lf 1204243) (lf 8486484164185122619456) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 6124994647185017716744) (lf 101717107957927) (lf 101717107957927)) (lf 843877) (lf 1053936880133685292)) (node (node (lf 10404368998033204142090) (lf 1130484879725854732) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 15235326147) (lf 7305766411889671651336) (lf 15235326147) (lf 15235326147)) (lf 2007253) (lf 1035953267681312868)) (node (node (lf 2617548835) (lf 1130522264061280282) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 7305793440084505690132) (lf 6375989319) (lf 6375989319)) (lf 3326223) (lf 8412580083304722071596))) (node (node (node (lf 581639) (lf 8486484158687564480566) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 1130522266477199422) (lf 1433647) (lf 1433647)) (node (lf 6376087639) (lf 999906881764573252) (lf 6376087639) (lf 6376087639)) (lf 3539297)) (node (node (lf 10182836931262867980292) (lf 1117009263874195540) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 7969687068957837836296) (lf 12953526455) (lf 12953526455)) (lf 131407411765419) (lf 1116992772475125814)) (node (node (lf 88521223397525) (lf 1103490769752735756) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543813) (lf 8781623031379431981064) (lf 15369543813) (lf 15369543813)) (lf 136905775325369) (lf 100066027552796)) (node (node (lf 6778363941) (lf 1130534359092019232) (lf 6778363941) (lf 6778363941)) (node (lf 102762974726248130400632852) (lf 7969849206241004863510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3522845) (lf 8486529189186280128556)))) (node (node (node (node (lf 286731) (lf 116553870278708) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 1130534359360454692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973401685) (lf 828753601639006240) (lf 5973401685) (lf 5973401685)) (lf 3408183)) (node (node (lf 24740957921293) (lf 119860995244116) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583343) (lf 1130534363252768862) (lf 16040583343) (lf 16040583343)) (lf 15772475619) (lf 3391869)) (node (node (lf 12416376981) (lf 1130484879457419272) (lf 12416376981) (lf 12416376981)) (node (lf 105015575691422) (lf 828753600028393480) (lf 105015575691422) (lf 105015575691422)) (lf 1958065) (lf 15704342539)) (node (node (lf 4228128799) (lf 1130534358286712852) (lf 4228128799) (lf 4228128799)) (node (lf 5973286983) (lf 7305658327697637818380) (lf 5973286983) (lf 5973286983)) (lf 3162371) (lf 981870486714236956))) (node (node (node (lf 1597579) (lf 1035953265466703924) (lf 1597579) (lf 1597579)) (node (lf 10994736874783047434250) (lf 1130507971483648042) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12765570287955625001034) (lf 7305703377987562766374) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3227975)) (node (node (lf 1302667) (lf 136354877866086) (lf 1302667) (lf 1302667)) (node (lf 1387172460461703188) (lf 5682263782215928414216) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 61029808136231) (lf 85771235688476)) (node (node (lf 14564139169) (lf 1103489669972656136) (lf 14564139169) (lf 14564139169)) (node (lf 869299194305118384) (lf 7010555456314998652936) (lf 869299194305118384) (lf 869299194305118384)) (lf 2056403) (lf 1117009265149542484)) (node (node (lf 14966579351) (lf 1130534358420930582) (lf 14966579351) (lf 14966579351)) (node (lf 1053962173196812426) (lf 8191264172823892541452) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3227913) (lf 8486322023603420708908))) (node (node (node (lf 11074084997) (lf 1026920777310076982) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 134703329247300) (lf 103915460059301) (lf 103915460059301)) (node (lf 761885) (lf 8781559997477323096102) (lf 761885) (lf 761885)) (lf 3424599)) (node (node (lf 5570224147) (lf 1026937269984591944) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 7231799291609604079624) (lf 135802102669479) (lf 135802102669479)) (lf 8121000009) (lf 116557292929076)) (node (node (lf 711654513434574986) (lf 1130491476795719692) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 8781505937789120135176) (lf 15235375299) (lf 15235375299)) (lf 8121147447) (lf 1117021359777448042)) (node (node (lf 11476967587) (lf 1130493677161185312) (lf 11476967587) (lf 11476967587)) (node (lf 5839167571) (lf 6125012669280108625942) (lf 5839167571) (lf 5839167571)) (lf 3162391) (lf 1035922479140896812))) (node (node (node (lf 1630343) (lf 12885491776) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 1130512371275055172) (lf 7449485359) (lf 7449485359)) (node (lf 1826974) (lf 1071965575314260038) (lf 1826974) (lf 1826974)) (lf 3285391)) (node (node (lf 14295408787) (lf 8486529211176512684116) (lf 14295408787) (lf 14295408787)) (node (lf 136352328261814) (lf 828750301493461000) (lf 136352328261814) (lf 136352328261814)) (lf 1126030764498567338) (lf 589835)) (node (node (lf 103914386186389) (lf 1103503963892465676) (lf 103914386186389) (lf 103914386186389)) (node (lf 47833655337027) (lf 8781325796003048243212) (lf 47833655337027) (lf 47833655337027)) (lf 1121531563521802424) (lf 105563585773596)) (node (node (lf 125905692565637) (lf 1130496975964553252) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311307415701) (lf 828750302701420570) (lf 119311307415701) (lf 119311307415701)) (lf 3277089) (lf 100060390408244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682888244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 138001058676774) (lf 3288653833) (lf 3288653833)) (node (lf 8120901719) (lf 7305658340891777351716) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 10537246853) (lf 136353669906516) (lf 10537246853) (lf 10537246853)) (node (lf 4362477585) (lf 5903588682303826657288) (lf 4362477585) (lf 4362477585)) (lf 7315693605) (lf 3506557)) (node (node (lf 14563942551) (lf 720650715021967368) (lf 14563942551) (lf 14563942551)) (node (lf 175926223028256) (lf 7453232278088559411208) (lf 175926223028256) (lf 175926223028256)) (lf 679987) (lf 954868683179196480)) (node (node (lf 6375596059) (lf 1130494776001740822) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 7305676342096147333132) (lf 48933166948361) (lf 48933166948361)) (lf 3227907) (lf 8634058096983858167836))) (node (node (node (lf 7158066364012550996100) (lf 116560447045686) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053937981860438154) (lf 1130522265135022122) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 122610245066955) (lf 909828290939273254) (lf 122610245066955) (lf 122610245066955)) (lf 3162443)) (node (node (lf 1433759) (lf 1053947873035092032) (lf 1433759) (lf 1433759)) (node (lf 34638307680279) (lf 828743704423596040) (lf 34638307680279) (lf 34638307680279)) (lf 1108016365720846534) (lf 1026906486007955484)) (node (node (lf 972878685320429716) (lf 1103492968507588616) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 869298094524989600) (lf 7969786148149640167432) (lf 869298094524989600) (lf 869298094524989600)) (lf 1728691) (lf 125353386082390)) (node (node (lf 4362346525) (lf 1130496975293464602) (lf 4362346525) (lf 4362346525)) (node (lf 13624713357) (lf 828750302298767380) (lf 13624713357) (lf 13624713357)) (lf 3195149) (lf 116559775957036))) (node (node (node (lf 13221601413) (lf 8043735279319965663286) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 134704671424600) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832853149) (lf 972878686393663536) (lf 14832853149) (lf 14832853149)) (lf 3391835)) (node (node (lf 12013707411) (lf 125351037157448) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 5903651732698609958920) (lf 105015642742935) (lf 105015642742935)) (lf 1925227) (lf 12214255627)) (node (node (lf 981871590588432522) (lf 1130496974353940492) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11953940559313576148996) (lf 8191237149027105013768) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986798679) (lf 8412490002516081475612)) (node (node (lf 12013854883) (lf 134702523744288) (lf 12013854883) (lf 12013854883)) (node (lf 14295916739) (lf 828753600967917590) (lf 14295916739) (lf 14295916739)) (lf 3293463) (lf 8486457131592242069548))) (node (node (node (lf 9740205138888510980100) (lf 125357211287616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 1103512763743715396) (lf 4228243495) (lf 4228243495)) (node (lf 6376071201) (lf 1071978769453793374) (lf 6376071201) (lf 6376071201)) (lf 3359091)) (node (node (lf 954848892909928580) (lf 1035953265466703958) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565801250972) (lf 7453205256490795139080) (lf 105565801250972) (lf 105565801250972)) (lf 7315693613) (lf 1106006)) (node (node (lf 103914654638221) (lf 1130488178797658132) (lf 103914654638221) (lf 103914654638221)) (node (lf 98530627489893313900199942) (lf 7010456379322219577356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 208914994790492) (lf 125354795368476)) (node (node (lf 125355399856260) (lf 1103486373316771876) (lf 125355399856260) (lf 125355399856260)) (node (lf 9003002017000365523092) (lf 7010510430214329516058) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326247) (lf 12885426228)))) (node (node (node (node (lf 1335429) (lf 1026937269984591924) (lf 1335429) (lf 1335429)) (node (lf 401445) (lf 1130512369261789222) (lf 401445) (lf 401445)) (node (lf 8120901705) (lf 882806693040783396) (lf 8120901705) (lf 8120901705)) (lf 3506497)) (node (node (lf 385041) (lf 16643981398) (lf 385041) (lf 385041)) (node (lf 12953460909) (lf 828739306377019400) (lf 12953460909) (lf 12953460909)) (lf 134155788370084) (lf 3408255)) (node (node (lf 10805747849) (lf 1130493675550572552) (lf 10805747849) (lf 10805747849)) (node (lf 106115691421857) (lf 6494019600652427411464) (lf 106115691421857) (lf 106115691421857)) (lf 2007267) (lf 9060401224)) (node (node (lf 10805829787) (lf 138001058545686) (lf 10805829787) (lf 10805829787)) (node (lf 58829979639883) (lf 7305766414088694906892) (lf 58829979639883) (lf 58829979639883)) (lf 3293443) (lf 864785690750517292))) (node (node (node (lf 4630585349) (lf 126456051843126) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1130507971886301232) (lf 26941055131685) (lf 26941055131685)) (node (lf 9224371956933029675162) (lf 7305766428382346068006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293515)) (node (node (lf 3288473613) (lf 9150539929242110165056) (lf 3288473613) (lf 3288473613)) (node (lf 11437260579116744491030) (lf 7969660047360073564168) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1108016365720617126) (lf 1116978478823964700)) (node (node (lf 1269787) (lf 1103503963624030216) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 909828288926007304) (lf 5033746499) (lf 5033746499)) (lf 958549) (lf 136348770959446)) (node (node (lf 12953329823) (lf 1103489671180615706) (lf 12953329823) (lf 12953329823)) (node (lf 120959836651660) (lf 7305658332095684329492) (lf 120959836651660) (lf 120959836651660)) (lf 3211535) (lf 136350985551916))) (node (node (node (lf 1105927) (lf 1026920777310191670) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 1103489673596534846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1826911) (lf 972881985465417790) (lf 1826911) (lf 1826911)) (lf 3408225)) (node (node (lf 14161240211) (lf 1117018059967332424) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 828747002958528520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 61030076801099) (lf 954863185621057590)) (node (node (lf 15944730714125) (lf 1103486371706159116) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 8191246156226359771144) (lf 15369543875) (lf 15369543875)) (lf 16712130743) (lf 85767678754844)) (node (node (lf 1351717) (lf 1130512368859136032) (lf 1351717) (lf 1351717)) (node (lf 981901281160872082) (lf 891813891356016662) (lf 981901281160872082) (lf 981901281160872082)) (lf 3244315) (lf 8412697176895033917484))) (node (node (node (lf 221195) (lf 14227767368) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1130525565549002822) (lf 11879702695) (lf 11879702695)) (node (lf 193520221224992) (lf 8191246185913173721150) (lf 193520221224992) (lf 193520221224992)) (lf 3408249)) (node (node (lf 10256777044238822162438) (lf 8634112174264247173210) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11732417495893667069982) (lf 6272631650169745866760) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7449960495) (lf 14630871130)) (node (node (lf 8117288054694580748428) (lf 1130500273425743892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768159698950) (lf 8781343810401557757964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007229) (lf 954848888547246108)) (node (node (lf 30239724199971) (lf 1103490771363348516) (lf 30239724199971) (lf 30239724199971)) (node (lf 48934106488855) (lf 7010528444612839030810) (lf 48934106488855) (lf 48934106488855)) (lf 3391789) (lf 15301640244))))) (node (node (node (node (node (lf 155655) (lf 981890277923356724) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 1103503965503078436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 103367511432038939215151174) (lf 8191210137324945391642) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3506485)) (node (node (lf 1400971) (lf 15704342600) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 1103503968992739416) (lf 16040452267) (lf 16040452267)) (node (lf 15772459235) (lf 8191327255104513048646) (lf 15772459235) (lf 15772459235)) (lf 3187075)) (node (node (lf 819742003734659206) (lf 1103458883646619656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565935550622) (lf 8191093033839028895752) (lf 105565935550622) (lf 105565935550622)) (lf 16040943791) (lf 15436177510)) (node (node (lf 1302559) (lf 1130514567077117972) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 6494001588452941152268) (lf 48933166964805) (lf 48933166964805)) (lf 210014640652382) (lf 8043735265026314502172))) (node (node (node (lf 1597575) (lf 1026940568519524404) (lf 1597575) (lf 1597575)) (node (lf 10994466657705893576714) (lf 1130534359494672422) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51133398212635) (lf 7453250308979743342630) (lf 51133398212635) (lf 51133398212635)) (lf 3260741)) (node (node (lf 647199) (lf 128658162139236) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 8190984947447971807240) (lf 12282388627) (lf 12282388627)) (lf 7449927719) (lf 819740903148535836)) (node (node (lf 14564139157) (lf 134702523547656) (lf 14564139157) (lf 14564139157)) (node (lf 106115557171361) (lf 7969759126551875895304) (lf 106115557171361) (lf 106115557171361)) (lf 2023635) (lf 116554004594699)) (node (node (lf 12819095707) (lf 1130514567211335702) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385788735498) (lf 7453376395475658784780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3383707) (lf 1116987273641361452))) (node (node (node (lf 4630683653) (lf 8486367065097252634678) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1130525564072607792) (lf 97318390292645) (lf 97318390292645)) (node (lf 761947) (lf 7453376409769309945894) (lf 761947) (lf 761947)) (lf 3490133)) (node (node (lf 1543675923) (lf 8486529200181396406336) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 6272568599774962565128) (lf 105015777091751) (lf 105015777091751)) (lf 8121016393) (lf 100064618266676)) (node (node (lf 10404368998033136959498) (lf 1130485979237498892) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 7453340364479616499720) (lf 13624729795) (lf 13624729795)) (lf 2023543) (lf 1053968765970890854)) (node (node (lf 2885984291) (lf 1130525562596212762) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 7969876226739257507860) (lf 7449731143) (lf 7449731143)) (lf 3195157) (lf 8486367059599694495788))) (node (node (node (lf 1122439) (lf 9150566945342316298294) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 1130525565012131902) (lf 3288719403) (lf 3288719403)) (node (lf 1827034) (lf 909835988728627270) (lf 1827034) (lf 1827034)) (lf 3359083)) (node (node (lf 10182981046450943836164) (lf 8412697198885266473044) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 8191047997842755108872) (lf 136902151184567) (lf 136902151184567)) (lf 129207851638955) (lf 12885426187)) (node (node (lf 88521223397517) (lf 1130512367516958732) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 828743704692031500) (lf 125908377182341) (lf 125908377182341)) (lf 136905708437720) (lf 8043600157037493141532)) (node (node (lf 6778429477) (lf 1103473179177041956) (lf 6778429477) (lf 6778429477)) (node (lf 102762974726248130400518164) (lf 8191210135125922136086) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3178785) (lf 9150611975841031946284)))) (node (node (node (node (lf 286739) (lf 5771952180) (lf 286739) (lf 286739)) (node (lf 3288653861) (lf 1130496976098770982) (lf 3288653861) (lf 3288653861)) (node (lf 48934106603593) (lf 7305658338692754096160) (lf 48934106603593) (lf 48934106603593)) (lf 3424567)) (node (node (lf 80999653353768227677749252) (lf 125358553464916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 5460866824533992112136) (lf 1450033) (lf 1450033)) (lf 15504007363) (lf 3416479)) (node (node (lf 14563860629) (lf 1103464381204840456) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 7010510420318724866056) (lf 1581121) (lf 1581121)) (lf 1949872) (lf 15704612970)) (node (node (lf 6375612447) (lf 1130488178931875862) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 7453232280287582666764) (lf 48933166964745) (lf 48933166964745)) (lf 3187075) (lf 1026906483659030556))) (node (node (node (lf 1335443) (lf 1117018059967332404) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 1130511270018580522) (lf 129204361732267) (lf 129204361732267)) (node (lf 12765570287955625000986) (lf 855785095410728998) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3260743)) (node (node (lf 1433739) (lf 136355146301546) (lf 1433739) (lf 1433739)) (node (lf 11363716796102272647188) (lf 5903624711100845686792) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 131407143526567) (lf 85770967367708)) (node (node (lf 14564139145) (lf 1130511267736879112) (lf 14564139145) (lf 14564139145)) (node (lf 869299194305118368) (lf 7231916385199915925512) (lf 869299194305118368) (lf 869299194305118368)) (lf 2056371) (lf 119855827861590)) (node (node (lf 14966841503) (lf 1130491477735243802) (lf 14966841503) (lf 14966841503)) (node (lf 1663173) (lf 8781559983183671934988) (lf 1663173) (lf 1663173)) (lf 3260681) (lf 8633895976193365557292))) (node (node (node (lf 13221568645) (lf 1035927976699035702) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 134703463465030) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241820701) (lf 8191327237512327004198) (lf 6241820701) (lf 6241820701)) (lf 3490135)) (node (node (lf 3422773267) (lf 1035944469373550664) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669463) (lf 7453160220494521352200) (lf 135802102669463) (lf 135802102669463)) (lf 991333) (lf 9060401204)) (node (node (lf 8043492070650799079562) (lf 1103472078054785036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 7305793433487435923464) (lf 1613893) (lf 1613893)) (lf 974951) (lf 774704901304713244)) (node (node (lf 12013838499) (lf 1130494776672829472) (lf 12013838499) (lf 12013838499)) (node (lf 6107603027) (lf 7010456384819777716246) (lf 6107603027) (lf 6107603027)) (lf 3211543) (lf 1116987273641525292))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 1103492972534120516) (lf 3154468903) (lf 3154468903)) (node (lf 14967062686) (lf 999910180299456586) (lf 14967062686) (lf 14967062686)) (lf 3309935)) (node (node (lf 10537312389) (lf 9150611997831264501844) (lf 10537312389) (lf 10537312389)) (node (lf 12953559213) (lf 7010483398720960593928) (lf 12953559213) (lf 12953559213)) (lf 1126029114627145898) (lf 1138760)) (node (node (lf 103914386186381) (lf 1130525561656688652) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 6125012663782550487052) (lf 47834058006599) (lf 47834058006599)) (lf 136905573990584) (lf 10469572636)) (node (node (lf 94569074278532) (lf 1130500274499485732) (lf 94569074278532) (lf 94569074278532)) (node (lf 9003002018649834406084) (lf 7305631313796454940698) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227943) (lf 100061329932340)))) (node (node (node (node (lf 1106053) (lf 136347495497780) (lf 1106053) (lf 1106053)) (node (lf 401447) (lf 1130507971215212582) (lf 401447) (lf 401447)) (node (lf 5973385289) (lf 8191102056431446442020) (lf 5973385289) (lf 5973385289)) (lf 3375425)) (node (node (lf 11611119757) (lf 14630469718) (lf 11611119757) (lf 11611119757)) (node (lf 11215908654132681342992) (lf 6124949611188743929864) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6778560549) (lf 3539325)) (node (node (lf 12416376969) (lf 1103469878763061256) (lf 12416376969) (lf 12416376969)) (node (lf 175926222913568) (lf 7969741112153366380552) (lf 175926222913568) (lf 175926222913568)) (lf 13651122103079349665842) (lf 105562176667712)) (node (node (lf 4228112407) (lf 1130496975025029142) (lf 4228112407) (lf 4228112407)) (node (lf 4899512329) (lf 7453250294686092181516) (lf 4899512329) (lf 4899512329)) (lf 3252619) (lf 9150566931048665137180))) (node (node (node (lf 872488965) (lf 12214517814) (lf 872488965) (lf 872488965)) (node (lf 1053936882281627786) (lf 1130525563669954602) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 122610245001371) (lf 972878685722574886) (lf 122610245001371) (lf 122610245001371)) (lf 3195211)) (node (node (lf 95668115947654) (lf 1116998268757803072) (lf 95668115947654) (lf 95668115947654)) (node (lf 30239992635415) (lf 7231790284410349322248) (lf 30239992635415) (lf 30239992635415)) (lf 1108016365720846502) (lf 1035913685262712860)) (node (node (lf 972878684649324680) (lf 1130514566271811592) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1597507) (lf 855785093397463048) (lf 1597507) (lf 1597507)) (lf 9224480056518695862450) (lf 126452897726550)) (node (node (lf 10625612834976808796176) (lf 1130500273828397082) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1810629) (lf 828752501322055700) (lf 1810629) (lf 1810629)) (lf 3244301) (lf 119858310889516))) (node (node (node (lf 11074183301) (lf 8412670160794827784246) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 138003206307928) (lf 103915728511117) (lf 103915728511117)) (node (lf 1810645) (lf 7969885249331675054128) (lf 1810645) (lf 1810645)) (lf 3440987)) (node (node (lf 14161191059) (lf 136347495612488) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 6125012661583527231496) (lf 135801968320663) (lf 135801968320663)) (lf 61030211084387) (lf 12214951990)) (node (node (lf 1286173) (lf 1130500272888872972) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 8781532959386884407304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986798647) (lf 8486276978811053899804)) (node (node (lf 15235080355) (lf 138001058627616) (lf 15235080355) (lf 15235080355)) (node (lf 14295916691) (lf 7010510428015306260502) (lf 14295916691) (lf 14295916691)) (lf 3326231) (lf 9150539918246993887276))) (node (node (node (lf 9195012228) (lf 126456722931776) (lf 9195012228) (lf 9195012228)) (node (lf 7449468967) (lf 1130534361507938372) (lf 7449468967) (lf 7449468967)) (node (lf 6241853473) (lf 7305793463174249873470) (lf 6241853473) (lf 6241853473)) (lf 3391859)) (node (node (lf 1237015) (lf 1117018059967332438) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8191075019440519381000) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 704523)) (node (node (lf 103914386137229) (lf 1130491477332590612) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 7305604284502109274124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056413) (lf 128653330300956)) (node (node (lf 125355869642884) (lf 1130507971080994852) (lf 125355869642884) (lf 125355869642884)) (node (lf 9003002018649834291348) (lf 7305658335394219212826) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195179) (lf 589876)))) (node (node (node (node (lf 1597573) (lf 1035944469373550644) (lf 1597573) (lf 1597573)) (node (lf 303113) (lf 1130514568285077542) (lf 303113) (lf 303113)) (node (lf 12691900403601495457864) (lf 891813892295540772) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3522881)) (node (node (lf 647185) (lf 125358956118106) (lf 647185) (lf 647185)) (node (lf 105564995961004) (lf 7010393326728413020168) (lf 105564995961004) (lf 105564995961004)) (lf 1099004218327990436) (lf 3441023)) (node (node (lf 12416458901) (lf 1103473177297993736) (lf 12416458901) (lf 12416458901)) (node (lf 106115691389105) (lf 828755799051681800) (lf 106115691389105) (lf 106115691389105)) (lf 2007251) (lf 125353386082376)) (node (node (lf 10805829783) (lf 1130507970141470742) (lf 10805829783) (lf 10805829783)) (node (lf 58829979607107) (lf 7453340366678639755276) (lf 58829979607107) (lf 58829979607107)) (lf 3318163) (lf 94562832252972))) (node (node (node (lf 1409392645) (lf 128655075131446) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1130511270421233712) (lf 26941055131661) (lf 26941055131661)) (node (lf 9224371956933029609626) (lf 7453340380972290916390) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342667)) (node (node (lf 2214731785) (lf 981890277923536960) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 8191020976244990836744) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 9076870067985174806694) (lf 11543085067)) (node (node (lf 50029725442067) (lf 1130525561388253192) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277955) (lf 972878683709308936) (lf 13356277955) (lf 13356277955)) (lf 958517) (lf 1035947770391609434)) (node (node (lf 12953329821) (lf 1130511268944838682) (lf 12953329821) (lf 12953329821)) (node (lf 5302214727) (lf 882806691967041556) (lf 5302214727) (lf 5302214727)) (lf 3244303) (lf 864785691287486508))) (node (node (node (lf 73735) (lf 1035927976699150390) (lf 73735) (lf 73735)) (node (lf 846773498580123788) (lf 1130511271360757822) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6376087639) (lf 891820490707484740) (lf 6376087639) (lf 6376087639)) (lf 3440993)) (node (node (lf 7748434236364146507923) (lf 1117019159478976584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 7010456377123196321800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61030076604459) (lf 100064618528822)) (node (node (lf 51129237069837) (lf 1130507969470382092) (lf 51129237069837) (lf 51129237069837)) (node (lf 125908377182403) (lf 8781541966586139164680) (lf 125908377182403) (lf 125908377182403)) (lf 16577781943) (lf 981870486713958428)) (node (node (lf 3557072931) (lf 1130514567882424352) (lf 3557072931) (lf 3557072931)) (node (lf 1744981) (lf 972878684648833046) (lf 1744981) (lf 1744981)) (lf 3277083) (lf 8486484153190006341676))) (node (node (node (lf 352267) (lf 704584) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 1103512763877933126) (lf 12819243183) (lf 12819243183)) (node (lf 6913040483) (lf 8781541996272953114686) (lf 6913040483) (lf 6913040483)) (lf 3424633)) (node (node (lf 10256777044239291965446) (lf 9150639022727563657306) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691372719) (lf 6493992579054663139336) (lf 106115691372719) (lf 106115691372719)) (lf 7449927759) (lf 15301640203)) (node (node (lf 8117414157133615939732) (lf 134702523645972) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13356253318) (lf 6125039685380314759180) (lf 13356253318) (lf 13356253318)) (lf 1810621) (lf 1026906483658915868)) (node (node (lf 88859811120685952352403462) (lf 1130512369127571492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 52232641470487) (lf 882806692369694746) (lf 52232641470487) (lf 52232641470487)) (lf 3309873) (lf 15435874356))))) (node (node (node (node (node (lf 548871) (lf 1026926274868150324) (lf 548871) (lf 548871)) (node (lf 1035927981061849222) (lf 1130525563267301412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215151126) (lf 7305793443383040573466) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522869)) (node (node (lf 1663115) (lf 16643981384) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 1130525566756962392) (lf 12819226791) (lf 12819226791)) (node (lf 15369789635) (lf 8781650087062056714310) (lf 15369789635) (lf 15369789635)) (lf 3219847)) (node (node (lf 10805764245) (lf 1130480481410842632) (lf 10805764245) (lf 10805764245)) (node (lf 105565935485086) (lf 6272640657369000624136) (lf 105565935485086) (lf 105565935485086)) (lf 16040911023) (lf 15704342535)) (node (node (lf 2214846491) (lf 1103500665894404116) (lf 2214846491) (lf 2214846491)) (node (lf 4899528773) (lf 828753600296828940) (lf 4899528773) (lf 4899528773)) (lf 210014640652350) (lf 8412670146501176623132))) (node (node (node (lf 1204363) (lf 1035947767908483124) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1130500274902138922) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232909840411) (lf 828759099599880230) (lf 52232909840411) (lf 52232909840411)) (lf 3162439)) (node (node (lf 647215) (lf 136354743648356) (lf 647215) (lf 647215)) (node (lf 100067571941522) (lf 8781280757807751200776) (lf 100067571941522) (lf 100067571941522)) (lf 6912794663) (lf 10469212171)) (node (node (lf 12416458889) (lf 138001058430984) (lf 12416458889) (lf 12416458889)) (node (lf 106115557105825) (lf 8191120055436793167880) (lf 106115557105825) (lf 106115557105825)) (lf 2023603) (lf 1035944471588290644)) (node (node (lf 14966579355) (lf 1103500666028621846) (lf 14966579355) (lf 14966579355)) (node (lf 14698504387) (lf 8191246158425383026700) (lf 14698504387) (lf 14698504387)) (lf 3178761) (lf 100067101294636))) (node (node (node (lf 9463472261) (lf 954863182198407222) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511147) (lf 1130534360165761072) (lf 103915728511147) (lf 103915728511147)) (node (lf 6241869909) (lf 7969885243834116915238) (lf 6241869909) (lf 6241869909)) (lf 3539285)) (node (node (lf 1812111379) (lf 8634103152771341254720) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 828744803935240200) (lf 105015777091735) (lf 105015777091735)) (lf 991335) (lf 425995)) (node (node (lf 120407194837147) (lf 1130488178260787212) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 7969849198544423469064) (lf 14161600707) (lf 14161600707)) (lf 991351) (lf 1117019160485757030)) (node (node (lf 2886000675) (lf 1130534358689366042) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 7969885233938512265236) (lf 7449862223) (lf 7449862223)) (lf 3227925) (lf 954857684640268332))) (node (node (node (lf 1237127) (lf 8486529194683838267446) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 1130534361105285182) (lf 3288719399) (lf 3288719399)) (node (lf 14967062686) (lf 972886383511928902) (lf 14967062686) (lf 14967062686)) (lf 3457387)) (node (node (lf 10182981059645083369476) (lf 8486484175180238897236) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 6125039683181291503624) (lf 16711622839) (lf 16711622839)) (lf 1126030764498763978) (lf 12886040640)) (node (node (lf 103914654638235) (lf 1130514566540247052) (lf 103914654638235) (lf 103914654638235)) (node (lf 1026937276495052932) (lf 7010438364923710062604) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136905708437688) (lf 8412535038512355262492)) (node (node (lf 55528894341157) (lf 1130494776941264932) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311307530437) (lf 7305793441184017317910) (lf 119311307530437) (lf 119311307530437)) (lf 3211553) (lf 9150620983040286703660)))) (node (node (node (node (lf 548883) (lf 119852807815220) (lf 548883) (lf 548883)) (node (lf 2617548809) (lf 1130500274633703462) (lf 2617548809) (lf 2617548809)) (node (lf 66526426882133) (lf 6494001601647080685604) (lf 66526426882133) (lf 66526426882133)) (lf 3522871)) (node (node (lf 9887580933094851559428) (lf 126458065109076) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362477615) (lf 5534653800828964536328) (lf 4362477615) (lf 4362477615)) (lf 15504007331) (lf 3441021)) (node (node (lf 10805764233) (lf 1130485978969063432) (lf 10805764233) (lf 10805764233)) (node (lf 35738356162593) (lf 7231871349203642138632) (lf 35738356162593) (lf 35738356162593)) (lf 974931) (lf 16643981323)) (node (node (lf 2080595991) (lf 1130491477466808342) (lf 2080595991) (lf 2080595991)) (node (lf 4899528713) (lf 8191102043237306908684) (lf 4899528713) (lf 4899528713)) (lf 3195139) (lf 8412697168098940895260))) (node (node (node (lf 1597587) (lf 105565330604086) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 1130512369530224682) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12765570287955624935450) (lf 882806693175001126) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3293511)) (node (node (lf 1302663) (lf 954868679756546112) (lf 1302663) (lf 1302663)) (node (lf 1387172460461588500) (lf 6124985639985762959368) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 135805726941351) (lf 981870489734168604)) (node (node (lf 828750302433935496) (lf 1103490769484300296) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 869299194305052832) (lf 7305703361494888349704) (lf 869299194305052832) (lf 869299194305052832)) (lf 1859795) (lf 119852807929867)) (node (node (lf 8191210140627843104918) (lf 1130493676758532122) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1810635) (lf 8781650055176219508748) (lf 1810635) (lf 1810635)) (lf 3326217) (lf 105564659515436))) (node (node (node (lf 10000375941) (lf 1053942375476953142) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 138001998348358) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832853205) (lf 8781650069469870669862) (lf 14832853205) (lf 14832853205)) (lf 3342681)) (node (node (lf 5570256915) (lf 1053958868151468104) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841255) (lf 7969669054559328321544) (lf 105015642841255) (lf 105015642841255)) (lf 827465) (lf 126452897726516)) (node (node (lf 981871590655615114) (lf 1130493675819008012) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042054213) (lf 7453367386077380771848) (lf 55531042054213) (lf 55531042054213)) (lf 974935) (lf 94568469331996)) (node (node (lf 15235063971) (lf 1130496975696117792) (lf 15235063971) (lf 15235063971)) (node (lf 6107619411) (lf 7305604289999667413014) (lf 6107619411) (lf 6107619411)) (lf 3227927) (lf 954857684774584364))) (node (node (node (lf 4899020805) (lf 12885606464) (lf 4899020805) (lf 4899020805)) (node (lf 4228243499) (lf 1103500669115629636) (lf 4228243499) (lf 4228243499)) (node (lf 6376104025) (lf 999917876880851032) (lf 6376104025) (lf 6376104025)) (lf 3342703)) (node (node (lf 14295474325) (lf 1026940568519524438) (lf 14295474325) (lf 14295474325)) (node (lf 12953559197) (lf 7231844327605877866504) (lf 12953559197) (lf 12953559197)) (lf 7315742821) (lf 14227767307)) (node (node (lf 121506572230797) (lf 1103512759985618956) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687899719) (lf 6272586616372495335436) (lf 56630687899719) (lf 56630687899719)) (lf 2056427) (lf 116558702215196)) (node (node (lf 125355869642914) (lf 134702523777060) (lf 125355869642914) (lf 125355869642914)) (node (lf 9003002018649834406036) (lf 6272640667264605274138) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260711) (lf 981884780365135924)))) (node (node (node (node (lf 1138821) (lf 116554004594740) (lf 1138821) (lf 1138821)) (node (lf 319497) (lf 1130511269750145062) (lf 319497) (lf 319497)) (node (lf 8120901717) (lf 828759099465662500) (lf 8120901717) (lf 8120901717)) (lf 3408193)) (node (node (lf 774704907278172292) (lf 15435874390) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702701) (lf 6272523563778688778248) (lf 11879702701) (lf 11879702701)) (lf 125909316706469) (lf 3359103)) (node (node (lf 14563860617) (lf 1130491476527284232) (lf 14563860617) (lf 14563860617)) (node (lf 106115691421881) (lf 8191102041038283653128) (lf 106115691421881) (lf 106115691421881)) (lf 2023669) (lf 1116998270033264704)) (node (node (lf 6375596055) (lf 1130500273559961622) (lf 6375596055) (lf 6375596055)) (node (lf 5973286921) (lf 8191120057635816423436) (lf 5973286921) (lf 5973286921)) (lf 3260675) (lf 8486529180390187106332))) (node (node (node (lf 1409359877) (lf 119858981978166) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981793255562) (lf 1130534359763107882) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410684874907) (lf 999900283486847014) (lf 120410684874907) (lf 120410684874907)) (lf 3244363)) (node (node (lf 1140957193) (lf 8412670166292385923136) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 7305577260705321746440) (lf 34638307581975) (lf 34638307581975)) (lf 1071983720075411622) (lf 1035913685531148316)) (node (node (lf 972878685320429704) (lf 1103500665089097736) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4765294659) (lf 882806691161735176) (lf 4765294659) (lf 4765294659)) (lf 991349) (lf 126450683002891)) (node (node (lf 10805829789) (lf 138001058578458) (lf 10805829789) (lf 10805829789)) (node (lf 1613965) (lf 6494001592850987663380) (lf 1613965) (lf 1613965)) (lf 3260685) (lf 125355869110316))) (node (node (node (lf 13221666949) (lf 8486457137089800208438) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 138003608961118) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832803997) (lf 882809992917844030) (lf 14832803997) (lf 14832803997)) (lf 3318163)) (node (node (lf 10403111059) (lf 1026940568519524424) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 6272586614173472079880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 61030211084363) (lf 100064618414134)) (node (node (lf 18143888236565) (lf 134702523580428) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940565910645915652) (lf 7453376393276635529224) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7986667575) (lf 8633850931400998748188)) (node (node (lf 12013887651) (lf 1130507970812559392) (lf 12013887651) (lf 12013887651)) (node (lf 14698569923) (lf 7305658333195195957270) (lf 14698569923) (lf 14698569923)) (lf 3162395) (lf 981879282807259180))) (node (node (node (lf 1138699) (lf 128655746220096) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 1130514570432561222) (lf 7449600047) (lf 7449600047)) (node (lf 193520355475544) (lf 7969876249829001691198) (lf 193520355475544) (lf 193520355475544)) (lf 3252619)) (node (node (lf 10256632915856606773254) (lf 8486529214475047567450) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211759) (lf 8781370829800298774536) (lf 35738356211759) (lf 35738356211759)) (lf 7449960551) (lf 1138774)) (node (node (lf 121506572181645) (lf 1130493676355878932) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821732469624815622) (lf 7453178237092054122508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056381) (lf 136349911810076)) (node (node (lf 1368103) (lf 1103489671851704356) (lf 1368103) (lf 1368103)) (node (lf 52232775721031) (lf 7453232287984164061210) (lf 52232775721031) (lf 52232775721031)) (lf 3309867) (lf 14227767348)))) (node (node (node (node (lf 1138823) (lf 1117009263874179124) (lf 1138823) (lf 1138823)) (node (lf 401417) (lf 1103500667102363686) (lf 401417) (lf 401417)) (node (lf 16711885013) (lf 999900283352629284) (lf 16711885013) (lf 16711885013)) (lf 3547567)) (node (node (lf 253963) (lf 126458467762266) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 7231754255613330292744) (lf 1466419) (lf 1466419)) (lf 134155788124324) (lf 3506559)) (node (node (lf 14563942549) (lf 1130494775062216712) (lf 14563942549) (lf 14563942549)) (node (lf 106115691389089) (lf 7010528434717234380808) (lf 106115691389089) (lf 106115691389089)) (lf 2007219) (lf 126452897726536)) (node (node (lf 12819112095) (lf 1130511268676403222) (lf 12819112095) (lf 12819112095)) (node (lf 12175256455500754599946) (lf 8191210129628363997196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3350935) (lf 981879282806980652))) (node (node (node (lf 2483134469) (lf 136351656640566) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1130512369932877872) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224362949183415074970) (lf 7969849215037097885734) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375445)) (node (node (lf 3288473609) (lf 1035933474257289280) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 5682272789415183171592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8121016421) (lf 11543863340)) (node (node (lf 10404098780955983101962) (lf 1103512759717183496) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624713411) (lf 999900281473581064) (lf 13624713411) (lf 13624713411)) (lf 2040053) (lf 1053962168901124186)) (node (node (lf 105563922088092) (lf 1130512368456482842) (lf 105563922088092) (lf 105563922088092)) (node (lf 6375989323) (lf 891813891221798932) (lf 6375989323) (lf 6375989323)) (lf 3260687) (lf 864785692227010604))) (node (node (node (lf 188423) (lf 1116992771199778870) (lf 188423) (lf 188423)) (node (lf 846771849111306380) (lf 1130512370872401982) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 778331) (lf 909834889216999492) (lf 778331) (lf 778331)) (lf 3490145)) (node (node (lf 1220629) (lf 981901273039814740) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 7231817306008113594376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13355938164705535475786) (lf 1035927978913873974)) (node (node (lf 18143888187405) (lf 1103489670241091596) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674949) (lf 8191264170624869285896) (lf 15369674949) (lf 15369674949)) (lf 2039929) (lf 1026906483658752028)) (node (node (lf 6778298403) (lf 1103500666699710496) (lf 6778298403) (lf 6778298403)) (node (lf 48933972254741) (lf 999900282413105174) (lf 48933972254741) (lf 48933972254741)) (lf 3326235) (lf 8634058105779951190060))) (node (node (node (lf 614411) (lf 14630469704) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 1130534361642156102) (lf 16040468655) (lf 16040468655)) (node (lf 7181475939) (lf 8191327250706466537534) (lf 7181475939) (lf 7181475939)) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 9150621013826612281444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 828752500516749320) (lf 106115691372703) (lf 106115691372703)) (lf 7449927727) (lf 15301959780)) (node (node (lf 8117414157133615939724) (lf 138001058529300) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 126457193447558) (lf 828750301761896460) (lf 126457193447558) (lf 126457193447558)) (lf 137455329837244) (lf 1035913683047874588)) (node (node (lf 127005875298467) (lf 1103492970386636836) (lf 127005875298467) (lf 127005875298467)) (node (lf 47834326425623) (lf 891813891624452122) (lf 47834326425623) (lf 47834326425623)) (lf 3375413) (lf 15704342580))))))
set_option maxRecDepth 524288 in
private def p24412 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74411b4d3b9a6a34dc52c4d39861a06d269bc31d058a0c0a69ac60f14161634512820f1282340e0328a89808e01d22ccc5990ba203da307c58d03ea09341298a37148e01f41328a89030a06b40d481a5033e2a2c4d589c713c633d402f80c10152183c6818a249a330c3415883029a07084c4a08a591a32049c09089e302ae262a307c069050e07243078202951316340fa8253148e340c4a08a890426183c5124d2b831e03da689c1651a412a2654489e31a260c0a681ca8913c6049c52c4a898ae2340c4a08a59025a2a242398cfc9a0716340fa8d03050e28941298d118426291a681c1b10b1a07d4129857706160c1c17183328b1b16340558d108b1b25c40fa8d311a52278c05c827d00f2163451b8d2b1a2202bc0d681a9034a2a2c4d589c702b2032402f8cf51a063464054826d144a080c15880f70b9a16442ec845f028134460fa8d3104fa3442695c1f51a6209f46958d119a220c1a695c97103ea34c469489e3005a1f5c4e381590b1a28dc2bb825f039228941368061006202e468180790ae215bc0d681a907562a2c4d58a8319ea03242138d2a9a671a1c2ec458d92e207d46988d2913c602e4681827d00f208e42b8856f048a08dc505802d006200fc3eb89c702b202342d8858d0bae34cc18381ad03520eac54589ab1506032421381409a6707d46888d318aee15bc12e8261010a0a0c6964d2f84c234b60e582368c4f1a143134d2b828202a42ec86870b75001e0a085d90bba16442cc85bb0c7202a4003839e9a53067c13e832186420c1a0fac1f514b1349e2ee866b0c713466064805f1a3134962bb85750102020c0bf86a89a4706d40548cff0bc934862b88d1f8106053a67cccf902b202044b84d1d8aee0c0c68bc30b04fa0cca360c52d0a42019c03482dd0f9107d63608d0903ea291c18e829c9a13067c18f830683eb343c51b81f50476282c11e897100a2020436089e31a12250468b8155012d345e02e80c11a06099403e8d17035a06a40d28a8b1356271c67a8d1b819202a468cc5bb0b7a16442ca85d90b9e050422e80f89a2f0c2c1628d1584262892684c051010215dc2ba81ed012e00b4090817d0faf069467746c1815a343c51b81f504fa291c11d8a0b047a25c40288097050e2894059805103da00b467786c1042604844a045ef8ba219ac2f746c18aee15d40be8127042625022b2c6870b8907d63eb8a59063a291c0fa856503de282c1068a250d8233ee162830a8faf07d4360830683eb34240fa46c18aca0a1c13e8a25148e08340f78a0a83eb15c436081f50ade06b40d481a5033e2a2c4d589c7019233ec5418cbf14fe10043eb4d13863e2962688c31d14b1343e2b78305810a0c12686c0870755342e2ce85f09a1306b422f8a8a9a0f09f405a4d018ae23402182c283046507d668189e3060a271c0c789ab1a0a29620f7c1ef003607d2682c2c7063e0c0a182cd0313c6061404f80990aca0c142b88083029e054c0b1815502ca006401680c3131625c401e808d0b6a16542e381f1141607940714d03830a15c40c38189138e26ac2d1c0831a0115962b287c90b45340606b815299ff1a142dc4cfd88d22a2a67dc9c713c633e467a807b0aee15d42b884270ea205040bf85dd0b3218e41cf8339076e29d267cc15502ae05644c5897119ef013c04b4cf58ae215bc1e183bf19e729fc65f8a828f9302bc058830a8b471f24143827d144a291c10985a312811f262b28303061606b40cf87c91282296418e8a470426086451285a514151f2652c89e3151604b42398a888b4b072410145658aca148428c82e70acd168e03a85290a32012c026849c8acb159420485710a52146417a849b093233d42d187c90a8e161c34b835f0b4a1f1c32c844708be11da2d1c05919e614a4290838f14fe168c1bf4cf58a5214843e684c90fce168e30784b48acb14a429085191512168c24d84990aca01643e6839719e7329c4a04cf1803a00c40f647d9809a329a344c6890ae5168e2d187d899df15c4676c08302a51f663078a890a5214844d584b50ae21f641fc8a8b0fb706b423647d9898e1f62307c2c514b1168e1638a58860b15c43ed845f19c62a2a181c30501660c0a0eac5a30c1d074e0e981d50a6933ae2a3858899d31a3430045538aa60dbc2024ce78a7e0b9c2b44ce58a7e1592671c1ad08d533862a885888c2b1854304c6990c11337e22b857e99bb114c2bf4cdb88ee1904346865a8c0703bc0be45a18c060c4c2d0861899b31a5c34c85fe996f15cc65b860299af14dc2b04cd588ca334e228857e8c8719fc32146518d321942668c4050c7e192634c8648999f19fc3014ccd853202d2665c2ef0afd332623b867d0cfe1972663c541093133162a882f90579330e29d840d07960f82660c1cb049608ba65fc087068a0eaa65ec1ab08cd32ee3168cb98cd6174265bc67f0d1d073e0e681cf0a6932d6035837c9967021c2b783aa996303541ed456b8ab215aa657c423194a32a2656c0af037d15b629f856c995702cc0df4ca9926a109c49e437f80d60cf41bf4ca780ca01d2652c1a108d1328e22c8ca185e215fa64fc4590afd327634c868899370a141194c9983a208ba64bc445085932562c38c938cf2324634c8696991f14dc2a5856087ab0f4c1ea8032991b0744140820a9917111422e83cf08553226209841b1091) (q (ReplayFast.packedGroup 6 0x1934330869e8c831a343204db3875629826d8c237145536ae2b78daa9b5f15bc43b4dad863a26da6d5c2f9107936a62a784610b11369e53083c114cd368e041856f1b4536960d2830a9b4708d4119802d016633ba6d0c19b01a2054a6c3cd871319367e0cd8d129ab7117c4e246c383461b0a675c0830ae233aa6a4c0830ae200d401b895d130233ae068816902a11a5e34c869719d517162e286870b511d3e4d984dd13810a4e1468293009e1d3c509820d042627c469d8926995332a4488429385160a4c3a786c11a9202d43e0c017194d1efe2b88ca485270a2c3a78d0f051a15dc2b78185034a06a40d6819f0a12349c1998d5b09620c0c15887bf149e295c1e1828f0526266c4db8401019236223dfc5710f821efc2318a569a8b09941338a0c8ea3017c51a8a2f0ea2065c6a24d8d87860efc6c64d9d88c626a2684c1a9058e0c2a67bc21913cd25ce06887d68e9f0a3410a810b051634242bb85751b3a366c0d281a90e9e05f407681210436087c48f891b039207b23a7c74f015625cc090897519ee367c0ac821f122d367e10f891099ef087c4834975815633da4b9c5750a3214ac4a180971ad6014c09883f30841250e4ba89731286055c4a3497382be05644b9497592ea26b40ad894a9b3b0ba417383029b370c2c17183069b3327740c489a48f7315bc3dc4d7b9af626340c3898e9b2f06144e78187031226cc36189949b0f03dc06480c512e5253e6c3894f12a536562b8856f146232fc5174d939afe00d404745ed8cee17b26c8c0bf0176241a6c5c20d0426246a6c3c241047a27aa691c20d139516ae33b85aa9a0b055c0da45958ae215bc49a8cbf1261042e0fa826b009e363c6c38d550b2a06a436182c71a0a26c418189cd061a061c08a810b123e25e402e81571a4516560278d551b0e15c44c985950312065c6c589cc9aab15bc03b807b00fa26c450681a51aa9361e0608d8713991656027899300be07d46c7826b015216f42ca85cf1b02017c2b880f908ca11845104d8f8ae215bc1e083c51b1b287465f8a1a9b1732945104d8980be02a46a580fe9b0f02fc093891e9b03030c0648d809b0b15c42008d8388da28826c0c7d7136135fe2b8856f197e0ec44b24d7d818202fc48b4d7b8312063c4d6494f8476253a6bcc52d0a42067c68482dd061535de50e84ab14ed35d634385b29ae715c42b789b1138212ac65f89be993b14542b98c9d0ce535c602880969adf061c0ac80a9011e35b62dc86850b6135ae0408047012d35a62bb8575021e04240be4d678aee15d40238049030135961e083c514ed167e31880a90b3e170a6b1c5951ac316f40544d5f8cee18aa6aec06100c6286a6adc5770a5a148416e83330605356619d840106f5355e2b8846c9aab33bc1418d53805a08da6a8c283046d351e68989d09a8715c42b783c1078a34f65208cbf147d340626e833b084e0e92361c0831a01163665f8a7a809f013c6988d0f03ea16343618a288ea3030c06487d713651b0e0fa804f0b1a0a1c2bb807d0ea21b0c1998303060e0ac41698185035a06946a146c38ea207d4027858d1a620a1c0cf86c312b134ee0258ca68d8701a411e80b50ade021c36184dd14a11d460fa804f0b1a28e22c8c087016916366988d0f050e01a42bb85750ae215bc1628d090616080c0558185035a069401881c1039205fc1d5858d0b2227444da895513da289c5228a4102b2109c11f87508b23017c6938d3b1a7a164411d823d129d34f613589dd12ce270454080c102b20f1c68d4d3b8aee15d40bf857112a627ac4d989cf146228d41208159084e1d422c6c1a90156343c69e8994809f0a1c034804f039234ec14381f50aee351c0c281ad035206940cf833306060ac42c64d4f9a9602a22ccc5990151353633b85ce8b1b02042c68d271472350e135899b13aa26dc02f80c9018203dc6a18d4b8b9e19dc2de45998b3216fa6a4c21f124d351e143808100d202d22fec0a90b820a542cec59d0bf935066a089c5032e26326a0c18f032626a2693c07b00fa26ca4bbc05103d9013e143808100d2013c05a4171810205c467b460f8d0a172a027c60f0aee0a1c040858d04b201a40fa8185035a06a40d2819f1a4e01f4138804f04060b145448d40809f27b44c889af1396281c06083c71a3602040aa8157012e013c4bb4d1b80be346a67fc0a919fe169a6a2c40101fd350e4cd8a5700be0f1c0544d3f850e01a469dc2c50405349e143806904060b14514460f8aee0a1c040858d04b207d42ba85710ade006c01680310fae350c0c281ad033e025c1d5817d02aa183c0d48d3a8c1f00b43eb81c10aee0a1c2c6825900fa09c469f805f0c1e35144da8a45148203241e3842709ba0e8c69381408bbb19ac2ee4d45843208ec2c88a51024224d22c8c27100fa15c42b783c109ba1f7c11385f50b2216ec05480c1135a109c4f0460f93da26bc4e58a0714020324060860e9a8715dc14380810b1a0964183830b058a0ccc0de80969a8328e410c89269a7f15dc143858d04b234f418582c505a6266a69ec02d0fae00c42b8856f035a06a41d58997132226344d289a90476137421387de9a7734ec4ca49f993f2246c1c489fc9a77273c51389b3146a28c4060826b00f60324307c3c7084e001a2c6c56f1a7907d62bb856f03ea1634040860f1a6a0a1c69d82591a7b) (ReplayFast.packedGroup 6 0x38446f0818500ba38140544e1184de099451d42239bc206940c2805d044634e470280a904de09c42858a669c0b028c703818500ba16f433b85cf1c2134e609d814f033602f44a583b11c262772111c1551bd604ec0a7819b030a017404480b71c0a08e4111823f015216e434285e51a7207246ec81ec9c0b02dc6f080a31c0e06940c280af00ba02342da85b30cee1a1c2e785bb01fa02a4200826f04e2297c53384b1070137866f580a31c0e066c0d381a5030a02cc055805d0ae229944f08a35017a01f41378de1015216e42de86850cee16c42f285cf1c0a03dc186830f018600040628a4502a2262414e815519d608e4046896c9bc337ac0d38a3500fa02ac2b8856f1c4a2a0465f83ab14f600bc19f83c502a229c4545815500760e241d8896d0a16378411e8a449c4b02cc2b783bd078229ec54585a589621422051c0a3034e0ac410b8a210b4a08745034e2389ba2a02051c217033606940c280b3015601742b8856f0146367c50a89cd13d638846c68a0d1b4608dc11c802d0062072c0a883ab13ce055450e807f1c461a1c2d9808d12a237cc10c8a0e9c4716ec2f380a905ee06d26c6c21713d6069450a8d9f0276053c0c2805d00fa09bc05485bd0cee18ac6c68a1d09ba289410f850b141d388601a803712a233ac4bc4e1f80ba00ec1ca80729b1b085c4f58e07015601742b8856f197e0eac50d8335067e10041b98389142d27ae2b8856f1b19028e05980ab0ae215bc6f589eb01460efc1e383c319ea365428484b114ee0eac6bf83ad0a1600bc01a8a6b147e05441ca823d02aa37824f5c21d13d5387613b8a369c27137470949eb9c3a18ac33b85bd0562066c0d2818500ba16944f589f5139601f413780bd015127e6055805d00da15c42b78a01197e0eac4fe8335067e10044fc837293d737ac2d289ea9c3b38746f582b1033606940c280b3015e02ac02e85710ade080c016803102a20eac0aa89dd14c228c405e807d04de02a42dc86850bca0be40da4e1d9bd60ac409d814f1c3a13742d2821d13d5169605980af0b4938761588e07016602bc02e8203041207242508d591c3a08745054e1d896208744fe4e1b87120dd270cc4a10409381e3618e07043e265a703c6c3034e26a40d2899d0b06381a70bc0bd1afa274270ac3c719e9384e28589e29c23118407e4e0f8ae220da706c5d1030a017422e80fc9c17160c51b4e09939e37a44e54e05830a02ac02e857101ee06d40618e049c0f142c4d54e0582aa0542701ca3b056e265a69cc185016615dc12f89cb1a720a72700c27d1b4937fe09f8ddd1bfb35342ed4d2d9b5621da2fbc6570bed27b62b789ed144e02146964dfb858e370a6f4c1cb1bd137e61d58a409bef07bc0f98df583960972318c6130c6137ce040856f049208ca6b6cd6d015137c60e581ec9bdf16ec0544d9f817a02dc4e68d9f12a137b606380c513621b0c4c94deb810a36726f4c56f010a091411a4de7851214326f2c1550369378e14d825c9a7f072469f4de180ba02dc04680731bbf16ac2da4ddd819203da1e7c445079e11742164dc580d237126edc1a51ba709f41834dd180fa08924f8c217141d053e2b08d5b029e27c46e9856f1b6f134444249f18d86020c2bb852d0a42066c6778d13004236dc1708d9d04ba1ee613d80b4829f08746ad856100da376c0a78dd105c61ee416281a51b36279c13e821313d91ee6361852d0a4215bc17087b91bae27b41488876829f356c361821d1bb6368c04185610ae214b4290819b029e344c4f881bd1bba0b843dc894f1bae27b26eecd29058a27b410989e69bb7356c2b08dd903da1b0c2968521005a07243eb82e09bb3020c2bb85750ae2006402a805102a2054c0cd81829baf09ec14e4dd584f208da6e9c5611ab601b46e882e70ade22b26cec56f1b393746361852d0a4204bc4b982da9b9f017405e8189036a03dc6a685e89b9b019402480749b9701ac19e837c9b9326bc6e3c2530539370604082531ae136ee69489b49b4319f430c4d9d83a20a0411b4d1d9362084c4da4c978ae211922cdc5f70026195c2cd489184f6080a3ffc5730cf61a34345470988d22712329c019008e060c0a846018aee046c090832c8ac3356c2b086c30ae215bc450889908ca36722b0c56f107a15443868571114234746d58daf05ea180438482e90ffe22b429e8c9711220f342238dc70ac219ec34686531b8210b264bc5710ade22842ba85190a560fbc20488990ac20f3c231867b1b7e325a384c5770ae226dc6dd832c8c0315bc68e870d1b5636bc17a85770ae2180445682e9136e368419646019a3a15bc41e82b705661544384870d1b5636bc17a85770ae218046e3889101de03ac0a889b71362048408e8911065e371410e89ae9b8f15bc20788988c0314dc2b0867b0d1a180406f856f05561ffa6e2c27b0b49347668e85710ade228422f846514c934766ad81a506160a1c13e8dc51a3a284c51c820d13e137162b7883d1ab60694185827d05160a1c2948521021607e425a88a89ab715c42b78d5b1141370e18e83029b83118c44c4d1d9a3a26dc0cf8d290fae344c01680191a6207b268ecd1d034a26da085c10b141d36fe34686529b7b152c15e8215062136ee0cd81bd029d19f633f867c8b8317040544db993721b0c4ce4db79a5234c26adc4651ab536d636189b68c9b))) (q (ReplayFast.packedGroup 6 0xe92717c06f1bd6160c64b8a349c3b09bc70e4e198b7a19dc3158335006201741c48e1906e938b64de803b071201ca715c2b1040538a671383c50786325c5454e278a161db26fccdb114ca067c4f047bd9a6e295a3b6c06f01460614059805d0ade087c4da876d147606a40d6804f132e2914284839d0192128451f838f0786100407c8cbb06f11db6037821f014626d405985770aea1ef46a18a47073a28fc1c783c3077a291452081a1076227440bf895502b21db23dec06f1bd6087c513826f014626d46938185016601742b8856f015216ec34385d90bea18d43de8a3f197e2904008839d148e169626e83a0873b15bc2d2401184de003c0088145073a08aa3dec0a300de37ac693821f144e09bc0c2805d015216f433b862b015615c42b7838f0f7a0dd419a833b1bf11ef6059856f0942128c3de42b98b062912159c2b90566327270dc5831469385e65f8a809c1f01bc6f58a2b0146349c055805d0ae215bc01c81c50026089c19a8e0989ba36ca6b2cd6514fe0ef45414e0794ca06ac4ce4ded8b7202a26c9c3b114c1353e18787ae99eb38441348a2a80df085c6a7850b00dd29de05f850b13a1088e65f8a5e80df088c0d4806f13db27b413a8277142927b6512827314cd01be7038223033a37b405980ab0ade01bc51289e3151627b451b82370396083c50549ed8146271c03d818500ba33d405485bb0d0e17d42ec81c7044a08e467c813f028600042138a831ade25861d8897080df381c6f685710ade01bc510896107820f142c6c58d150125864b08a35038e028c4e2807b030a02ac02e85710ade02a42dd85bd0d0e19dc2fa862b045613745408cbf075629ec19a833f0956386c5384961816602ac2b782370396083c503406f844606a453b806f12c202cc109820f13d935ce2138a4080df29dc051806f1a3929de1e38e0701460614055805d0ae215bc53b814f1362364c69389b30e9e02a426e8cbf075616f46b989bf066a0cfc33b89bd0c56386a6c9c0a31bd2083c4d74a77844606740378a77139a083c7044a77878e381c0c2805d00f602a403785b90d0a16c411181a90b0601ec05980ab0ade28ac1198df3047229dc4ae49618b062852037c3c71c0e061402e807b015216f433b862b0b761a1c31a85b90d0a16c4111819d035202ac2b8856f1c1e32fc1d58335067e0ec470b896100de25940ac8d9292c301ec50b895100760564047406f80f60174255837500de0e246b789609c2f01744e689db13b2384e2558e1a9c1f01ec1e3858314c2109c1d1c4dd074538162b8856f1c09383626e88a09c0f088c0ce8ded014602cc2b8856f017a02fc05b89ad13c2278c4e8894b1be60ec44e78e0593ba137421388a09bff02fc28589969bdb06ac111c223042e264a6f0c4dd1455372614d8d0e9b6306840d689d68ceb1a3433a85149b3f29946bc89e08447085c111428f938a06844d64223844603d405180b30ae214b4290856f136227346bc81a105c22854510828f1b02109c50e8cbf1436100441ac2f91069360617c8e0e851f088c4e681a1144227ac05980f51af2285405189b100f60614055805d0ae215bc1478a0d046e08cc0188239075628742138d710536283c05f82690bf935c62b88870851f088c4e681a1144215c414788711aab118c437428f816603d411189cd1af2285413781a1144227ac0dc828f141e0ca4509428f814626c403d81850156017405f85fd047208f411d89511ae2279a111c28f042e363411182b11b86284a111cd8d04460a3c10b81ad144227ac6c08d55014626c405e8185016601746ee8dcf0ba2056433589510b7e37cc0548a0d04e2142c5124d8d842e353e10f8a0e9a930a6c1974223861a088c1588303051d172e05980ab0ade07040e38db0851f028c0d880f5192e06ba111c0bd01ea028c0c2805d0446085c4d8807b1bba172c2e886850cd616c42df8d4901520a3c10e89e6851f028c4d8807b061a02f4059828f141e370414e8951047229de01a8a769a9302cc2b8852d0a5214842b78d8f13d628945108509035a0b8450a8e0f1b560e6c50e8cbf097129de0ac808c94d728dc6f48a0a92f308e411247bd8a12291a111c30d0362028c2bb857502fe088c3de807b0aee15d40d880a302fe01740c287bd1bba173c33b85db0192055409f47bd814602cc109820f1b9226d2111c0a302aa061402e89b100f603246ff40a3830a02cc05585710a5a14842b786c3034a069c0cd82171c0e028c11182e11b3e285451089cd1c4236345068da3046e08e4016803102a20eac0aa8a1d00fe1ef41878e0f141e38346f9866b12a216dc04647bd9c42367c0da8dcf0bd637b433589790b6e33ac04689508447066c0d280b30aee15bc6f58de11a92088c1df83c7078633d46ca85090962276c52f8a770a1635fc1d883ad065e097451f8a6b061e08f41ca87bc9a9301f403c807f12a634e61d88a30844737ac0cd81a5030a01741118a2b139e02f46a48d39015135266f5827704d228dc2858a269a7338146f042239a72028c70381a5030a017411180011a9203dc1378d4e844734e46f080a31c0e06940c280b3015e02ac02e85710ade088c0a8802d005e030c1d580f70ba219ac2df862d015209bc138820514c2299c25084b11ab2297a69cc19b00da02f46be80b71a722742111c19b00da088c70b81a50446) (q (ReplayFast.packedGroup 6 0x1db41d28d191396228444a89d509ba26144a249d5951610044d549cb8ae215bc532899d14ce257420083b113aa23c21d2c76d045206840cf813d016e02fc4c08985128a109c1d28a44930b25842c18983876225b24a2c9fd15050e960378deb027a02dc11481a112ee06744a280c90eda026c0518d2701660cec2138a8b12da13741d28a071b8206e46e3498194ca25742138d92928b27e41d8894492ef28d44a984271a711db611481a1033a04f405f85711bfe1db42858a451297100444a476d827a02fc11481a1016e166e2858955148a0ec46b94229827a02f405b894b076227741148339076e2762114c13d017a02dc4a583b113ba01bc6f589cf0452278c26e80bf13a2026c0518d271c0a27840d5898f01920e944e581c904a625da1d2c05d007207142cd822a845304f405e8a76827b01bc05180b30ae215bc4c0813d137e32fc1ce8e34827b26043b680a300de37ac69381850166017409e8229033a067c0d089851c1e02a42dd86870bb217d431a8c97073a15bc2b88c97197e346469b8983074934de4c189aa992f268c4c1c0c90289000e0018072874b26744d28011074908a664b806f1bd608a471380b3130226140fa82710eda34dc51442299c4e01bc3b689811c1e04f40518deb1a4e061402e80a9045234dc0fa8e231b2a15bc2b88cbf014601bc6f58d27030a017405485bb0d0e18d409e8983074a29424c1c0af1305388e4c08a4e9b2b01bc6f58a28845316ec34386350bea17646938185028606142b8856f1a3233e41148a5f197e0e8c53042298ae215bc11488a1197e346e2c18e2299f3278c67c8239028a00341124d199c3628aa2e1c5c3015104f64c0876d014601bc6f58d27030a02cc02e85710ade04f40cf81a11a0226144cf8e0f015216ec34385d90bea18d47138989197e276c2d289fd8b062a024fcc9a9084e26924edca8b084e33ca4c4ca7f0b0629ea4c2c98504de09c452f839d14cd26166f58a2b145e0e7470e4983866a0df24bcc6770b25259670e8e3c827b325c09e45a580221692114c15513b6055c0ac898312ca37044ba897913f904f64c0876d014601bc6f58d27030a01744cf8e0f131206bc6ca81f504e202a42dc85bd0d0a19dc2f285cf027a08a44d48d1913c108a609e806f1bd626044cf80a3131206bc6ca81f504e21db47078d27030a15c42b78427045232fc68d89a484532604051806f1bd6349c0c28d1b134504f6051806f1bd6349c3b689811c1e061402e899f131206bc6ca81f504e202a42dd86870bea15c42b78155027a08a453d413d82aa028c0378deb1a4e1db44c08e0f030a01744cf8989035e36540fa8271015216f433b85cf0c5616ec34385f50ae215bc213813d197e27744d2815702b226144b38dc112ea08e44fc413d827a06144d184631c6d36563b6806f014606bc69b898101660e74527498980de1db44c08e0f1bd6267c0518d27030a01742b8856f0352340413780a9131216ec34385d90bea389c09f800d0456365453d8a8b197e388a6cac9811b29383e2b8856f0a16385453d8e251c2d26260aa806f1bd626044cf81a91a0209bc0518d27030a01742b8856f015216ec34385f51c4e383c53d8a8b0453278465f815702b22a044c4896d09ba25d411c82289c1f34046cac4270b0633ce2b8856f19e534062b8856f14be299465f842714c1267e6ca842714692606051806f1bd6349c0c2805d1c4e38a44c089c7136638e413880a8930338bc713806f1bd615c42b789811142267c0d68a2b14ce38ec4eac4dd14c1267e2b88e3f0ade26044508d011c4e0da405185290a4206bc0fa84f70966227a4c0cc971c7e34047148e27014601bc6f58d27030a01740d781f5130202a413889d5019226524c0c9811c7e267a4c0ce3f1a0238a4713813d130206b44ea8e0e9c7f34047178e2700de37ac2b8856f0362067c6fc8a2b14ce38ec4ce840114c2137421388f09c7b28ac1388a6693ab01bc6f580a3030a02ac02e85710ade06bc0fa8271132a28d420084271c6e28c42e883ab0cd60cd419f862d06e60e24516499f8b7a19dc2e785b90d0a1794680876d00de028c0c2805d035e34dc4ea899f1a3306d468c8ddc933f3404714806f016602bc05585710ade26a421389a50756386419f899e9a0338bc7148e27014601bc6f58d27030a017407a81a91c0e28ac5338271015216ec34386351c7634045304e3b814601bc6f58d271c52061402e8e2f1c4e299c5158271015202cc05780ab0ae215bc1d58e19067e2972707c98103521db40378d371c52028c6f58d27030a017405485bd0cee173c4cd8e370802295a4c0c1551c5e38a4713876d014601bc6f58d27030a01745158a6713ae09c40ab8159015226044ae85bb1b8225d434389f50472163c2fa8e0e93f3028c0378deb1a4e089411481c51416281c26e89f89c37386c51b4e399c52389c03780a3016602bc05585710ade38d41d58e19067e26f24bcc1c512f138de02e80f89c5f01bc6f58e271c6e38bc51b4e379c4e028c0378deb1a4e38a40c2805d1c3a02a42dd86870bea38e411282391c6d38e6713806f06d202cc05781c10a52148425982049c6f389c051806f1bd6349c714818500ba387405485bf0cd618441b4876d016602bc29485210966082414e82b1061a0bea71ac06f1bd6028c719c14f1c631d3c4e343a589ba) (ReplayFast.packedGroup 6 0x9e41d141718ae215bc0428de10e7d05763a88a15019f15c4294852106d212ac25e889e819b01bc2b880cd08da15c42b7850b1c2a2a2c1e283c11c2e2622066c0390a1629c40c8807b00ba142c4f680a9000615c42b780cd06d232fc0ae80cf1a362282067c06b00de033a0aec19100f6017405485bb0d0e18d42fa85d9000608ac0088cf2819b27b400185710a52148425e8989019a12ac44f40cf8b06272c51a40cd8b761a1c2fa85d90322000c03d85710ade2a2c481822b038e22840a18145044a227c2c08cf9018e033c066823909e212a464e898b02ba05c44b8401180220e7a659c62914eb1a1c31a4001800205124e5c27913950e8e1d18a2a94e328842c18a2494d728344b08950947f25744b08a2a945b02a46a580f8940332944eb49838ae232ca4a2c2b70f7b137441e47b980d21ee2051c5290a4215bc05144fb8bb217d431a84fa873b0a241ce45a5861e21da27dc19100f61692051c27f0145000e01c8002845728dc0428d9d144a083c53541f184d209cc507410b850a29da01cc57100de11b2001cd4f0072042c0f8800314ca08ac3de400389f601ec0c8800289f702dc4c14003951609c42b78571197e29ec1e2805d015216e434285b1000629141d884fb12d9000e2b78571197e28b45458a7b078a09c402e80a90b721a142d385bd0cee18ac4a28a8b14f60f1402e8a210956000c1ba41f18072042c51a80871b3a288450081f0945b15bc2b88cbf14f60e241d68a70940301bc13c89848217353c01c8a8b1502042c05f80b7148a25b44b08a3509ba280250bc4a3115128062b780711109267e5108a8b0a5214842b78a7b097a260625588a892c309e46f9410b9a9e00e4540810b14ca25843deca210f7a013a4b0c039045707c4037827d1a720c1a085cd4f00722a2c1e0807b00ba064413b80a90b761a1c2ec85f50c6a042c6f585a51469042e6a7803915160f0403d819100ba09dc05485bb0d0e17d4510810b146a13740e3822a821700e45108d4f15160f0403d819100ba09dc054810b03e3084c522410b810a16e434285b1007201ec2b782791be608cc4b682391a6d00e66a7806f140200e408581f112c202dc4c082871309258601c8d4f1402042c0f8875104e238540c9807b00ba02a42dc86850b6225840278a3b09f626024b0ca0102162516037827b130907c60c9807b03e209ec6ff81f104f6160c70a826f00ba02a42dc86850b62291c4b084fb847a34da085ca011a9e13ec4cf810b016e260413e8dfe8217353c50084fb133e1d4404385710ade0eac19f833504c632fc70a819300f6017405485bd0cee18ac516827d128a285c255810a945b353c3a8805d1a0228547098a5c933f021c2b8856f07560cfc19a8263197e38540c9807b00ba267c05480b70b0625824cfc5830b7a19dc3158e1500ba29fc53a838908c60dca085c10b1425251650d8213147d13ee50081f18ade15c4043806f128900e62b78a011a9e38540c9807b00de00e43a881f11bd6267c51582870616364c15882d3132a03242008d8909f622620f8c03903e228b41418279142a299e1098a3a945b07c450085710ade25de043823700620eaa3a8c1f514cd07c601c856f0ae2280465f8d4f1c2a064c03d805d146e283451582750ea2364c6b181f08ea300e4515827d192d07c62e7806f06160ac43a889951a1228a201cca01010e353c70a819300f601742bb85710ade00e413183ab0062007419a833f1a2237ac13d899f145a289c01d8389017e25dc05480890b72097434285b10c4202441a9894f092207c2688c0391bba09e46884dff876228f2688cd4f0b0634445124ddd9a9e382a01cca01010e353c70a819300f601742b8856f1b2600e40348deb133e387405483ad145a38641d54d93810e01bc2b780b7140e25da01ccd4f05ea27b45008e15032601ec02e80a90b721a142d88583007134de01a80908073021c03d856f146e08cc11b82390396282c1d88039012225c2500c427140234dc530828704fa365269bc4271a9e35fa500cd4f084e2a0c5008a3104e238540c9807b00ba34dc05480bd017e27745208d290b06298269bcd4f084e064c037805d0b7a19dc2e78d7f14c20c2c18382b11b2634dc50e4a01884e28026caca1d04262902500c56f010a367411b8a1d0396083c5004d938426294418e8a409aff160c5414d73842628826a7c45f0a16087c5224d39863a295a69bc2d31bba27e250bc05d0786358c50b4a3d817e02dc4aa4a1780ba18ac1ba8389142e084c51e4c97944e084c50649858ae215bc4c24a778ade0214503c2370046272a4b3c96704ba276611e8d4e9397021405a4001800201ca4c2c087128b0eac01280b4912b08ec149459b851602d21d2c085050a02d2114c0850ade0a1411b80310ae20eaa09ec5290a4215bc0428d9d050a028e25c850880df028c09e80bf016e01bc4da89470762142c71a406f827a02dc05f806f016615c42b7822903420e946bf859b0eda251444a8a811c1a2a2a44ac59b0ae2118444a4945816601bc09e80bf074a1db411481a1033e37ac68c476d873a142c51f459b827a02dc1d28d7f045206840cf80bf1a02166c4ed89fd074a08a40d0806f027a02fc05b859b13b637ac4cf842709ba04f40d080b712da15bc44283b7072a29c21d2c2290342067c0ce813d016e01bc6f585710ade)))) (q (q (ReplayFast.packedGroup 6 0x1d3c26e8751051218d41d581970312280453243ab80ba0eac0544635877a0e7452f43ab80ba16f433b85cf1c5603da09ec0cd14ce00e6066800100de15c401c813d1bd61d3c1d58c9d0ade15c465f8087000201bc538856f0ae2021c037863504460004037805d0ae226d44c68d27138e02fc1e280a90b7a19dc3158983066a0cfc4de838906e6100438446358002017436189b51a4e271c05f83c5015216e434285a713060cfc71643ab80d20a242c8413d819a04f401c422382a600bc1d5413d800201bc4c1802f19de3472085c46d150100e631a80391bd60334000814f043e1cf201cc00100de15c464e80cd044600e467c88f0807318d44f680cd12f600e4110873702160f0409e47379b4608e403f8571010601bc0a980c31a42055451e86c300ba02a42dc85bd0d0a19dc2d885cf0e6e084c710808d12a2093467b473780ba265c4f88a0e807328dc01c89ea844718d40668001029e1cdc6f58a7b0d8628f4527857100de3874234822291f70c3c0da422394f615c4041806f02a6030c36183691aca00040a7805d11f601fc05485bd0cee173c4c4822309ba275407c422380ba088c51a4989947226aa47dc05d14622694540807d080228b239eca41144e1374523473799ea15c4037846d0c6a27b406688fb01061b0c51e857100de054c06183691aca017439b80a90b7a19dc2e7898b0c6a03344f688fb0d8615c4041806f02a6030c51e83691aca084c39e47378a420da429484bd00fe2a0c4d28a811aee100439b473d9482380c4cb873d00fe362247dc001138e000401c88fa8c6b00040378635131201a4144839d137e342604180b4931303346c6497b8002347231ac06f0ae226240418153004218d414480b48c6b262467a80cd147a18d4142897b1b2933e61098a1c99eb00040378cf38ae232762368070947b01bc05e80bf1a8e28f24bdc33b077a01fc0f88571010601bc0a980c30d86017405485bb0b7a1a1c33b858f0b9e325c4bd898b9326361407c497b8ae2020c037815301a2030c02e81c7002600dc109897a8c6b15c4041806f0c6926260668001043e26d23a7ce1119ea289a066c001029e01bc2b8856f0a161d3c4dc87510106054c0178e090e9e033413c8a2a8e9f142c03789891bd609ec39f874e9313000403785710ade26244c58087197e29c61d589bf005e054a4c5c9890a1627b4037857113161cfc2368279000201c44f58a370573160c15c4a378ae2020c037815301861b0c000814f00ba01fc1e084dd141a265415b80f70ba219ac2df80a9017a02dc4e78d1312a527ae00080710ae2020c037815301861b0c02e8a37151629c403e8e150ba219ac2df89eb0151262e000806f137e29ec03589ca931301bc2b8846d0a16000403785710ade262c04383ab005e33bc4c4498b8a160da44f68001029e01bc6b2898b0e7e09e470d807d1a3615c4041806f02a6030c361800100e226ac4ea8a25056e36244f5c0bd016e27aa39fc5710e7d29ee0008e32930b26546e789ce8e9f00040a7806f138e26143a74a77856e1662538c05d135627c45124a4f832a26ac4d28a3989ba26524f8c2b701ed27ae4f18d1312e1271651b84ab1419262e0008989938e23ee2c189c48edb09cc506473f810618d60a9802101690e8e31385a6819b000403785710ade26e451580831aa6054a038c195033226a436189c4809f28543a885710a5214842b784bd14be12ac47d400382220b82000c001000615c4038887e802334cc3144001819a00041d1801103ea013c08582131b1d0e8e00080cd000615dc2b8856f0022385408583a3114213e45458ca5065e278c2ecc30f10e10e8e00080111c2a00e45324011802201bc6ab85d91ae60e8a2ecc0010746084c4f5458d847a1ed21d1c0cd000201bc1d188f1077e1cfa254cd811ae10e8e00080cd078600e452242b98ae215bc2c6413d946e02146ce8d148217350c5234001843e0002067c57108da3462008c28907450006066800300de15c42b780010022291c06788f102163834513410b850629da067c04f141e033c52340118002033414580110eda27c2008c06f051615bc284830b0a5214841b484b9058a28e2000c0cd000200e415c4001819a28ec0c880111bd60a243b68a27071e0002008c0cd14760644001807b00de01740f880a90b761a1c2ec85f50c6a04f4478810b0022289a09ec0cd14760644001807b06d204f45138001028a0e3406380c90951240e15b883691e315c42b78d3c8e7f355c52242b994760ae4523400180f601740668e11015216ec34385d90b721a142d3800300011cf65228401132d16066a2826d141d12a64cb8a43021a25ea066c0cd04f60e8e034800300de15c437d80b4845715c42b78a7b146a2a2c65f8e0d1501089623088f08447100407c41718322064c532415d9aae2a02066c0cd04fa01bc183831d0d82000c2b8856f02ba261428580b5143a07d4042873f09ba28320aec0cd0006142c0fa827d00de0c1c18e86c10ae215bc0ae8a4f197e294405a80850e7e1374514415d819a09f40378307063a1b0400185710a5214841b480a303ea12f4255873d0169033600185710ade03340b8850b1b4e05741114171819a01bc2b8817108da29920b8c0cd000601ec037805d0ae215bc0c9850b13da1d4405485bb0d0e18d40ae8a5f00d632fc5308171016a) (q (ReplayFast.packedGroup 6 0x36c45448061000224a403d895d017202a42dd86870bea01d4113804b047e27d20d7c19d0356174a07fc1af000224a40938a4881eb14b4290850b01ea287407f82e1134a0adc0fa422192f208da0faca830a5214842b7883d09ee12d441d40ff81ea00041d5893481eb142c4f680cd016602ac2b780f5034203fc6f48961046e25e403d8001123e250448b891b120e01841e0803f038302e46b740ff819a03d40d0852d0a4203fc170850b015e0ae4544852d0a420b8415c85770aea15bc0bf81f5038213746d5877510ee18044a141c1944a278c4b881c1135507d65068953132a273c0e0c2b7021705643b140f58a5a148407f82e10a16013c1b480cd016602ac2b781af01ea08dc4bc822281eb386c47880f481ff142c0278369019a02cc055856f033a06ac1118d690216006c023823701fd042e057807481ff15c470d80ff0456160c3b8876d13c503fe2b7842713b627844b684dd02b21dd207ac5710ade20f441b84dd13b5028e15b80c904e601842b881c7106e07f423180ff0be1013e03d80cd030a35740518d6513da042c5308a150ea2297c2e5833b0956013c4ce80c901ea13745158a3f1bd227d401f80130b1e1a1c2dd86290152356405c8df881eb148450a80a30ea2297c2558529097a15bc454404f942a028c3a88a5f0956148429484bd0aee15d42b880f5033a381c4eb8427009e13745158a3f12c205640bf87908217148406680a30a5212f4296876b019a028c2908529097a357403d80b3015614b42b787bd05c221640d0897b03ea08846f48233046e08e40e087070e6e286c4c989cd14d6279c19d80c902b200fc05c80130216023239bc2b704222642383c83b0e6e128c50d41f58a4214a425e856f03ea1c1c50d8a0d09ba285a4bdc5210a5212f451289ab14fe0adc253883a90b314b429087bd05c2033405181af10b2227c0dd84a88f7b148406680a30aee14b40ce81ab0446045416c832d007212a23b5ca1d150635dc3de82e10ed626923dec1ab13f907d62b787bd03e90ae600082b9124125e60118903803601d2066c0cd0ade021413c8a0690b3148429484bd0ae221645128a1b1442109c251886290b315c4481886310b212944ea8a7e9207109c5458737894a20ea111c001128205c62c1893c821725e42da40cf9ada0242066c0cd019e33cc4dc40cf9aae05c2066c0010ae2033428584f9019e088c085892914c21d4426e8a49024e11b42e9c00112520da403585710ade340403a8049008e359c4a18792821715c439b810a81ff195c2e980fe8e6f14b429082e10ae215bc39b89031142262426e82b71449240e39b857108da227a478c89f045612a42c1832914b1227e21389f9056e288239bc5710ade20dc41e842709ba33f2111c0cf0a161484294856f097a1cdc290850b0a5212f429680cd05c2088c50e89a5150635dc3b5c2b71075088e067850b044613e2384c76305f21daa383c56f056e268c4d5898913010ae6000856f123e243c4a2894083eb14a42908a2f097a271441d413d8a5a148417080010ae2247c48789291952240a066c0cf0a1607d408780cf0a1613e43848d5706d207d406685710ade0ae453089d71a021d4426e8d69027a1e4c0ac895c8573355c1b484f91a4e227c15c8d570ae215bc1e084dd0e0e228421384fb13c21a1c2dd80a9017204f44b6489f9aae0da42b889e313b635a409e87710edb05644b847098a4214a425e856f0e121cde5308a1514be1d4425584dd11511c262b8822302172a0c2c1810a844715c4236822309ba160c4cf42238a4214a425e8a7f1516109c11144f99c62356a1d5c11514a1088e2b88583113e129c51241f5800215c42b78935128213744508d571951053e08a8a56819f142c067413d808e019c03a40cd819a09bc1368a14819b1db4515406f94a200e62138a568003033401c800100de23c2066c0390e12000603785710ade00040438222800300e403785710ade04f40418153005a35442b8813d010601bc0a98019005a1b0c06680390002053c27c81f50e7a0eac6898d31052607b44a745c98cd617221d5c3ab0002053c6cb84dd1b3113e601c806f0d8615c41458307061635e418682b108da15c4041806f02a6030c69081550d860eac27c8dcf032e278227cc98f031a26a21d5c3ab12f601bc01c84f907570eac043806f0ae215bc111c22302790eae01c83ab00de0a1c0348d090e6d25ee037803911e30a1c39f473780720eac384c06f09f30a1c18582c5000226da1d5c0390a5a14841d584f90d8628f42c0cddb1c020c7416e44f9817e02f401c80011b7626b21d5c03900de15c429685210ade0eac131830706160c3415884f901061b0c69081531af20b740aa802d01860c7411b8581130913e601c806f04c60c1c00089b104ce36b44da43ab875600e4000814f0e1213e40fa47098ae204f4041806f02a600842cd8038875700040a780cd007204f41d5828305161cf40fa8c9709ba33e21d5c571010601bc0a980c3005a34840aa86c3007201742b78307061635e411b830d0562261403e80a90b7216f434286770bca173c0da80f7131d04f64bd80cd80720004037852d0a4209f4183830b063a36d416e4039800201bc2b8856f007226e40418153005e36cc00080391b7226e42b8808300de054c0618021005a033451e814f00fe04f450a8deb1456) (ReplayFast.packedGroup 6 0x16e42de86850cee17942e78171121603446f2815082e3031407b404d809a09ec001817103361cfa0b8c04d000605c45248001125201a44eb827b025a298c0d7847314c905c60268171000604f607a813c82e3013413d806900060004285894102e206be04181a70169013600180830ae201340cd8153005a06bc110c56f1ba906be001804d0d8614b429082e10ae2020c0cd8153003204ec2b081af194e06e2066c0cd133506e60008926835f049c000893502bb248426e850b12810136001804d0002053e0858928822328a426e8a58809b000c361852d0a420b84026810b994e03d602480830aee15d42b88652819b0adc50940a380be01844c9404d82761584000891f126a245c030827300fe062c2858941078213744908da31bd2258411c891b120e02e401f80ce8007000c6f5804d138213e41ce89bf077a0cec05180cd1bd6349c4dc89ad03160e744df8063136609bc4da80c1015216f433b85cf0c560a24000891100d214b4290810b039203d4101820505b6128408b837506f610444e1410b936a086c4d740f5873a26fc03182890002244403481c90406048408a82b11b0d028e02680031bd601be28584f8809b01bc524806f01460132037c04d021603d4093810f0a5a148416d84a90f7e01ba07ac04d021603d4147410b821603d402680031bd600042bb8571124604440a781af10e20a443da892704b207240ae41af800232ba0a7c0030aee0cac0ae801b1bd6053c04080690aee0a240ae81c904b2025c0dc80b482bb00041ce8931051201a42b8820305921efc4878ca9129624f20a7c001124615dc2b8825d194a08aa088c00112821efc07f410b800601340008deb1242049c514404d800637ac6938069000215dc2b7810b009a24a45308a3b145604443a884dd00ea012402580471ace09644a789430ead044651d89d70182061c00089291bd61d3c2b78289073a18d452f8063067602a42de86770c5614242508375070e1f6452e404d8aee042c19780031bd601a4000804d022224d209ec06900e90136001810b0aee0cbc09e806900ea15d4023804d077504f66f580011246245c0a7813d061e0e7449883b710d60e1c496410b800601a400085290a4209ec28580f5021624a207ac50b000609ec03480010a52148407a8935021706bc08540f58006142c07a8069035e09ec0ae41af80ea00741be415d80d214a4290810b8966240c10240f59bd6259413d806900021464294856f128224841e084dd09f61a1c33480f512621404250820506fe072449684991236125445240f58782128c28040cd936e00040938910809f021464d4003809e000c4d889b5000224441068d3b135d028e00081271251000e001804f142a085451d40038ae203d465280f5000600040854003814603d4027800100060ae449e40038a5a148421380cd000612a207fc00102e1028e02785770656028c07a8127044503d6051804f0aee14b4290832f02ba03d450e8a4113ba0c3c6bf8a8103560b840d789a481eb057405980ab0aee013c19780a30ade03fc0d58221046608dc1d5824d01ea273469189d081eb08e4296852105c212a4212842903e2064403d80f5061e03046d7839b05f6136c26b84631202264c159882e88c701842fe42fb944a083450542218a5a14841708577065e07c42b7822105f627344e789e3128a263a17dc4a9032201ec18780c11b5e0e6c4c4805f015216fc335861105f613740d78a0c85f7064451282b705f508862b7873d1a59057605182211afe05721d5c0850aee15bc697823283eb020405a413d800215bc4a08921122e13742d2410b88c624d2051c04f0ade028c0428285046e072c011801b01ea01d40008d8b123d03d6011801b000201d449140a38322013c29685210ade03d405985090942042c50e8a31027a06740d082e1134a028c540413d800224d40578577065e04464ee8a890221042e07a852d0a42042c0ce81a105c204f40948ce5037612a4213889f150e322441f410b81ea02bc02785770a5a148419780ff03560b840858a890002247c4918917121e0c3c0d7c2b7105d042e2bb804f065e03d407f81ab0aea09740bf81af021608544e689d912a1042e296852105c2283c4e88e03021625520d7ca27042a28320a7c57704ba000449081f5124503fe2bb804f065e03fc0a78a21084e06ba07ac04f000203d449a83ab08c7049c52843ab948215dc2b8832f13ba0c3c236857110e235545404111946229042bb896681eb013c110811101ea15c465284270573049c52b428f8aee049c19541118ae232940278001027a32a408880cc845700042b88ca90b1a241a110c04f0aee15c41978221141e27341878871084e360a110c57108da053a0fac001122e2764483414f80c215dc027832f03e2064403d856f01fe07d40d7842713c20c3c0608877073602a42df866b0c220bec0a7889e835f15dc197852d0a4206ba0fac52d0a42291421381af819a12a408a82e081ff00042b88923122e32a42ec40f5824e03362bb852d0a420b6419584a8809f15bc06680ab0166061402789b9138226c403f806104e6142c27c89c71bd2258411983c1135e251c11c803f019e02e42c1828e809f033405980ab000215bc07a8929009e0884515404f81ea142c6d3875113da033450a85cb14c20004494804f030a02bc26e81af01fe))) (q (q (ReplayFast.packedGroup 6 0x331a325c27f0539191603381a9016918f60c8813e8c6b09542bf463384fa06b405a462b835a166a311c1a900ce166a30fc485085118762ca85b48bc716ac2ca8d4d0bc601ca309c03103e518461548ce90c2e0c42306c2570afd181e29f857e8c030f7c07245fb88aa15fa0b9c173012d17d61dc857e8be303240c385b50b6e353427d80f7036a0ac418683008bd70cf41b345e381ca103407c45d989da1634189434386860d0429a45d7833e06fa2e9c6090bfd17462d48d75011d173e22c82df82e615fa16bc2d70a4e0b7a003c07f000d033e03c80ce8b970efc6ac4171831205c22e3c06b016916fe0c48e368b7b01e469b45bb800232a22dcc05503d901ce02e8072827f01ec09f409180f20242113c07d044d050603d8140828b01ec0a2437780c60dda1bac06306e9023603c808c874301fc1d0437380c60dca1bdc06306f50de60318378828701ec0a141fd80c207f207cc05f01f103ee02f80fa81fb017c07e40f780be03da1cfc07f073d023e03c808e855b14f415642ab8a7a0aaa157c53d055d0f9629d83e487c714ec1f142a98a7a0aa21f0c53b07c116ce33f864a8b4b19fc30644e98d1a13a22cbc68d0bf5127e33b849e8b2b19dc2e345938d0a37b224dc6850935163e34286328b1b187c30e458b8c3e181a2c0c61f0bc515ce330865e8ad7198432245698ce2199a254c6990951159e34c86648ac3184c33745198c26193a28ac6570cd913ee33585ea893b1a1c24e44f98d0e188a276c6950ae513ae349857289d31a2c2b944e78d2215ca26dc68f0ae512a633985148027165c009449f8b26004a24ec58f0025126e2c580128933032402f8d2a819b061c066449580d22242231c53f0ad511060428cc0887f150424d420380d2080a21ec56f09d1082e034820a840f01a4103420580d20812104c069041108de0428236845f02141174231810a08c2119c085046510ee0428c98846b021411a43ef8a860fba21cc571087510a62b784ec87eb15c421e43f38ae210fa1f8c571087104160338104812f020404b43ed8a82127a1cec54109390e6e2a183f48707150c1f843818a860fb21bec54307e50bee2b784ea859315bc27342b98a7e159a0a6c0830299052e041814a82a3020c0a842b38ae2110214ac06b070100e61cc8038851f00042ca422b8ab23392112c3451969088e0348c8c844300044a041f5800224f20f8c001127106be000893482f700044984179800224b20aec0011245054e0008920829f000448f413d8002246a088c001121d042e00089068213000449440cd80f6031c0ab813e81530bb412c407582f615f40bc4071861e0a52037c06b070501360d0846a8073000c296852100721b0c2c04039800601341818dc9009a00e40018dc300ea06e201cc0711ab6000c13e804d061606b40d48dc31a520bd42bb85750ae215bc0bf80390f260894037403980060c2c0d6803880eb011c3e4807480e301340018dc3015228a2037cd9f02b225b2026c00304fa14b4290804d05ba06a41838dc9009a01bc00185210a5a0b743608003035209f40fa406f80061484296804d05ba06a46ab806f0aee15d40018d2902fe0334290852d009a0b742b8810b00e204244f040718aee15d40bf857100e2042621386b10212250a038c07112d9042e00185210a5a013416e81a90d82341a07ac6130c79033602681b880e30564692404d800634a413e807f063a37ec1838d7b015606b402680cd000609f418e8307015e01c4544800304fa0c7414e85771a76097a038c071000609f418e8307035a34a4000891f195203d40008dc70422246a07ac001122e356c2bb85750ae215bc0bf890702b21e4a038c04d000609f418e8307035a02ac6948dfb1af601fc03880cd9bd2258468782210472006c65380011222245c654891b120e032401f8159017202340a085b101471a142eb4071800609f418e83071a5201c40d680a3015313742858d348147273c51a812d08e628ca038c00102b90136001827d063a0c1c0d68dfb0ae215bc4c689f900e2013445040718002000c6fd890f04fa0c7418380ab12f20882026c50b1311000e09e8a51000604f4524400380061b0c09e80f5033604ec296852105b615840268deb0ae2020c0a98021005a080c1448110809b000c09d852d0a421b0c09e82db0ac201342bb832b09520e6c07a810b0ae2020c0cd81530186344c03f8519014603340f88ca5025201c42b4899b01ee174433585bf0152053c05d8958829f291452183f91912217a09ec04d0006000407a8127126a24a4085c07f033634840b181551a261b0c00085711246243c6c88907121609a402f8195007a042c04685b30d0e16ec05483bf194a24f2085c001047208f46d1892081eb042c07a8003000204f449440f5821601a4001814f000224d407a8074829f042c001804d0aee0cbc6f5874f027a01fc3618001124635f4487891700be0654187814f121603140d781a7127a0efc05485bd0cee173c07b80f90562117425441af80021b0c487805f00fe15c46908155036a17ac33585bf01520efc236893c829f000449089230aee33ac483825d047a1eba085c0030002053c0018001035e042c49a41af80060134361852d0a420b842bb832f021612a409d8561073601fc0f886c30146020c0008571123e248c6be890f122e0adc0ca830f0152) (ReplayFast.packedGroup 6 0x114432849d98a8e16124ebc3a90591275612a829c93a3106c2088738939f0ad421049cd99660e7a4e2c33b073d1946057802119d910b61e683e10c7e1944066842c938711a40fa49bd8cf633a415449b9936e2ab45468159155526de4db8a9302b62b4a4dbc15f02ae2a424dac08f0c3b187407249af8c82196c22484788aa70f2c2a949ad85da0a6c19948778ab60b9415c471d87960f82308c2a10c2119b619b866c8e37079457c46dd80d601a40328b111826086461546d78816105438d42b58e260ad2364c06b00ca2d8c2558b588a8b0bbc36542b58a8a1b5c0348c4d056a085c36446d78a8a0ad4364887700d601a403386dd17b22fa41c682e70dae08ac38e49ab89f20d4236ec2b507f61514364806900d6085c62446c980d6019c0328b6115a20fec5ad42b590ee02c405789ab056a0ba417383090d921b7215ac54510ee26ac15a82e50dba07e41158734856b019c43b80b1015e1c5415a82e706121b7417c8be4856b1c5443b89ab05ce1b743668213041e0adc15a8610935702c4057806905d20b9c38a83090dba0be4620487780ca1c4c59f85450e26019c0358c6f18d22f7c1c683fb0e351c6639a81f90db91c4e057846a8d9715c466946c980ce019456882b71691196632c8c490946313a32cc4a7094a321a2a2c40900d601a420f854505d2158c17386c90cb21c6425d84f50aa2161434f857308ee112438986cb0dbf0be44d5465980d601a436d86dd0dbe11242a784bb08ee13d443b86588a8b02bc23589ad083e102415c85450ab226bc374836f0e0126be39a8723089211dc32c8c91094616124d6c06b18d126ae150855119c21a6c34e8ce90b4a0aa410882bc93530be467089a586221a862c686a093470bc404a8260913f0bc444f499f95ce0854574499d842e087c604499b9562085c5db499799b60f8238fc213041e305a38ec1f90e3d1c66364871f0e4e1cd436f84490796155c23b865b0cba19042d983e1070e1012364c6c909921c6a364c4c90e32112423b83cb0cb6197467486410b660f842a9834d0dae1b2415082a903b607941f6871c932b120c25c499388ee192432c49418af625024c0c337070a0dca4bdc01d004a00ac01883d507052576063815b028125661d085010a2a18ea0a2c4270289254602f81970b8124d613681fc8a1f143c28889508c8711243214441890a187c22082c88857111422f842a8fff0bc404a825c848713cc0f1829104851bde17c83128de32c2c617838918611afe6118c3309ba30e2354c9350d521c4429b86d50d7e25644ae87ff0892111437889470df51aa635482b9015a15644c0897b08ca1bdc38284610e1a142427b8c7292f7021c042897a932311441fa498f88be1cc24c6c0870106114c1fa498b8ab20ae24c4c0ad130b00a410149818156021c041852508d60aca4bdc523085125e627a85868edb13a43b649718a0614324b6cbb3176205645b249678556162c3418cd692cb0204042825c8d531aa435f893585da24d24b0c2a105551aa617487110daa1aa4177895d12ca19ec4b086f092cb0204041845701de06024b0c9590a6e112427446a992b214dc354844b0ffe257664784130ded2566043808509e213cc386861f0dfd25562a0857e928f021c041844f128d25461f1894f8556252e2c58646928f0f441f94945802e00a40f649438156009c08249418ce2097a49ec25f1273005c01481f2926b02040428de2926700d40398ddf0b7924c60de832c925b15ac1f0492985020744102492784f6248a0ebc1d703b214d2491c1c904092486194829c923f12ac1bc491b80fe0efc2c94917817603045494911834a052a34bc279048a072c11742c18d2e19e215dc2bb0a220b02487c427073d242e26e83a0920f063c064813e920715cc2754601808a1802480c085050602d2478c287040517161c983df00e6171407240d981b233b2454c05f145908ee062815b031e04fc6fe80f8844f09940e2823b044d22960d180d7020922866678618913f116404a8182912309f418548779922161242fc3cb08160f8a321c3cb0c8521662308da908f220be2b9869e8c87102c6d483e30c861a723e4c46108ed1cf66df873c8f7f0f441c04441850a11023dec34500dd1ed629f8ca08f5f14a42bf479399ca148c21f47758c8e1dc6150858b055115ae2b584ea8ad315bc2bf44e786be0df215fc2a105f20afa270c4e70ad213823b6c67b0d851dae1af839c8eaf1214164475188a20ea41f8474f8c821cfe230873d8cb611da39bc489006510be22f842e8e0f15ac3408cd68d87151c66b46c185060c1a358c489090e00ca0b0c44b02c11a660d8847a8d2b0f441f84447852e02d2218c44708611a4e6d083128d23121421f468f839608c2346c7ff19ad058603d80790366058233ec3cf0caa19f466b4431879a10c2345c2831b491a1e00c81ec8d0b061c0648427000d19fe22883f2833306640c7867e833306645e68197180906660ca819103322f4233fc19303222f9233bc1a1016919ce01e805f017202340b8860f0b6102360af808c8ce315040f9466f89160b22336c03b07120dd41d180728cd7068c06b814a8cd3065415b80f68ccf03440cd816302951996499857e8cc3108c233465f86920d1c29a45ef8bde03da193c3270afd195e0cf80b48b6f17742db808e8ca70c8c2bf464f890a)) (q (ReplayFast.packedGroup 6 0x19400a80230dae1c8c20d84550e720e6c173822b06be1b340f987190e361cca192c3b1153d0b7e0b580df00ce01940988065126e01a458a81f1012205ac16f831f064a2d1c2bf82b705c606f422a86db0d4a038436242df80ca083c057816b037e17c416f8aa300f200f40aa81b1126e01a458a81f1018a02c402d80230cd22d8465284230afe059c1788ae3045e063c4ae8b250bb617740e38d4d00260dac07c466982d600f4062820f0802084c38a85cd1aea159404780e50176112430dc31508f615cc30d42df80ca24dc0f882de8ca707c42bf4091841e019404885f50e2502460b5806500ce17d456380c500d22c2c49281b9041e016c1db8a9b007a0eb41da8b3b077a0cec0fd8aeb01221734329818f15b6286c2bf409180f201a40328b0b0162016c0118a751aea127451383a103862c742698aff046208e4122809101762ca2329c5f500ca016c0b580691616019c5638925076e2a6c10783ad16760ef419d81fb15d6031407c83fb08022cf459f82b5194a10841e8867f14361b2a0fdc03d00f203140c48a21017216d42d88d4d093e164c0fd80f68beb0e3c107432998e631b426e8c508427065c20080f8841f083c4f186c8841f083c364806b065217d4109839718a9084e2fa86c9072e084a2fac12b041d178e1a7840d1901084e035806904250ca62f183290be201ac032817b015e15fc0df82f1016224822f8c0af08b206fa2f1c06b13da178a107c6c9041e01ac0348217181916fe057802102da052a107c0b1015e01ac033820f0312062c5ed8be10b7e0c5c18345bf841e0624033806b030e2f3c033806b134201940bd89db0afd083e364816b017a00dc057806b0042083c2df85f50ca6285c22c8451076a05344ee8395016202bc035806717462f9c6038a21018a17c42da8c751a9a19a2329c0df00d6019c2a0857913da26845348963030603140af89b5069e1aca2fac06b076e0ee450b85e38a8614fc5348393084229e22dfc6c900d601940bd816b00d228642df85f5171516fe033806b00d22f5c0628a19017a00dc032817b02be28844da85b507ba35342f185bf188e108415a845d0afe1b2c22c86ae841f1b241ca820f0d9205ac05e803700d601a4033805b0ca62f5c5c580c502be28844da85b5089216546a680e30b7e05c410e82a105521b764a58cc28ca7085c364420f8d9215f42bd806b00ca05ec05889e30c1a083c32989d4841f281c03586dd041e3062379c0b10ca60a72364c6c90de528860af8a20944f01f40e3849c944b00f4510c0b9011d287601e815b01c9286e057802102ce052a306c015004618340f64a15807a1d1e05c89b48d931b243a349fd998e14bc1be49f586be12ea3a3c06b00ca01a458884d1099208543a38b2f0e53142c25b46c988c20ad20b5c06b00ca1b240b5872913fa27d40328387024a2ad24fec72902d601ac0328713167127d60928ab693d7099c4f5472d88b602bc0338065004a00842b88111130633bc20085bb0e5927ae1368b1a8e530e54394473584820242394c06b02d60e3c62e86c9024a2f0a25dc483198d05ae0b586c9024a12ec394838f00ca0f0c034806700b62aa455783ad15720cec25385cb0c5229d41cf8423084e194455547298d9205ac092806500d62adc0348217177505ae0b5806500d6278c59c416b8e520ed403284bb071e2acc03283ad167627b419d806500ce2b1c0348b0b078606e402d84a70b9618a453a839f084e2b6c0b5857e8e530194364806b07d627ac55946c98d921ca439a83b500d601944fa8b39072631724fac38d070a2cda39ac7290d9201ac0328b3d18ce0ed41c48c608e531b240338065076a115422c873513ea1ca409882e9195927d6035806515762f1c1c48bc48e6b27d4364c6c90e6a0e3c1cb806b00d23154109c213188d1cd60358065142a27f436484bb143604741c5806b00ca1cd250dc06900ca2ccc10a8b14942f01ac032817b0afd282e1c58391169927f6035806514151b2603580650d9227f4505cab707162aea4fec6c9071e01ac1cb8bc68d9312ec4fe86c90046282c1c7806b00d20e5c610820f188d1b260358065142e047428586c916b21cd62398af08d9301a403584b700ce01941c58acf162a1b242008734942f01ac0328a1596720e2c59e4a0d872a0e5c64049fd80d628344f689fd141f0e3c53c839314d128364e8857e941709442dc4a07851a084c36e4a018aba0baa4fec06b00ca24dc4978385125527b601280150a8615041b349e1824a2cfa44ac89502a527460348065004a260c01cc039035d1c4e1c38b368977019425d89d10e262af2262c4a7098a1d1a4e8c9ed097601ac03289d1167204945ac49d1856a27444f049f9870e2d524f0c9e109760194092871316c1278603284bb167a0ad41c389e1166d1d0e241843e898b1314265874293eb008400a845508b203ca394c41b082a1ca24f3c07b038112ee25d89e7071e04941cb806b00d2085c62344bb871e12ea4f8cce9055d12ee057806b08d62f2225bc4bb0a4612da4f3c06b13ce27ae1c78bbe93cf279c08f806b13d527b615a89d093d70e5c1c78c6693cf019c0328137056a01ac21083eb072a0e3c62e49e380d601a410b8c3082d7008400a816b01e527861f58420936b057c4da49dd93ba2fb40ad8b8093bb057c0ab8b748a23144c288840493b7) (ReplayFast.packedGroup 6 0x105c07082aa8bb306cc2ec450f882e0aae28782aa8e2b14f4346471388c226bc133456b8ad60f92380c2f910a51bce15089bc8db72dcc5bd858316f117a62f48cd68daf118447746cf836616f617c85bc8d9b00bc68646c9816625da362c283034a0c1a35cc1bd065d1ad620588f48d4b154417c85868d2706dc05a468586963432334c28512ed19960ec81cb087d035e0d180d702990aae66b867b19d219041554661890619462ac84b28c8717fc154460d88be118446f45f58826106c46445e993e219ea18ac0e10366258445083148b9700740f942c18582335a010c40b01c206cc01082668b7f191c2c589608b7b1a4c647459b86c616660f5839c89c314dc29d881e855f03841f2894b055d135e653812e898b1054205880c897b07441408236893b0344079447f882a105c20588d488cf066c0df443b8a7213bc21d42ab87c6144c155443b88fe1382217c2eb14a510b620a841710290f161e08958822302040884377818e287201fc03f0e690db61c78a0c828b064c0a2436b878a247a046c03d01190c96222842e862f09bc6e842df80c6172a048c1a701210ad601e8a2084db0be467042678892217a127c1a1037d05c602f8170845302dc2de417b80f615bc2b8807f138232fc4df807d136637ac4d88229138e14a4290824e815f15c40a8802f0ade347c68681a500050196057806500d605ec2b8872d13850956140843a849f12ac25e8702849b072410142318a4a3392107c27b041107ee016801903e5071e19b83768387071c49a41c180aa03ca0dac811119603843be416b81c2190a088c0650b35036e29a83430163123c01940a781b610dc6764091886a11a2011c0230e9a07943a9402383c2078c3af4007841e001c011838f00ce01941c58ace8047083c1c7800700ce0194011820f01220ed41c38aca81230194033890d0221016e22c81828047083c1c380910256019c0328007041e05ac058806900b6008c1c78ac31582029c56583b7075a2a3c566803d077a0cec51085b10b1e0e7c1d0842309a6194455f81c104da08dc5624111822215fa053c0b100ce0194011807d00f22b14547824f045d009622a837c8043190432d847a802b16146498cd6800f0b7c0b58091041e17d400381b5025607ec012801506ce107c0e18015004a0d9c1ee80c500d2019401e80210e8e2b9a010c089015e019402d80a715e60ef4118824d15d2245c010819708d62bd2126c06b00d2142c25b84c48463099c13a8ae90a162bda0fdc1fb069a04ac204806b00d2019402d835f0462142c25b824d014e244c5798af7077a0cec25382750e4e256422484d7120611ea126c06900d612dc0328b1909461c02118c03d08120314034806504622b9c58980b9085908c6044806500b6029c5748af3122e099c1de8021032e273a010c05b014e00f40448079018a0194010859906da0adc6ba8aed011e055448889b6814f00f403c80c5031202e40538a2083f704ac0e1c0c5015e01a4032805b076e2a845498a9500fe0ef419d818903862a6406082670d660db42008a75154a19841cf41c386760ef40328069076e2a5405880230a16129c553827512b2134c26e8237152d06d61d68006814f16d46ba8d4d06da03e4053836b03f5001e2fa82df012204ac0b580c5041e01a4032805b04aa199400381b503120ec41c38b0f165a2a7c13380c102be28946ba836c836b06d4032891503860c5c05880af060d070e01289830d4906d61c380c500d2019402d8b0f15de2cb45a082670312030418785e9036a057c1924007841e0b7c2fa866504aa0244095816b018a01a4032805b000e070c1de8387161e2bbc5968b4104ce06240608a76838701941c38b4e800f083c16f85f50cca0954048812b02d60314058806900ca016c011800715e62c4c5a78b3103120cdc02280c104ce0db46ba849d144e070c5918b03045e08e4126808d1541001e0488669041e0b7c2fa866504aa04ac0b580c5016202bc032805b077a0cec15a857b0afa0c5c35a85bf000e011418082b10c1a08c42e6817109322b4a118c06900ca016c53a849d0742134c1188467038e071457c446780d2019458381c315f508c60588023049e08c2003c3bd018a02bc0348065161e2bbc5968adf031203041338157000e1a14211846716a51ad62be83ba8d67062406088a88d5b07b41ce42b5841e024433482df0bea04ac0b580650d660eec22c845108aa19444db86b5056a100435646b588420b7a359c3b90afe1abe2a1853f084119a605880af1b36000a332c065004a01fc3328983035d1996357866900fe01941dc83b10cc91abe334807f00f20194482810b15421a961d7857e8cd301ec03c807d016202bc0328021004619a45488a97045e0bc40a5466980f601fc03285bf07622b821b6c5cd06da37ba2f4c5e90bca35342c9836d86da03e212ac5f505be0244107816b025601ac03480650d5e142c25b89f904aa15f4365865108b20ee44db84a30d69095603286af0a1601a403584b70256274406f857f04aa107c15a86a5080219a4379889f01c21ab212ac9d100ca1abc37980af00ca00841788255029626dc26886b88d5f0e1c495442d944226d41de833b0b6a16c46a680a30b1e084c1cf844508591a96391836f0e4d19a6366836f0d9d17c61ed853485bf17d40b582df041e0fec04880df00d2))))) (q (q (q (ReplayFast.packedGroup 6 0x148c16d41cd9a6616a20b4c4af0a69054e2ae84b881df054c1788169039a0d7c07786891a7606e4178845712a903be22b80ef030604ac1cd46e9891207a421f44bd897a0cfc25a46538cca08da19fc5030a0e08da0e6c15302d207342a08d3b08b20bc4210847f0ca5073622c82f10a821a2419f8363194e0734016857f0ae20194346c1b9023a22ea344c25f04c20e7414b8489090a08da0e6c25f04c20a5c11b4153839a102422c815306be27c41c0415388fe0732085c15d02a6042a270c445122d0d2e281843c839b073422c816909c20d7c1dd834b0eda24b22b3c4850901138624281cd09030d7c663433f8ade25520e6c68d0e660cfc2a0848109761d0c241834d06c60d6c0e681ed03921eec3f388790ae21cb44648421107d1206346873308b205a43dd84e107760e6424044e1869a224c3f384810732112437483c90cfe273c0a3846a890313844498449115a13c43448567090222aa40bc44911251f9e44984490dd20f3445147338d1a121421f8cc700b237c421e850311561324443431f810e0c7a346c7e7067e1a3425d874309060d6c1b181ed03921f6421089111402205a346c7330d190c160ae8003060a04f2399c4850e661a1a44cc45912a92256056829c8fcf238c44a868d903e1f9c22486c30d02151c29b868d09e21cd444c47e78fce1ec2471c4bb0e860d6c1b181ed0392142c47147cf82921f3a4b9c46b07e9225619f87d7890a1dc614e827904fe10f23abc4850e86140c34b843c8d7309e41174687890a1d5c21f45b980b2331a149c0b30539054e6878293047a054a19fc2ef02d2150419f84590afe16e414d8d310d7116e60de85b88c07072c11a45b985de05fc0c187af0b71073629881cd1341139e0d28cec876700b4343433f85de05a42a084590afe14a41ce81bd00cb01940bf818301061ebc068897300ae000c18fc33f00650c7606280f882e70a6c130416982e61504177831d08ae15fc68181b907660c7c301852b08ae05a427343b38a820bbc22b857f0762000a18ec1730ee2116418e4283850608da18ec2ef1a0615042bf8529037204f41ce83b300060c7418f815d140e1f5c0be43058ade0c1444a4a078766000c2b787af012a08d444a477182e60bbc68185410ee205dc2bf81b90faf049423f81f08ee305cc22c805105de15042bf8771012a07b23b8c2ef0ee21ebe018802d0fae1ab64c1800282e705cc1db8a070d5a115c2a087af07391db61e8876c940f05cc22b83b702ea27f24f8c52f198d16862d082a893db05bc2bf44e18a7a138208cc2d902320b820b9c1730d5b014404a83b703da122466342bf8aa20afa0b9c4590a820edc1ce85290126025424486ad1a0602042bf817502e6108450389f100651d5e3ab8429039627b2356c095076e1ab2506c38716b1281e033813093f3316c637858318e1174e26f85d3057d20fe18182eb107d1cb629289108e3f00dc03943c589ba0f1210cc21915fe1c7c60846e98e5a13c44564007800e1ba23f3c4d109921f9a4f6c4290a0a08ba3eac2a313d91f363e684150fa927c609c82eb13ab04040984219843227524f6c2a50065278e14482048cfb151c33e49dd88d6276e0598508802b151c00a421984320834585481798a6087c59e44c5898a205c208880a9177060c0c081b719d920fe41f8c5a90ff117c43f48b58e7a22d420a88ba8e7b105c39e49d5984e1c7c594483f85f220fa4e8c5a50d39034e06980d50a6919363268c27042e2ca24e7c45307e1271e2a089c6936326c435249c785e215bc64f49c383f233123e7c3d90871193610a821f1615161613e8308880f153c20385848163123405844078c9a101a160c5470581104e20984170f9d152620985489383163c2d849bf8126016a4dec2e9126126de2ac8722936b116430347c988921f224d9c26d1363336426f49af81de107c1f749a98892111447249a58cbe01ba4d0ccc700b207b233ecc9519ad15262a4867c8acb1594314474f882a1d3c6614977852226a2274c4e90d3616124b1c289040525666648cd6903f131c26888cc8e730a44188442d885a205420a881e885b10b439c473d883622ba2facd03025d11fe23f85f50e79253e22288e891c732d425b43cf888a0f3a39ec8e308222342356c031003a121c35643cf879e117439e4935810602040c0492d9a1a0eea490c41f123f0ba42b6491788ba1cf464543e78a4a0f9c6724587934a161a489c1e10551244665a84b892071a9417c89a491eb078426f471388161c4a38cc4f30e311b5e22f86d691bf0be46d448d58ab6107c673427b84f6143238cc1e70e3123262ae848f0a69217e222844b0f292046222844b0eb91db6077837c8b7b14dc3b64475844a12da237c2f90b7a11d423783130d4233822dec2f9191e16f433c84711922338206dc55d01b51f460d986f68e3314f438c47c9888a1f423c2c44508961e12308c2f90c211df602c83668ee306f40be47538a2e146c259474d929e0f92275c73509d51d1e00d84948aab11842c244a985421554254473787da10fc1b187368e73104c40b47358ae61f222dfc5bf04cd1cce1d68cc68e5b14ec49647278ab61c8a379c6f3191d1c8e17382b88a1f0384226850e8e2b105c38a44df85420aa21a5c031003a0d2a240c48109ee137a38dcdd70a191c663b884ec86970d2c19f86ac8557) (q (ReplayFast.packedGroup 6 0x1762006c00d0e221c9c055846b010e020c4c88143003e02ac0568985042e05ac0438085010601dc5f78c25084e1bea03bc143003e02ac0568985042e05ac4a180830612066402e8087010201dc0458bf717ea2db45e58bf3077e0e3c05b840104de167c50d408b9286050c05680ab0612085c00f8985010e022c61e8bd51876109c200873082d702b40558309011631020a1c8770d5100a610b821f043a303a008c0b712650036006872700221d242648720802300342ae87230e21003600680110f821aa405680ab003e0c044c289950ab21b8c1758a5f0e2d004600687c10b3202b43888143002214240148744828702040418ce5057204940958075137205aa014c0ad001a1664284802904162984253814282d71adc26486aa801b1f04006870509861bfa0a2c2e90571050e0568029041602ac1858b0d0d52022e37382f90da9004629180ad01560c2c008870d010e02142144011928602b4014820b010a134c28480110116129c382408b960e137458c4011815a00a41058087168a2b345898a43056e1b82006c0ad01560034008855d06150046045846d0022003417a8a31015a02ac1858723010e020c3a0873b07f6100c2008b5f15ca10942c4408b801a0bd40438083128e298c159898d0a4a14bc25c8a6505721cec39586bb02d61b42008c0ab08d6003404380850106004456b8b23158a2c9c21381428023004400680ab004e022c0828087058e2cea0a1c0ab004e041404380830aba0b1c16981530a5e0acc15c8740811728c419d83bd001a128405580270116050c1cf86371abe17b41ba8387020a0ac416981c3161d050e19d83bd094202ac0138083020a050c2f9863106ea0e1c56f842716a5022e518800d0942022c00684a1146202ac0138083028a18bc68581430209051619d83bd094202ac013837b020a0b1c2308b3e82870ac416981c315aa109c58b408b86760ef4055802b004e005c1cf86371abe17b41ba838b020a0d9c15882d3128e070c58a841f0e8100462508a31010e0204015801701062afc5478ad1159a109c1e1819306760e7c31b86391abe17741bd837512ba0fdc1c38aa9159e2b2c1f58366801b28c40318087010201dc04280830e2226dc4a18a6714c606640088abf151e2b145688acd084e0f0c19d839f04de109c31d863901ea17dc2ee85c3028a050c045800d062d00464db898b1286299c0ca84a100c6021c0408077010a020c0088b5f154a2b9459383bd04de0b7c3148d5f1a66358448380b902b62bd408e8abc85bf021c5af833b077a00ac00b837b06ea0fec1c3876d16a6107c1b340118942021c01580170786100400882df06f60cdc5a78367128e263a16fc083010e2b84064862d1972084a008c4a10102020c16f86291a6600443948a9101920512008c08501062b5c06480108e53128416f8d5f078606540318077010609bc4e68d6101762b644c4872894cf12840438083168a2b745318ac9139a2d22531c0ab08d5273619d83bd084e273416f4a5f85f22cd2008c08501062b5c5628b2705be00440a24a3194be28c4531446d815611b2532c0ad015633ea518c55905720b9c056802904062c4400b8a3094c702ac2358b5b08c21cea530cb5d094a2c4252fc0ad002e00a41028b11146308440f98b008e9702b411585088e8b16640428b21010e2d5c5ae84dd0e9619843a2476f889611243b7461f8cfe28c41f84599810a021c30f436586ca166252ec48903d21daa40ac541102929661248d6a886b10d465240fb818a03ea52bc53f0a8611fa527c9ab0b51184e02c861306cd205612981ee8047057c01143a38746286a3e6cd7505691e060ca831c8d6b14fc2a188d1102a03843c041e78a7e150c21685410f9a079c35a88ec8bd715042a185ea9493141c2864a2d94ea0e7a506c0451419083e516820f0a19291e2a182f119bd0c1622a835f0701036e3ea80da84b315dc12c830493b3150c2b8844f0afd1ede22f89d88f331edc0f28798947f015c1c04a3d8e3a0f2c668434b89160d2a37bc6f7147a28fa522c0d101aa10e2337c5030cdd1bde0af8a3e846f0a1411b46a18d421bda521ca43188a128c6254a43894e12946414a41996a00746534a3f96fe055c5b84a3d82b62faa416c1e103c620b24c2c98501690b2e10482050596074a07cc0c901f128ee064814094730bbc0bf4a37875a0fc2519c03500e528c60d3814a850301f403d8b6e83a307441408202945f0ea433f4a2d851208224f8c57113e128ae2b78606866306ec17f833094530bb46a449a1881e268436145d38aa2174a513c42717e128960cd8d088643067c19041cd806e031c0ab80bd028207340394a21832e0fe418e4a1d8786260250dc3bd06760dca50bc0c7030e05020ecc233045e076416445c5806e171218dc31b0afd283619b838507be0d4221ec4850879281e1cc82c894030f2c20249f188a6181a4e8c44d07c9273e35289d1198926be14d850c934319ec48bc6410e39115e22b89ae8f0b11243c2466989c619a2088c1ad022100fe05d803e811b02e404647cf88a61f3a3dfc44f0f7d20be0c4831c8b1311dc41785888ad714ec2b548e3891a32d2464c27f0ced22ce0d9844b08f120fe040808707751f9e1b68a0d16a11db6642838f16c11d3e224874e8e67121c1ae8cc68e5b22c427b88b28d1334a400144af8a62) (ReplayFast.packedGroup 6 0x3c401940db8202036a217c40d085d07360c381cc84530f0c11445558a9e15522dbc3bd1389145e28d8516821734c408545a3816e28ca054c29b0151167e1fb8a1c8b33055c50b433185c60cc20b1c44f0d2903460b180d0850301e414045378346168a010c44d004101962bb806482e70bb40b942d5867a0d1c1be418f8a6e14f441440f9831e03e2168c2d105aa197a2c4c1a51201147e14284e30d1d145e29185310a522692143c2870411091e0d982468a0b11842c444d388c205aa256c50d1b8a372c25b449985d2262a236c36f08c228f2223c29b1bee05ca126c5590cc226543a18289049910be224873486e70bbc1b9416b836605aa191c2ed064510a607089d0884b11441d3835b0775100e11b825a85bb11541c042db876607020e9c2db05ba0a1c0e943c58c2a0af21e0c4490e290de616c84b482a306ac235414b829605440d383f0858f0f0416342af889a0aba1b9c2e31261027631485a906e602740394375818e17120cdc3bf121d053617689d881a303440cd814c828314ec2754041808202e40ac85b702810dae60a821716090d4e28280b4804b0d84012434980aa012c09a432b8a4a14cc16d432385360caa190ccb711e90c5e1d48428861311244a742d98a62148c16c42fb8516195a175cdc108b2332c6e342c78672242a0e9c1d30409097e3de806f06920b22125c18d123505a62568168848b02f403940fd997603f2114c40106f106d627c8352822b197c65a40cf8e8e329a045c7391142244a035c6f712d901a643982f91071019e43a82f91075005e034801700d62454045812b00cd022e034892500d7005c0358127025a295c4ef406b802e274c52b812914a5005e034829b002e0ac40678dcd0536005c158853f05d606c42bc857b12fa01ac0c1808b036901ae14d8017056201a412540178d5e005c034806794ae24da00bc0170a36145c2bd850b148212cc6818228802f01a400b891d00ce295c50f4067825a284200bc01700d6019c14d8069019e040c18b406b802e045c08a8a5714a5005e11c8245002e01ac12f812d133219cc091812d12f9097e096895680d7005c122829b0472295c28b851f06120b1c09082dc802f005c12280690a2e147c14d8239019e2434497890505ba06243398909024a24dc1fd80fd0baa18c4285808b06d624fa00bc24500d215e428b851f0af614fc2a1829b0472097c17582e105f6243448286731212005c092893700d618cc239893a85f7145c28d850b096a0b7e653801d00dd0b1e4b489a70ce6261a12fc0690a2e147c14d823905ba033c4ab89990ce637344be424b9a06033a122c25300d20844681891880d3087404580690496091412f850b0a36150449c8517052e0b1c2e384b3124e0b7a163c96f033e0684163425f84720042125c0690472253405b808b126506d62a085430d6a13340da406984a6020412282970a16282419180690cee28142c1832113e5091614b829b048a02f405b89c91b8e2522124c05701e50916125850b0a36145c12284a1096615e42a08cb5044a00c400e81f313ee097c12483ba84bf28242bd825f13d209c41d889ff06720f12122c08b0a16150429f8297048a249c1028a09006201bc4fd84a306e90916045850b052e0a6c1918dc7048a0bec03782df8a8214fc16f837591ba133446c4323842e279218bc5410af6111c4e580811279092e0458239076e092c122893312990c2629f842e8603069406e42df85be12942538a7c85bf288c2518a18830b103c46940cf8a7e0bac492408b85360c0404580cf0a36145c28f857b0a1612cc0c28a6907160e3c537892b025a340c08b822905b9061604587d90a7e150c2108184849715042bd854304be0bec3be42299252249c12f41858a7e150c23f8a79071e24da067c53f05d62934525838f0fb22492045c3010a36145c29f82970536142c06782eb149617ac1bf801b0115033e5208301019e094c12589f7043a24aa067ca410602033c6e5892a819f0ac41808dcb044a257c53680cf072e0a5c00685c7060219140d282df0452372c24c89ba819f0a5c28583010472033c6e58a72819f00d405b805d001a171c0c283c1019e09dc6e58a5a86030e5429f829b070e0c041758a4d14822492180c391070e146c28b851f0af60c044978a790a1604b469d8d03022e12cc16e892904bd0c061c8853f0a862904210893685f700c400e894085bf1abc4d34229872e14fc2a1823904520b7c125842114dd08a62e68d7504510b7e3578968858f25ac2c1895a8497014c2f542478896186a007c00f06e5082e105821704222bfa105cc11043a2c2a0e1c1c31532085454a41c3842e087c5c240298ade14fc0148cd4832b26744cf4029832a0ae401481c30a1a140c173820e8053065467282b9025a00a40e1c50b064611941d4846b05f6091c14940298052119423581a7075228bc297842904961a1c0f740ad933602b410a8aae8053082c01481c3041600a457e42b385f220c2105c21b043a084458441c3842a2be20ccc5050a190656292846508d6069c517413f85ce0b5a064c0c90b62028c09f400d801a1344376419388aa0d7c41f416b8d4209b2055c0ab010e020c4b94143889220fc1a68996815b085c10f8bb6801b00ac65a800c802f02040138017010603cc08e817e8117080c25a40778a4e14c4259401f8896))) (q (ReplayFast.packedGroup 6 0x404081862f0fb2157c210800d027232ac05a4135801a1b840a9813501a60b6c37480fd195608142eb82d682a71504006843f0daa14bc29485230202074a0a3c04b0fb2157c00a80ef00960d8c08c80d308420b6c09a810303da072400686430c9904d669d8134823326b400689af05f60c8a025c007002a331c28b85230a6214a429783ed03b6193c2af80d308fe10842a380ef0a82003402586b10202074c1718119194e074c17187e702a5046636186810ae6037c09087e70bd2200c406875908c222ca025c007002a331c28b85230a6214a4297864f07da157c069847f0842151c077854100aa012c3f38119028e054c081846b0a56157c23f816310fe25620b1c4510cd610e20a9c6c30d06163409881b119560b2c17082f506261cb433e4147809601541a48139020606fa08cc3ed198e122400682e30692040c08c82d905fa02d208cc9e3124e1432069c00d00b31ccc1af8661198e12240754007802a12ec1ad855d090624440ff874300b2003401986e10abe0d7c23f84211a7607c42a080d3000e275407787850d31042e17683b512a9005600a8077899a13443764015802a003408c801500ee0bf417f800d016903f60998dcd026d01de00a80fd0aba0b8c2af800d00ee080405a81bb020612bc2598421148204da07ec01502160bfc07e410b802a003408581198a16141c19880b482170dcc17183230aba115407e81bb020612bc19584b30216372c11289750775042e09787d906f903f60068643149202d2078c2ed088d02c601c810a80ef15741bc4025922e1a6a00ac0b1004a13d403b8533054a0a8c078845b08ca11ac00a844f034e102437f8381063e0fca078c07705460a9414f8533004a151c27a80b101e2102400a81a102c6113c37b896701be0df41b0831e81e301dc29980b101fa372c16e4077804a13d405885430aba0034078845b08ca00542b883d1089e102403b853481e3009427a80b10a86157407880fd0812005433e81a105ea15c41e88169023103f6058800d01fa054c0ff845501b60fbc1c0835901d5036e22a83d301b60f5207ec00d08aa01da078c543196a04541e9833d0aea06141c040db81d60d841cd4077891e03f2012c0b10a860094299852700ee0b0c112866f01e2036c2328455027711ac0d383f281b7058c0d083291b6d009605880db0aba12d40ff8543001a04ec259848d01d614bc23581ab034e009209dc225022a338c00140db828e1c340ff80b10a8615742af800d08aa0614259852f0a521234075837d06c2036c272813b0582133426883d885830eb40b141858a86089465a811502c6007416a8001194e06844f041478162157425a81ff001a115407e84b3196a0f4c2ee40fd8a5e123407583ee816306141e080b109ea061400a81a10ae2116c283800d01fa07fc25e86930f9e051c1d3803301da26fc049857b00ea10dc0b4414788a20fd40a380b4834321fc26586d681fb02c40c284f50cfa0bd4283855d001a0b8408180b4816303f4235855d0abe108407e84b5058212cc232800d0342069c22884bd0df605f407680e901610b062328571196a1c14235801d05a2197c0d08ca7058604da07ec55f084206142ae84a105621c4417a82c1096a0b3c16982c514aa2f74529811518ce134407e47118abe10840c2855d13f21c341618711044a32d400187050cbd1c462ae84b30a3614a43868201001a02d42868293194612f2386c55d0969061626884cd030912d625b88e309691bee178871a897b157c26684bc87830a7c2a386c30cf61bec67486f705520f0424984d111011c16006850d0f72005c14946998d861a042b986988dff28fc1f746fb911a132c43d46f78fea132c3fd43e3835a02d2156c3cb01c20ab41f1452b8892112c3bd4185830a232a23ac52b0bf50ace266888083a3074423a4235856621aa0ebc1d704691bb626388d8804b037401280328a9308dc12e43d991b6234c2a488d6800f001c1ec43d7800e0f5a272c00709c903ae00380ea81b7001c06d4589800e1622058c00701610d4e00383528b23001c2c842fb800e0bea358c0070d610e9600383a48dcf001c51246e3800e2322349c0070d250c7e003831e8dc3001c3ea46d5800e1cda368c00713951aee00389008c57001c3154633800e18ca321c007199902d600380b48067001c01943d5800e0f52254c2ef136911f60f2847d054212a432146b788b228aa35ac35905b91aa619b83508d4303842df4695832a057c0e1468f9886129c63e46398c722f9204cc09900e519de31c8be28ce719cc47f84cf11b919ce26484c311b519861af845513f9195e27a89b0839312240e4843e845310a407082ac81fb065c20080fd045118ee03c807f16ed06d60da85cc8c7318e420083f918f118e663d83fb18fd0d561ef804506a90f662b8853507af0f641eb803289cb14bc27240d581aa07021f4c3e9196118be0e08249073917ee2a185fa8c37306c1088c2e8c2b32ec07c45f780fa01e45c945f387ee0fe45f045278a4e14c425a45ed812a24b21e2c3c5062517ae0d38d1e8bbb0cf41c045d9898e134440945c5898e1dfa201c3b708050c1e145830681e700bc00e80f28a5b1fa43b180e11065139606e80b084e7139429a426f84e609bc61142ad92960ab225ec7fb111a1dcc28788a681e314c4293852d0a66075c25e40eb81d6) (q (ReplayFast.packedGroup 6 0x24e0498363077506de3b782f1030311243d940e983b60d2a058c40d0aa5021e294859b087e331c1db8ca7075a000c0588d3f037101962a08095010e328c2948065198d021e4e381f5010e03a4019408788b20bc42a0808712ca1a242bf40e983ea03bc0db81af012a116417880e9030205241c08331075a000c30341f5812a11641788541005e0d6c2438425073a34ec346857e83db02540b941af835e0a6c3ff41af938e194c14289ae82f30bc42b4417185420af20aec4030ced053e29c83e881ff108c232405580aa07b201cc039105a07943d24039905a1f92000c01d005e00ac018856f0ae20004653817101fe053c0308179000606bc01c83030506139c03f815d061a27ac12c8cf104721434145862b05f619140fa8d411afa0efc2fe420381ea0b1a0bcc01d005e00c41cc831f051e0e1c0bc40ff8ae223c4101810901660a24110846901fd05c600e8ca700620b040a7821502e10b0624a8de704050856294852103ee085425c82c102b905c641881f91105016642586d902e20164423424d8976372c1264407844a1942202c36f043d0dc634b850c859b065416680ad038600f430e808c843f0dc410f821516210dc6597821718550b3e167821f042e30a2167cb2b042a2c32117c06300fe0ef46b042298452201c0f087c283972cec59f842715b506d603782ce8333072c11786970332180a0b8c3cb0a9a1124230840b0aaa0094203869b0d3a1a7c32085b30ae6099c2028479008a05c41b881b487870c0c001436b8cf619e46df8c9106d5003e307862708020f0c0078212880717cc31c42cb8606000c1cc810906c20a3a00cc01905950e0e6208217169108c6118838287eb30c41e18c3687ab138c28443818d82374c12e435d8afa095c1dd40eb87020d74075437d88be0df2019c6e9006607ac00643658a5e0d941ea43a987521a1a1f9c4f709e213a21f4c53b0a7a206a1f0c2f113e1078e0f281e30f3d0f6e1a783d887830bbc0de83c0804b00942aa43d9882a1534236422d845a1ffa1e9c12b024a227a1e8c2ef00b628e407484e6865b345c19643c181da26fa1d5c0310b950d4e1768352874f132c24882b287370a84156435388a20ea4365851d0a360fc433f89d7034e0d4a1b5c7b706d610aa1c5c44b088a1d921bec4610f150c1e2a1830686f30f4c35a4131926a04c2156c44d05590dce29e847c830f153c2824041830e0102175c81505d50db6041808707e90aae17882aa86d713d4503436185ae08d41b7806686b315f41304219925208621a5c691009508761b5821d04222c5a1a4c7710a190d0e1dc825c868304ac09682cc867b193c025433188b217b2195c54f0a9a23ca194c3430be10c5e224886c860f11542b4430598ea0e2c63b4301870e315a17fc2ff16820e3c63a42ff872a0e1c5a142fd870e31e2171c3d708710b8663e838f16950b6e25284a318750b662b88cdc85af20d443742d390da0be441942d18a1a0a2c311830101690b3e3f3836d14150b3634a80ac859700bc1b342c5869e1d3a0e8c5030cde07441a542c3858612942538c6a858730c42518c388583089401c423f98222e1c11f8c22855715c42298954854b340c58542a38f061e241b7877a832711243fb40db8326297406d830484f7079426f422983ca078c3cd407780ee19ca102c34107d101962ba8064826b121c09a420180f618ea0c8cd67003202bc2bb85750ae2011c02488ba8193064406441ff889221520f8c449088a222a0f4c1ad1121073e22488b6830b1f641f6416382c61ea427787ac82c713c427988688097012c06981848097073c268804b02c5074e22680e10e99073e2af80ef030b012c03b41638bb2207c29582ab0b8904e61c58b42809704e44fa8139000e1d0c0ed81630096134445788471016061415081bf837e1842025c13902c61d0c0ed84bb000e012c20c840f095a1cf44248657101906fe10a81a18bfe1824662404b82c604e43a181db09760d342af80ef000e134429585470d86012c33d851319d20aa440187eb033f1b3c3ac41698de61e720b1c4d102d2058c43d4185908e137c4054169827212ec176829b135e141c1db825d0756042a0b1c41702721d0c25d84d103b60d342af80ef000e14ac0b186f3134220320b1c83d0f4e13c4296856a82a7132c1594147837602d209cc4d1056504d61ad8cc680ab014402a818282631a4c0c140d581aa0f82081c6e907da1a4420141018d62331a06ec20513c609ea06ac3cd0796208428983cd079608a43c5404b8e0e0f8200ac1a5060d00361f6835b0da9001e02587d90abe005407780d300960d8c08180dd092e11fc361867b0c820d6c1a684210a8200340f8800702020b3401981cf0cca07a41e483db062e134429583e10272233a003c55f002a03bc00380d300960d8c08180dd01aa0b8c006835b0dc210840988cab124604d429282e1033e02d209ac10305c6157c00a80ef01a6012c1b180dd01aa1084098847f0d861a042b981b1075a0ed412783f10f0a11ea06ac0d50269037608182e3001a0054025835b06c61b842af80d3084203bc21f86d50a5e040409a80dd08ce1f6409841358a8e037c24e8134827316f427887c6826b157c23f86c30cf619041a683ad0cfe1e141f2860d12b1040e006801500960d6c1b186e1000e157c069842101de054c24b8147026a) (ReplayFast.packedGroup 6 0x2ee405c803b185e03dc616827709ea062c0088c3300fe372c61880631bde35d469d8089011904de67f8244822300ec072c3b7185d00ee07b8c2d04ee062c01f8c35002230cc03f805717720f7c01d8b0b0222001450a80f281af0044619833900ae2ee402283510c4218942c785c9073e0394211815502ae035c5f84111802230cc03f803f186a03dc616818b04ee00ec58580571772340c5c380b90f9a37ba01dc05d072602f467f803a81ef00fc61a80111866015c5dc80f7185e01141ef833902222c2c1c98a4f0075044602b8bb9007e30d407b8c2f07be30dc09b8c39022218ac5c38083142a031c5f8413780ae2ee407b8c2f008a30dc0d686bb184606c413881370c66020c0408bf100ea01ac5c386a313cd04de0088c33184613746178c271a76304411382030bf103de068803f186a02dc064c38d035d02de02b8bb9076e2e1c0af81cc807f02dc61b803f186203241c38c2e81e7340c5c340c9986e02dc0088c33007e30c41de840900ae2ee41da83b7170e02e40af82b50b6a16546a680f3022e2f4c0bb882f07fe03240a1837681e70e3c58540b7986e015c5dc80b701e62c2c01b80bd00e616a46ba83b702e903ce3ec80b7816e033605c80bd054a2e1a05bc011186600fc61883bd067630bc05b85e70b9a16a402b8bb9008a018c03f80731616054c6f78263022e2f4c06280f7019a020405a83e3034e30b45f882f71a09033602b8bb9185e01140088c33007e30c41de833b016e16a40398b0b022e2f4c5c383bb02be05dc22c86ab019102de53a8011186603fc1cf403f80ae00fa052c13b08c900fe65a829508ca114416a898b0841004611283b1170e029460580571772057c1d68c2f008a004401f8b0b0de2028a027c4e3009d029609b83ad002204a405282250de1029602b8011075a2ee40528bf102b604a45858c2f008a028a052c0790022015c5dc811317a6031421a8c37032e1b9c131822518620fd420088a9016e03ca008c1370022302c0ec8c37014a02445f840a58022302c06685950311004661a80571772029458580b700222fc40ad837502b100460528399002210d461b40a5844a05646188c35021e2f4c1c280a4838f043c5e940a598620cdc02b8bb907be0fec0ff8981038e029418e85cd0baa13e428c8355097e10720ffc3df007a26ac31441f5944232ec2cf41d988e630d2008cb0b016e0044619419380ae2ee40ce81a30326302a008cc351616015c5dc80371422284c1d883af075a2e1c617839300e6028c2d4815502be056c6ba8c0b17e2119c193831b184e30b4008858318710226044823f18220904613827904720eb40ec41cd839a0342064c05f00ae2ee401e808f13ce032413183e31859073602b8bb9007a028a0bbc0571772057c01e8bd3018a01040bb859501ca0ad42d8840b0b1e0f3c2db81a1948230c20bbc057177216d415a404180ae2ee441787cd0b9900fe1cc83ad076205dc6178b870b6a35d403c80b91a9a00fc5f88225034100fe02b8bb90812031c02084e101f200fa0d0c091034107264178bd2834330c40318057177230dc1fa818d01fa37bc18e826317a6068c2c8418980ae2ee40ab80c7186a18040ac417780ae2ee41d88175856a2e1a066c0571772176c0664159875a30ba08fc0c111f5046e2cf85650c0103f61fb8401007e30d2079c129161500ee01d824481a31f6458540a38b4602dc2e8405781fa015c08f8c0a80af046c07e8123161602f402b8c2f00760344079810d17a6062465a8c310de201cc43e85a70802028c2c78c3708d611940d3842317e228ec2db8159186604de1d88b868237046c07e8a1302462c2c05e813702ea05dc303413780ae30bc07e8123161600ec0aa8b87011e16d42d58e1e823703f40688420820f0a840d0896081fb03f461b8c3500ae30bc08384731815041e08d810716162f4c1c983f910f9015e02b8dcb1862072461a81cd186e0fdc09b41cd839203f6235804d035603f20e4c0d108420eb40e482b90a4a07320e4c10d17a6048c5858dcb039230c20e6c46508d6069c33f41c9986e10041c7887c826f21f41c68ca7161503460e480d11862372c5088a1305ba1494299811481a307241bc8c3501a230bc3df81cc81a3034460581c9186a04dc2398151186d07c61c681f0826f03440e487d9026d03460e48c3501a20edc1d68b871866046c0838b0b17a60e341fd81f18746168a068cc35185e1efc65280d1020e30dc5f88bd307f218542cf41c987d630bc0918b0b07ba047c60583950391073665a8c31070a21f41fd83f717a632f461b41c9817a00ec03985a909f21aa41a88c31066a32d20dbc50b184d06be6e58c30832707345f84153831200fe08b8bd28023004401f8239047a304428f8c22815707244b140658156054c032819305420c5c0fa808a815702ac3938007102d054e0a983a70ede07c42b882ef113207fa0c0c5710951054e221876f05de07c42b88607102d02ae224883280cb06040328443035e054c0558352835f01943b78181035e06dc18483a71351054e0db8153074e205a0a9c0650ede06040d781b70096054a0ffc4491119073e000898280cb06dc032818082a711244764065902e1dbc0ff806502a6073a0ffc0070ede01941d3846f03fd07d617c8316836f14fc3b78443036e07d43da857103e107d63b782d90f91)))) (q (q (ReplayFast.packedGroup 6 0x1a9c363870b089614f421d86fd10ee1b4c2a882e9049a1bd408c870308c20fcc35e40bb9bea098205cc97d12fe15fa05bcc47042e2d6205ac1e10f3102a622a847507dd014e1b3805304c1028e0c88ca6813b0bbc4de409b80021ab204ccccf01d2137a04bc2e50371024e1d5806e811f1dd438e405b88b205f402d88a50be9018e2818062801f15440074035806a028a02ac4590125011e05785770aea1ebc02a8dd9008e07ca013c02705a10226092834080b32204044824d10fa1184426820f052a01644278029011e196202cc4f700b1023e27a80588113214402581d1098e2132042c29b02e602a46818218808301043484081883e036a039c34312a9004e17689af0dd2021c00989550c9e0a6c17683b90a9101c633785030916101a036c53f1945018e2458348806704d4019405f9a76061202ecb47042e30fa02bc5b9087d013642b881d11ea1f4a023c251010e2552022c06705ae101411a4043872e04e2020c371087900fe3ab89708077102c0a04037879a0daa017c1f9000900ae14986d08027021c08540118a7a0c82007c29105f2161a002c00518160044007802a802300bc6178013072a2c2a007c00f196a007402b8bb900262c2c0028c0b1422284c008871f0b4602fc5c38c270772173c31a80968023004461983bf005e30bc19c85a70b1e117c1cf402f9b96003a009c005181604a43ec80051816071c61a8c2f1a76304402b8bb9018a017c1ef801118660ce4022807f005e0d5c01b80130b9207940734037802230cc19c805717720f7c022802f03be0d5a017c0571772031402f83df002230cc19c804500fe1884312849b0b920774073400f805e0014605800f002230cc618833b00ae2ee40878b0b022600dc61a81f1071a2e1c04e83b709f22834617402f800a302c007819d186200bc61a83f708d630da017c0051816044c007cc31000a302c5e9800f005e0fec0948c34805f003c5e98c31005e30dc0028c0b00ae2ee40948c3503ea01c2017cc31002230cc5e9802f0b9a29d42db84231aea34cc007803b008200fc02185eb17e1010e02b8bb904762e1c0238119012d010602b8bb9018a05540208bf10c7a1f6c616404182aa001460580571772020c0b286e3170e309c01e80bb011d00ee618801118660cec1de8bd300760dec01785cd14ea0e8427b8c38807f00141278c0a805f00446198c3117a60cec1de800f00ae2ee4062806300fe03ec10980f90f020ac461b8bf1185a34ec6088043005e0e8431b849f038a1a2c611402f810618ac008802e8077015c5dc80c5002230cc19d83bd0c5218b453a8cb9074203ec10980f90f020ac461b8bf1185a020c315802f8d161afa007cbd318620044619805717722c2c01b802f0076003c50d403b96160e3c618402f97a630c40028c0b080200ae0268c36801f18b43188cb90b5e026418e40058082003c00280111866015c5dc807300562e1c05c82b50b6a16c422e8d4d049620bc02e803b17a500ae020800f007e00140c680111866015c5dc802f18620334117802b1a9a01b4378402f805e0202015c00f00ae2ee401f8c2f008a00140c68011186603341178d5f0b5600aa039c081002230cc01f8c2f0672015c5dc8005077e02245c3802f186228b4042402b80e6286c0158b0a805f00445088a13005d022619c82b513820e7a017ccb5068e00bc1dc857f02da052a042c00f002230cc00283bf031a01fc03180cd1bdd02060088c33007e30bc19c800500ae2ee45f884270b32177c07a819a80db045c07e81c8808330d42398004801f01040078b0b034200ae07e8004801f00fc6178395007e01b41318057185e00140d8800f186232d401580b5010a04ba007c0571772011404d80730b4e004461983bf06d219b40078bd30102309c28582c2810b004461981a3144e064a020c03f185e0104585839510f901060208bd304c600fc6178057177202140638bf10106068c2e38c3110fa0e1405b408580822f4c0408c27010a308c138850b187102160208bd30102309c131803f185e001402b8bb9010a142c61c8277185a06a42e38c310112046c05bc1171869022602b8bb902aa057c52c8b86810309a4132826b185a308c61c80850c45010602b8bb9105e0204585804101e5020665c85ad013600fc70f8c2e807f02dc3ec8b0b071e06ba01dc1171615001661b803f002230cc00283bd186200ec61a80571772372c61783df010206ac14a8cb508c600bc4bd88d1000e0412040c057036204ca01dcc351b960e446174005807e30d40028397161600ec038c7d9185d00ee01f8c350722001601d8c3901ee30b40c5803f186a30dc0088c3300fe015c5dc8005161600dc05e8245019216b413784fb074a03440d38b8717e2055c1ba80e4800b00ec61c80f7185a00fc61b81b100ae0204002807104de0e940d58132800b00fc61a80571772017c002806317a630c46e58c2f07be035a040c0c1036d01c661b803b187203dc616818b002230cc03f8057177217042c9859d0bca03445c38081008e02240aa8157012e2fc411c81a7016a09fc0388c268113062c0088c3300fe164c2f2808881a3062c02b8bb902be022608f81b6807703dc616818b002230cc03f8057177209dc01d8c2f02222e1c01e80b901120344064c05d026d022601d8c2f007e30d404480c9161502260888b8700ae) (q (ReplayFast.packedGroup 6 0x93410782950c96003416b806708c21962006c027004a0934019864b00fe09e4017841f00ca102414a82930b0a026c02f820f112a15041c1803d10fe334c17981550f9e003401a810100a2004201ac3b70023027c01a888500222c7c26c8b4a807b019417f82e1069a0b6c44b80a10c16185c0474033804e00943eb402f804e00941498793076604146728523198e093414a805f041e1614325802f06c208d41af82d3082a02da017c15d112e0b6c34740278a1a1c9c12680ab004e0ba415c8523198e1f6432640278e4e14340558295005e0eb4013402f86060fb469d8045059d009e012850d0e4e0c0c013809b12aa0bcc14a80ab00aa329c02287270606143405582ce804f11641da8cc707720fb4291850d0e4e0c0c0558d3b007900962a08025004e14a465140278066009424280270d0a00bc294850d0206125c1ae8072806700942918ce5057212140648483025a009c37480dd0066087443f84c9017d00ce3938013004a1214064850b0102009c243848300de1ba406e804f0cb2132443f4027804a14a42a08cd305560094374848301ba148c15c8ce5090a14c429780130afa03141b683f1075a04b41d8803307da29141288027007b0ae4672872701121c2416740258dd210fc6638057010e15f4178825100860094041803d07ae28da01ec50d087e0eb468f84410e4e02cc1268508804b010c21f808704a2143427a8cc70fb2372c12b82f10afa15dc009834d00ae1ba411c805d075a11040668727015600f43a58063004900f6286843f03b602ac240824d08121504032864d0112087c0e18563025604941518535032a02b406a829f054e00f40468647018616d42c585950552038a066c7d90a1a0d3421f81db0a82149429983e7040a339415c832900ca1c9c204812b018602ac1668089032a070c05680d5011a00f432385b50b16165407184df0ec501761b682e28087021c01480c4804b019418187d91b960d3401282d710fa010c02e4087998e0ed40438606804b0c0c16782d308160092064c0c50a821b2c23240c58afa031421f83ed0a5e031e1d680a4818b094428680c509062772062c57d198e0eb40528a6303d61ba41eb8464817f118444b40bd8836105447440b19a0605ca053c28507a9024617c82a10b1a162c0ea831109be0834662404d854201341568755085e181447a404d80ca0134674873e809f0a3404881db014e21b440488bf009e21141cd8778814f076c1468091014e02c430884c48163104442e40a783b60a3405382470ed1029e30882470ec1027e5c482171539023e04788450e721eaa047c0650aae023c404809f02e1023e188873904361e8c04787d2814333a4320871d0099022e150808a813f07e415088b1117e1f1445c86dd12250246426877f1026233418a88b0802320c43fa80110f6101fe14e850c80fb001c443407b8dbe174c1fe837280130024359407980122542036c0090b85018e1b280eb07dd013e20a88b8806314fc15c81190a8a1494291843f198e0ecc22883ad0c3d00be3748653046e0a5c286402b90c200bc47b401589be20da005c4a718d1002600480070012131c02581d10e050026004800b0d4e1c3c0b085e10b02324433186f508c2237c45986d308162354377400b81621b92004c70f0162005400482e700f601fc03c8a511732002c6004015801201ec03f807907860c0c37286d305f2300c0058b9c80130024015845b002a02f435e401580121b9435e8009002a0954015809102f6013c30b80310e71013e2ad804f0a7e01ec03f80790b2e36fc19286f90866075c12180410df900c617a8151027d0056372802b012201ec03e801506061b4c17c8bfa802b01ec03e8014805701f4018809f005601e45cb816f146a018a018c02b001214fc03c8da304aa013c3628031046602fc0598149086e075c2ad8559020a1ef4381806d018e02842c18b8909562e6a050cba117522dac20082d680db002405f84531b46018e0b68606806300c4004804f04aa01e41d880630e061ef40634031805601b41d886c50012013c12a8da300f2066403187030062097c00480630e06010403c89b502ce02842558583173502865c18b8516fa2e2418782288063095435c803100de12942518b8a80db01e4004806d0762018c38187bd018901b6027825507622e42015c00900da013c015409f88c21bd2015c06d001200ac286406d87620a0200ac2e717f1002e29f816d13d9002604a806d040201e403f807d172a00242c48b9c801301fc0368079012a00245d680c90b062eaa004c09500f201fc0368201002a2e741f0853716d203245d586f508022e9414a807900fe002c004809f014212842588b8d056e17bc0fe406d812a029c03c807d12a601b2053c0c907c2025403c8669014e156c2ac83030e061ef411180d7018e14dc06640a787c219a429f80d10d82035c06c80a7017e15bc13940d78192025403d80790db503461f086c905e21ada066c0cd0dea01e42c18ba908022daa066c079173e2e6c5b3840108be1cba064c3e108c9031e5c78baf09562e9a05fc6c90d9a33b205ec6e512ee1b4a058c0bd0e1e1be448f841f05d202fc32a85b30dde1bd4375845d0162262c38140bf80f601fc2188c8b0e4902f638780bd005202fa062c079094a129c5d484e30bed02fe3a88525028902f60c0807f00fa) (ReplayFast.packedGroup 6 0x9e25b8303025a009c16180668027033c25b830300260034182839105f9009e006812d06023162011c50d06b2096c19f80a70775004e00682d706c20b4c2f180688023219c3f188c5011620aa001c03900b60bb4009801100ba000c0b983ab00460ebc013866f0085009e176805b0536000c12e80bb050628a40dd83a5135d008e01180270ae224b2001c2ed07620ee40138571015e000c00387db0b75004602082ed0536004c008801d076e03c202ec0410841016e69d80b080830a6c176814d0082016c00387db0bf602bc69883b11a0616ea02dc32314520bb408e812b015100d601a88a680b300d444d4057806a21e202ac0351001014e01a87ba80a300d4449404f806a1dda026c0351159012e260800c808f06a418540458f1a03844704043836a003201cc0390055010601c8a46807b0bc4013403983da15d417781bd007a06f42ba857105de00e4197403d84a6011c0bf4039812a0f4201bc4cf001900ce6318c5f084e2ff200bc017022900ae00b8ca2804f005c2bf4023802e15a2004c00d0992003426888aa800f009c005802b00122304004802b000e00cc4364007804600240158841004e001c20f8457100a08ac1e48373118500ce0158009117a0b14006402b804e002c48f800705de008c0de82e9137a26b44c5828703de00ac0f1805b0952048c09e4023800e009c0118031895200be05180968047002401188c3100a003401382e7005e23040f288bd08ca118401c4023936e009a004c7f9004e008c01b803d006600c427984ef0fbe01c40044033807a00dc01181e3006611c44d9403d804e00dc17c82b1061a001c22c803c806314f4018403d8f6a0c0c0518108806f009c393883680670a8417c85a0805f002c01340238066009a004c0090fb9007e0fc8106802b0d3c0064007802a007c3f780070eba134c410401f804e002c00a8825102223544db8819104e20841ed800c802b001c013800b002a1e3c00f88610dae05aa00fc00b03662354472802f01c21c4a00ac0270e4e009c29e8007002a17fc2c58ce91922185c01184ed0716019413683dd003e0df2011c01519d2185c2ff86091922001c277883705420be413686a5057e33141898311078e065c13a80c100460024280401583ca005200fc53d003e1f44380841f0456130c4314007800e21c2013c0351145001e0138037000e228a01cc36f183e024c634403790ee009a019c00b1139009e01387f9006600dc01c879510ca23e447482a1001a02f41a781d2807300dc01387f9074e1e3c28788e4806f009c01b83a7113900de01387f90066219447c803705da23e40c7885f00720c1c47e403984f6333c27784da806f00cc3f0886510be1c62013c03311461fe40258033004e0d7c19e4027801a106c361867b0c82003420d864f004e0d343b2842910a500d6268800c8067003449082e90066208440c80650016262c41283db104d00ce0058033006a23bc43086a10f1d00d6490800b11c900ce49082e9001a00cc4c584c111cd00ce490806505d2003448f8409069e00cc0f282ae80671e2c1ec898b0f2100be00588ee8047158428a806d00f2018415d40178072008c20480370af600cc00b8d03007209840178023806634ec01980170af215042bd8d03194e0984024803d025a049c01a8a0312d2008c4ef403d802e15ec13080330af2150452989ef0172255c09489d30047060c0114035806604b401a40399a7600ca01ac121130d00ce52b80330d5e24da019c035006615e428e8225014900d601a800d0d5e283a01ac0330af2147406340338a7e150c019800d0d5e00d423f838f14f100d63578035001a15e42a085430a3a372c65a834507e2295c53786d7069e183201bca57140500d629f85430d5e11fc54240338a7e150c357847f126d00be006841b03cd005e28585410a7e01dc01785410a3614fc3a9822505922904025801703de00e448c402f8a8614fc00680331b960e5c210802e8067150429f80770a161d4a017c39514dd00a60e783c2801b00bc006800b110214e4014822b081221f420f806509d500be014802f001a22042778071110900a6014888280630244276400983ca15341b981f905420be401885d30c2201ec1e284ff09fa032c0044031892626c2017c00b001900a600684c300162202006c8870096221c00682b2804b1164178809502f2009400b89a3017604c40768670804b0a5c116400d80fa1214248888700b200943b581db001a0c343fa82a10132137c30c85ff0c1208d46de400d8052003440180130f3900364438029092201642a580990d3a0034009823512f20102006c1d100190096014849100b200bc01281db0d21009644380250026200c45a86f2805f124402c888701de00bc04c869d0d4a13d4020402f910e10b40cf4029910e159c11c849100b21214013842d10160ea46478037101d009e242843f03b611fc3794025882605a2008c77d00a5003626384d10f95002e393800d001600a4012824d08d602cc4ed807e801b0ba4005803108c9002e006891f0022044c43b88a51242009417482b90a4610fc1d98cc70a4204d42548249004e0a6417581db00620934037820f08120014035837d0016225c3bf8761009a1da2008c00d1242009417482b90a4610fc1d98cc70a4212a41248945004e017c14c8147025d00363938025004e))) (q (q (ReplayFast.packedGroup 5 0x3244324858d001a00443ad400d80ae102446f8461001a0132014c75f0092134c411401b807e037c00d8005800a010c0fc889708c200a402684d30ec100a636f80288037082410380590036135a014c04f01c20142001c72700050006000802880b700041654059800232aa02bc56d000501562ac800280a70004463405180021de2027c00110d90136000880880930004403404780022312022c0011085010600087f2806b00044394031800221d2011c00b0f0d0066000886e8027107c0014011800221bc3e887ec80172224005800110da06cc032801305a62162005c00100062224009886d001626dc23088b30cb6197467485b3002622343fb81e50552223c01185108003000c1748000801b008c50040018006002c0018037007e0004018891f081200d40208047009200341a6837f003230741248bb5008a008c3cb82af11d500360018041007e00440064049816a00c2020c03f006a019400081ef03f6184c1d5805b038201bc02e80410089003614a800c808f00fc0424045806200d4022403b956600ec5df40398022000a006cc1d1836003457f402f8a9a153c44b400180060bbc22c84a9005e02740de83c100020cca018c003009200c4001804905de06f417483330782027422c84a90003000c13e82e90002329c0238039025d01260248499000501260018049006a0134005881a809b000c024800b10461d7c415832b0046000c226891f081211844c98a008093000c01a806505d2262c0248119002a01340288461009d01462798026809f000c48f84090f46153c02f404d8986225a024c003006a0ba44c584c310390106001891f081226b419181b105ea216201fc98b000500e600183190c0e07a401f8039130616ea01ac921000500ce01a8032805b082410380b3005a041201fc1a50cce0cb201ac1cb001a0182012c22b0005002600580038092034c0018051004e0162001c009006a13cc0298009006a13bc0268003004a00fa004c0ef001200fe02a805900a2013c07082670c82015c32d80408013002402684f10006014a004c03f001101866348bff084e319202ec05d1779017e0118a3c80bb2acc0068bbe809300dc01a4043803a00dc433404188c2004c459400d8712003201dc38f0019001e2298006807315c40034027889200ea009c41100190046009801d0021008e1b7800c803b13240064013845604b44c54011801a00740098727099e002c462886705f2004200ec7270fb2247c096800d194e34ec4c5801b05be081c002861b04220e1c60e401380260464096891e80271c9c3ec800b194e34ec681801b003a012465a80230a16033c01382310025) (ReplayFast.packedGroup 3 0x7940df400d800e00dc005c86703a2009402287f10026000442d8855004e00840b1802b0ecd001e0018009000e12840214007800e130c00487fa800f012c15084f5000e0be44e185a50c320c44146850c800f002401a400587a6000c01f800b00ae00b408b805b021a004c14a8009001a00ec0028007007a07bc105400d807e002c02b802d114a044c086811700260a5400480ff001a01d4002845f178100361d883b70065002e01f800b08b200e40dc803d041e00240f780390415002e02b80130012019401f801b00860034005802309861e22006c00d0b7e006400f8896801b015c204802f005200541f2863f0c8e)) (q (ReplayFast.packedGroup 2 0x1e82000c037000e00940098065029e102400081d1001a154427a80110092014c00c804f054211841e584770cb619d426a84ea8023009420482f90022061c411401185f20154150850d051a0c4430c85a5198a07dc25b8527002d001e0068007002220ac02380bf0dbd00460038031001a001c3fe82a104f6) (ReplayFast.packedGroup 1 0x240018005000e000401b800b0542240c4d8820d139d002e00e800a800f00dc01a4005803a00dc004882b004a000c000803700821fc40078029000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24412 : (runProg 6 (evenMask 217) (s24412,get4 s24412 0) p24412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h48 h52 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24412 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,Z6380,Z961,Z961⟩,⟨Z2207,(R Z7356 u28 28),Z2207,Z2207⟩,Z3564⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5526 u29 29) u93 93) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z6664,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2518 57),Z7799,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3863⟩,⟨⟨(R u76 Z522 76),Z5902,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1600 u93 93),Z6799,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2848 u56 56),(R (R Z4402 u29 29) u93 93)⟩,⟨⟨Z703,Z6136,Z703,Z703⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6939,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,(R u63 Z3230 63),(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5382 u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z6440,Z1023,Z1023⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z7548,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3632⟩,⟨⟨(R u7 Z309 7),(R (R Z5562 u29 29) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1239 57),Z6725,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2613,Z3886⟩,⟨⟨(R u76 Z586 76),Z5984,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1640,Z6822,Z1640,Z1640⟩,(R u121 Z2954 121),(R Z4508 u100 100)⟩,⟨⟨(R u71 Z740 71),Z6206,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1894 u38 38),Z7008,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3333,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5435,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z6512,Z1088,Z1088⟩,⟨Z2347,Z7602,Z2347,Z2347⟩,Z3708⟩,⟨⟨(R u7 Z342 7),Z5626,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1366 u28 28),Z6749,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u52 Z2669 52),Z4224⟩,⟨⟨Z621,Z6028,Z621,Z621⟩,⟨(R u65 Z1694 65),Z6848,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z2996 121) 126),Z4644⟩,⟨⟨Z811,Z6272,Z811,Z811⟩,⟨(R u7 Z1993 7),(R Z7134 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3388,Z5239⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5482,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u118 118),Z6580,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7744 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3763⟩,⟨⟨Z459,(R Z5755 u107 107),Z459,Z459⟩,⟨Z1393,Z6773,Z1393,Z1393⟩,(R Z2744 u61 61),Z4352⟩,⟨⟨(R Z676 u30 30),Z6072,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u102 Z1756 102),Z6878,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R (R Z3094 u28 28) u64 64),(R Z4947 u90 90)⟩,⟨⟨(R u20 Z875 20),Z6340,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2157,Z7258,Z2157,Z2157⟩,Z3451,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5347 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),Z6398,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2242,Z7412,Z2242,Z2242⟩,Z3572⟩,⟨⟨Z247,(R (R (R Z5542 u29 29) u93 93) u107 107),Z247,Z247⟩,⟨(R u71 Z1174 71),Z6700,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2542 121),Z3873⟩,⟨⟨(R u76 Z574 76),Z5958,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1604 u127 127),Z6807,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2877 u103 103) u127 127),(R (R Z4406 u29 29) u93 93)⟩,⟨⟨(R u7 Z710 7),Z6160,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z6962,Z1822,Z1822⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5016⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5395 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1047 u29 29),(R Z6456 u28 28),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2313,Z7579,Z2313,Z2313⟩,Z3644⟩,⟨⟨(R u7 Z317 7),(R (R Z5577 u29 29) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6731,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2629,(R (R Z4068 u29 29) u93 93)⟩,⟨⟨(R u76 Z590 76),Z5996,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1649,(R Z6829 u28 28),Z1649,Z1649⟩,(R u121 Z2958 121),Z4582⟩,⟨⟨(R u71 Z748 71),Z6224,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1905 102),Z7021,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3352,Z5216⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5445 u100 100) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R Z6536 u28 28),Z1105,Z1105⟩,⟨(R u62 (R u48 Z2360 48) 62),Z7615,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3716⟩,⟨⟨(R u1 Z398 1),(R (R Z5663 u100 100) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z6755,Z1375,Z1375⟩,(R u52 (R u20 Z2676 20) 52),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z632,Z6042,Z632,Z632⟩,⟨(R u65 Z1701 65),Z6853,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3021 57),Z4704⟩,⟨⟨(R u65 Z840 65),Z6294,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,Z7155,Z2083,Z2083⟩,Z3417,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5495,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z6602,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z7751 u28 28),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,Z3820⟩,⟨⟨(R u76 Z467 76),Z5766,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1439 76),Z6782,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2767 u118 118),(R (R (R Z4374 u29 29) u93 93) u100 100)⟩,⟨⟨Z683,Z6086,Z683,Z683⟩,⟨Z1765,Z6911,Z1765,Z1765⟩,(R Z3120 u128 128),Z4961⟩,⟨⟨Z897,Z6354,Z897,Z897⟩,⟨Z2171,Z7275,Z2171,Z2171⟩,Z3471,(R (R (R Z5313 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5357 u90 90) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z6410 u28 28),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u48 Z2247 48),(R Z7491 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3610⟩,⟨⟨(R Z270 u38 38),(R (R Z5547 u29 29) u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u20 Z1193 20),Z6715,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2560,Z3877⟩,⟨⟨(R u76 Z578 76),Z5968,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6811,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2941 57),(R (R Z4416 u29 29) u93 93)⟩,⟨⟨(R u7 Z719 7),Z6180,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1832 52),Z6970,(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z3320,Z5031⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,Z6472,Z1072,Z1072⟩,⟨(R Z2320 u61 61),(R Z7590 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3651⟩,⟨⟨(R u71 Z328 71),(R Z5593 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z6737,Z1341,Z1341⟩,Z2658,Z4092⟩,⟨⟨(R u76 Z594 76),Z6004,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1657 u128 128),Z6833,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2962 121),(R Z4592 u107 107)⟩,⟨⟨Z758,Z6244,Z758,Z758⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7058 u28 28),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3372,(R (R (R Z5223 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5452 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R Z6548 u28 28),Z1113,Z1113⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7649 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3733⟩,⟨⟨(R u65 Z418 65),(R Z5670 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,Z6761,Z1381,Z1381⟩,(R u52 (R u20 Z2686 20) 52),(R Z4308 u90 90)⟩,⟨⟨(R Z650 u93 93),Z6052,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1734 u38 38),Z6859,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u63 (R u57 Z3031 57) 63),Z4929⟩,⟨⟨(R u65 Z849 65),Z6308,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2115 121),Z7185,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427,Z5269⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5513 u29 29) u93 93),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1145 7),Z6620,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2458 48),(R Z7765 u28 28),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3830⟩,⟨⟨(R u76 Z481 76),(R Z5792 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1546 126),Z6786,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u62 Z2781 62),(R (R Z4384 u29 29) u93 93)⟩,⟨⟨Z689,Z6100,Z689,Z689⟩,⟨Z1779,(R Z6922 u28 28),Z1779,Z1779⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4971 u29 29) u93 93)⟩,⟨⟨(R Z913 u84 84),(R Z6364 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2186,(R Z7322 u28 28),Z2186,Z2186⟩,Z3505,(R Z5321 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5374 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),Z6422,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2256,Z7515,Z2256,Z2256⟩,Z3616⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5555 u29 29) u93 93) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1217 120),Z6720,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R (R Z2607 u116 116) u118 118),Z3881⟩,⟨⟨(R u76 Z582 76),Z5974,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1634,Z6817,Z1634,Z1634⟩,(R u121 Z2950 121),(R Z4474 u100 100)⟩,⟨⟨(R u7 Z725 7),(R Z6194 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R Z6995 u28 28),Z1871,Z1871⟩,Z3324,(R (R (R Z5194 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5425 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z6496 u28 28),Z1076,Z1076⟩,⟨Z2342,(R Z7596 u28 28),Z2342,Z2342⟩,Z3666⟩,⟨⟨(R u7 Z336 7),Z5612,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1360,Z6742,Z1360,Z1360⟩,(R Z2663 u116 116),Z4114⟩,⟨⟨(R u76 Z598 76),Z6016,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1666 1),(R Z6841 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4614 u107 107)⟩,⟨⟨Z787,Z6260,Z787,Z787⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z7097 u28 28),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3382,(R (R Z5231 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5473 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u118 118),(R Z6568 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7734 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3758⟩,⟨⟨(R u65 Z430 65),(R Z5693 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,Z6768,Z1389,Z1389⟩,Z2723,(R Z4324 u100 100)⟩,⟨⟨Z654,(R Z6064 u28 28),Z654,Z654⟩,⟨(R u102 Z1743 102),Z6865,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u121 Z3046 121),(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R u65 Z856 65),Z6320,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2128 121),Z7224,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443,(R Z5280 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5519 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z6638,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u48 Z2477 48) u64 64),Z7778,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3858⟩,⟨⟨(R Z515 u12 12),Z5826,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 Z1560 63),Z6793,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u63 Z2839 63),(R (R Z4391 u29 29) u93 93)⟩,⟨⟨Z699,Z6120,Z699,Z699⟩,⟨Z1790,Z6929,Z1790,Z1790⟩,(R u126 Z3205 126),Z4986⟩,⟨⟨(R u20 Z926 20),Z6372,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2196,(R Z7333 u28 28),Z2196,Z2196⟩,Z3525,(R (R (R Z5332 u29 29) u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5340 u90 90) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z6386,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2209,Z7364,Z2209,Z2209⟩,Z3566⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5527 u29 29) u93 93) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),Z6672,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2535 121),Z7822,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3864⟩,⟨⟨(R u76 Z525 76),Z5950,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6800,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u120 Z2852 120),(R (R Z4403 u29 29) u93 93)⟩,⟨⟨Z704,Z6144,Z704,Z704⟩,⟨(R (R Z1817 u103 103) u107 107),Z6946,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u63 Z3231 63),(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5384 u90 90) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1027,Z6446,Z1027,Z1027⟩,⟨Z2295,(R Z7568 u28 28),Z2295,Z2295⟩,Z3633⟩,⟨⟨(R u7 Z310 7),(R (R Z5564 u29 29) u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1276 121),Z6727,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u52 Z2619 52),Z3898⟩,⟨⟨(R u76 Z587 76),Z5988,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1643,Z6823,Z1643,Z1643⟩,(R u121 Z2955 121),(R Z4554 u107 107)⟩,⟨⟨(R u71 Z742 71),Z6208,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1895 u38 38),Z7009,(R Z1895 u38 38),(R Z1895 u38 38)⟩,Z3339,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1102 u30 30),Z6520,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2348,Z7604,Z2348,Z2348⟩,Z3710⟩,⟨⟨Z387,Z5627,Z387,Z387⟩,⟨Z1369,Z6751,Z1369,Z1369⟩,(R u52 (R u20 Z2670 20) 52),Z4240⟩,⟨⟨(R Z623 u29 29),Z6032,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1695 65),Z6849,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z2997 121) 126),Z4674⟩,⟨⟨(R u1 Z814 1),Z6280,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),Z7145,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3390,Z5241⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5483,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z6588,Z1129,Z1129⟩,⟨(R u63 Z2413 63),(R Z7745 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3764⟩,⟨⟨(R Z461 u12 12),(R Z5759 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u76 Z1426 76),Z6775,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2761,Z4364⟩,⟨⟨Z679,Z6074,Z679,Z679⟩,⟨(R u102 Z1757 102),Z6880,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z3107,(R (R Z4952 u29 29) u93 93)⟩,⟨⟨(R u20 Z877 20),Z6348,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2159,Z7261,Z2159,Z2159⟩,Z3458,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5353 u90 90) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,Z6400,Z969,Z969⟩,⟨(R u48 Z2243 48),(R Z7413 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3574⟩,⟨⟨Z261,(R (R Z5543 u29 29) u93 93),Z261,Z261⟩,⟨(R u71 Z1175 71),Z6708,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2544 121),Z3874⟩,⟨⟨(R u76 Z575 76),Z5960,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6808 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u120 (R u104 Z2914 104) 120),(R (R Z4407 u29 29) u93 93)⟩,⟨⟨(R u7 Z713 7),Z6168,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1826 52),Z6964,(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z3317,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5403 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u29 29),Z6460,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2316 u61 61),Z7581,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3645⟩,⟨⟨(R u71 Z324 71),(R (R Z5579 u29 29) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6732,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2632,(R Z4076 u100 100)⟩,⟨⟨(R u76 Z591 76),Z5998,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1654 u128 128),Z6830,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2959 121),Z4584⟩,⟨⟨(R u71 Z749 71),Z6232,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1923 u103 103),Z7024,(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3353,Z5217⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5448 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R Z6538 u28 28),Z1107,Z1107⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7622,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3719⟩,⟨⟨(R u1 Z402 1),(R Z5666 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1376,Z6756,Z1376,Z1376⟩,(R u52 Z2680 52),(R Z4274 u90 90)⟩,⟨⟨(R Z646 u93 93),Z6044,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),Z6855,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3022 57),Z4716⟩,⟨⟨(R u65 Z843 65),Z6296,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2086 57),Z7175,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3422,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5509 u29 29) u93 93) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z6604,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R Z7753 u28 28),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,Z3823⟩,⟨⟨(R u76 Z470 76),Z5774,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6783 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2769 u118 118),(R (R (R Z4375 u29 29) u93 93) u100 100)⟩,⟨⟨Z684,Z6090,Z684,Z684⟩,⟨Z1767,Z6916,Z1767,Z1767⟩,(R Z3121 u116 116),(R (R Z4966 u29 29) u93 93)⟩,⟨⟨Z909,Z6356,Z909,Z909⟩,⟨Z2177,(R Z7297 u28 28),Z2177,Z2177⟩,Z3472,(R (R Z5315 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5358 u90 90) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),(R Z6412 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u48 Z2248 48),Z7494,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3613⟩,⟨⟨(R u102 Z291 102),(R (R Z5549 u29 29) u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u20 Z1199 20),Z6716,(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R u52 Z2573 52),Z3878⟩,⟨⟨(R u76 Z579 76),Z5969,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6812,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2947 57),Z4430⟩,⟨⟨(R u7 Z720 7),Z6184,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,Z6975,Z1833,Z1833⟩,Z3321,Z5032⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5421 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1073 u93 93),Z6480,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2332,(R Z7591 u28 28),Z2332,Z2332⟩,Z3661⟩,⟨⟨(R u71 Z330 71),(R Z5594 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1353,(R Z6738 u28 28),Z1353,Z1353⟩,(R Z2660 u116 116),Z4098⟩,⟨⟨(R u76 Z595 76),Z6006,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1658 u128 128),Z6835,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 Z2963 121),(R Z4598 u107 107)⟩,⟨⟨(R u48 Z774 48),Z6248,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u102 Z1957 102),(R Z7072 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3373,(R (R Z5225 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5465,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z6554 u28 28),Z1114,Z1114⟩,⟨(R u126 Z2384 126),(R Z7693 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3735⟩,⟨⟨(R u65 Z421 65),(R (R Z5674 u100 100) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z6764,Z1384,Z1384⟩,Z2719,(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R Z651 u93 93),Z6056,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1735 u38 38),Z6860,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z3032 57),Z4931⟩,⟨⟨(R u65 Z851 65),(R Z6310 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2117 121),(R Z7217 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428,Z5272⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5515 u29 29) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1146 7),Z6626,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2461 48),(R Z7767 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3833⟩,⟨⟨(R Z491 u90 90),(R Z5802 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6787,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u62 Z2790 62),(R (R (R Z4386 u29 29) u93 93) u107 107)⟩,⟨⟨Z692,Z6108,Z692,Z692⟩,⟨Z1787,Z6923,Z1787,Z1787⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z4973 u29 29) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6366,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2187,Z7323,Z2187,Z2187⟩,Z3506,(R (R (R Z5327 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5376 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z6424,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u48 Z2259 48),(R Z7523 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3618⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5557 u29 29) u93 93) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1223 120),(R Z6721 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R Z2608 u116 116) u118 118),Z3882⟩,⟨⟨(R u76 Z583 76),Z5976,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1635,Z6818,Z1635,Z1635⟩,(R u121 Z2951 121),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z6196 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1885,Z7002,Z1885,Z1885⟩,Z3325,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5426 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z6500,Z1077,Z1077⟩,⟨Z2344,Z7598,Z2344,Z2344⟩,Z3668⟩,⟨⟨(R u7 Z337 7),Z5615,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1362 u28 28),Z6744,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R Z2664 u116 116),Z4116⟩,⟨⟨Z599,Z6018,Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z6842 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4616 u107 107)⟩,⟨⟨(R u76 Z790 76),Z6262,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R u102 Z1975 102) u118 118),Z7100,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3384,(R (R Z5233 u29 29) u93 93)⟩⟩,⟨⟨⟨Z88,(R Z5475 u107 107),Z88,Z88⟩,⟨(R Z1125 u118 118),Z6570,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2401,(R Z7737 u28 28),Z2401,Z2401⟩,Z3759⟩,⟨⟨(R u65 Z431 65),(R Z5696 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,(R Z6769 u28 28),Z1390,Z1390⟩,Z2731,Z4330⟩,⟨⟨Z657,Z6066,Z657,Z657⟩,⟨(R u102 Z1744 102),Z6866,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z3048 121),(R (R Z4943 u90 90) u107 107)⟩,⟨⟨Z864,Z6324,Z864,Z864⟩,⟨(R Z2131 u107 107),(R Z7250 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3445,Z5286⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5522 u29 29) u93 93) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z6644,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z7779,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,Z3859⟩,⟨⟨(R Z517 u12 12),Z5828,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1574 u29 29),Z6794,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u63 Z2840 63),(R (R Z4392 u29 29) u93 93)⟩,⟨⟨Z700,Z6128,Z700,Z700⟩,⟨Z1791,Z6931,Z1791,Z1791⟩,(R u126 Z3206 126),(R Z4992 u100 100)⟩,⟨⟨Z928,Z6374,Z928,Z928⟩,⟨Z2198,Z7334,Z2198,Z2198⟩,Z3528,(R (R (R Z5334 u29 29) u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5344 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),Z6390,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2210,Z7367,Z2210,Z2210⟩,Z3569⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5528 u29 29) u93 93) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),Z6690,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2538 121),Z7827,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3866⟩,⟨⟨(R Z545 u107 107),Z5954,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6803,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u120 Z2855 120),(R (R Z4404 u29 29) u93 93)⟩,⟨⟨Z705,Z6148,Z705,Z705⟩,⟨Z1820,Z6960,Z1820,Z1820⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5013⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5391 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1044 u29 29),Z6448,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2304,Z7572,Z2304,Z2304⟩,Z3637⟩,⟨⟨(R u7 Z315 7),(R (R Z5573 u29 29) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),Z6728,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u52 Z2620 52),Z4062⟩,⟨⟨(R u76 Z588 76),(R Z5990 u28 28),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1644,Z6825,Z1644,Z1644⟩,(R u121 Z2956 121),(R Z4555 u107 107)⟩,⟨⟨(R u71 Z745 71),Z6212,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1897,Z7016,Z1897,Z1897⟩,Z3341,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5438,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z6524,Z1103,Z1103⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7612,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3713⟩,⟨⟨(R u1 Z389 1),Z5638,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z6752,Z1372,Z1372⟩,(R u52 Z2674 52),(R Z4254 u90 90)⟩,⟨⟨(R Z625 u29 29),Z6036,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1698 65),Z6850,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3018,Z4696⟩,⟨⟨(R u1 Z817 1),Z6284,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),Z7148,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3413,Z5242⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5486,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),Z6592,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R Z7748 u28 28),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,Z3801⟩,⟨⟨(R Z462 u12 12),Z5762,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1427,Z6776,Z1427,Z1427⟩,Z2764,(R (R Z4371 u29 29) u93 93)⟩,⟨⟨Z680,Z6076,Z680,Z680⟩,⟨Z1758,(R Z6891 u28 28),Z1758,Z1758⟩,(R (R Z3118 u116 116) u128 128),Z4958⟩,⟨⟨(R u20 Z879 20),Z6350,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2162,Z7262,Z2162,Z2162⟩,Z3469,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z971 20),Z6404,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2244,Z7416,Z2244,Z2244⟩,Z3575⟩,⟨⟨Z268,(R (R Z5545 u29 29) u93 93),Z268,Z268⟩,⟨Z1182,Z6713,Z1182,Z1182⟩,(R u121 Z2547 121),Z3875⟩,⟨⟨(R u76 Z576 76),Z5962,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1606,Z6809,Z1606,Z1606⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z4408 u29 29) u93 93)⟩,⟨⟨(R u7 Z714 7),Z6172,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,Z6965,Z1827,Z1827⟩,Z3318,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5406 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,Z6464,Z1053,Z1053⟩,⟨(R Z2318 u61 61),(R Z7588 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3647⟩,⟨⟨(R u71 Z325 71),(R (R Z5582 u29 29) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u28 28),Z6733,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2652,(R Z4086 u107 107)⟩,⟨⟨(R u76 Z592 76),Z6000,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1655 u128 128),Z6831,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z2960 121),(R Z4590 u107 107)⟩,⟨⟨(R u71 Z751 71),Z6236,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7026,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3355,Z5218⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5449 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R Z6542 u28 28),Z1108,Z1108⟩,⟨(R u62 Z2367 62),Z7627,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3722⟩,⟨⟨(R u1 Z404 1),(R Z5667 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1377,Z6758,Z1377,Z1377⟩,(R u52 (R u20 Z2681 20) 52),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z647,Z6046,Z647,Z647⟩,⟨Z1712,Z6856,Z1712,Z1712⟩,(R u63 (R u57 Z3029 57) 63),(R Z4921 u90 90)⟩,⟨⟨(R u65 Z845 65),Z6300,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2089 57),Z7179,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3424,(R Z5256 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5511 u29 29) u93 93),Z141,Z141⟩,⟨(R u7 Z1141 7),Z6606,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z7756 u28 28),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z3824⟩,⟨⟨(R u76 Z477 76),Z5777,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1541 126),Z6784,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2770 u118 118),(R (R (R Z4376 u29 29) u93 93) u100 100)⟩,⟨⟨Z686,Z6092,Z686,Z686⟩,⟨Z1770,Z6919,Z1770,Z1770⟩,(R (R Z3123 u116 116) u128 128),(R (R (R Z4967 u29 29) u93 93) u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6360,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2183,Z7300,Z2183,Z2183⟩,Z3501,(R (R Z5318 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5361 u90 90) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z6416,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u48 Z2253 48),Z7498,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3614⟩,⟨⟨(R u102 Z293 102),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1206 u56 56),Z6718,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u52 Z2576 52),Z3879⟩,⟨⟨(R u76 Z580 76),Z5970,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6814,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R u57 Z2948 57) u61 61),(R Z4434 u107 107)⟩,⟨⟨(R u7 Z722 7),Z6188,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1834 52),Z6976,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3322,Z5034⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u93 93),Z6484,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2336,(R Z7593 u28 28),Z2336,Z2336⟩,Z3663⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5596 u100 100),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1355,Z6740,Z1355,Z1355⟩,(R Z2661 u116 116),Z4102⟩,⟨⟨(R u76 Z596 76),Z6008,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1659,(R Z6839 u28 28),Z1659,Z1659⟩,(R u121 Z2964 121),(R Z4602 u107 107)⟩,⟨⟨(R Z779 u12 12),Z6252,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z7085 u28 28),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3375,(R (R Z5227 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5467,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,(R Z6556 u28 28),Z1116,Z1116⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7714,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3737⟩,⟨⟨(R u65 Z422 65),(R (R Z5678 u100 100) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z6766,Z1387,Z1387⟩,Z2720,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨Z652,Z6060,Z652,Z652⟩,⟨Z1736,Z6862,Z1736,Z1736⟩,(R u57 Z3033 57),Z4932⟩,⟨⟨(R u65 Z853 65),(R Z6312 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2119 121),Z7218,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430,Z5275⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5516 u29 29) u93 93),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),Z6628,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2467 48),Z7769,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3835⟩,⟨⟨Z493,(R Z5805 u107 107),Z493,Z493⟩,⟨Z1553,Z6790,Z1553,Z1553⟩,Z2825,(R (R (R Z4387 u29 29) u93 93) u107 107)⟩,⟨⟨Z695,Z6112,Z695,Z695⟩,⟨Z1788,Z6925,Z1788,Z1788⟩,(R u126 Z3198 126),(R (R Z4975 u29 29) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6368,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2188,Z7325,Z2188,Z2188⟩,Z3519,(R (R (R (R Z5328 u29 29) u90 90) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5377 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z6428,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R Z2266 u12 12),(R Z7524 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3619⟩,⟨⟨(R u7 Z306 7),(R (R Z5560 u29 29) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6722,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R Z2611 u118 118),Z3883⟩,⟨⟨(R u76 Z584 76),Z5978,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1637,(R Z6819 u28 28),Z1637,Z1637⟩,(R u121 Z2952 121),(R Z4490 u100 100)⟩,⟨⟨(R u71 Z736 71),Z6200,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1888,Z7003,Z1888,Z1888⟩,Z3326,(R (R Z5196 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5427 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z6504,Z1079,Z1079⟩,⟨Z2345,Z7599,Z2345,Z2345⟩,Z3670⟩,⟨⟨(R u7 Z339 7),(R Z5617 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),Z6745,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2665,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨Z606,Z6020,Z606,Z606⟩,⟨(R u65 Z1689 65),(R Z6844 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u57 Z2972 57) 62),Z4632⟩,⟨⟨(R u76 Z796 76),Z6264,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1990 7),(R Z7129 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3385,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5476 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u118 118),Z6572,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u48 Z2402 48),(R Z7741 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3760⟩,⟨⟨Z436,(R Z5700 u100 100),Z436,Z436⟩,⟨Z1391,Z6770,Z1391,Z1391⟩,Z2735,(R Z4334 u107 107)⟩,⟨⟨Z661,Z6068,Z661,Z661⟩,⟨Z1746,Z6868,Z1746,Z1746⟩,(R u121 Z3059 121),(R Z4944 u90 90)⟩,⟨⟨(R u20 Z866 20),Z6328,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z2136,(R Z7253 u28 28),Z2136,Z2136⟩,Z3446,Z5287⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z6650,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2509 57),Z7781,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3860⟩,⟨⟨(R Z518 u12 12),Z5833,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1584,Z6795,Z1584,Z1584⟩,(R u63 Z2842 63),(R (R Z4399 u29 29) u93 93)⟩,⟨⟨Z701,(R Z6130 u28 28),Z701,Z701⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6933,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R u126 Z3209 126),(R Z4996 u100 100)⟩,⟨⟨Z943,Z6376,Z943,Z943⟩,⟨Z2202,(R Z7354 u28 28),Z2202,Z2202⟩,Z3550,(R (R (R Z5335 u29 29) u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5346 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z967 u84 84),Z6392,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2212,Z7370,Z2212,Z2212⟩,Z3570⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5530 u29 29) u93 93) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z6692,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2541 121),Z7831,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3868⟩,⟨⟨(R u76 Z573 76),Z5956,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6806,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u120 Z2858 120),(R (R Z4405 u29 29) u93 93)⟩,⟨⟨(R u7 Z707 7),Z6154,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u52 Z1821 52),(R Z6961 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5015⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5392 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z6452,Z1046,Z1046⟩,⟨Z2310,(R Z7578 u28 28),Z2310,Z2310⟩,Z3642⟩,⟨⟨(R u7 Z316 7),(R (R Z5575 u29 29) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6730,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u52 Z2623 52),(R (R Z4067 u29 29) u93 93)⟩,⟨⟨(R u76 Z589 76),(R Z5992 u28 28),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1646,Z6826,Z1646,Z1646⟩,(R u121 Z2957 121),Z4570⟩,⟨⟨(R u71 Z746 71),Z6218,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1902 102),Z7019,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3351,(R (R Z5208 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5444 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1104,Z6532,Z1104,Z1104⟩,⟨(R u62 Z2354 62),Z7614,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3715⟩,⟨⟨(R u1 Z392 1),Z5639,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z6754 u28 28),Z1373,Z1373⟩,(R u52 (R u20 Z2675 20) 52),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩,⟨⟨Z629,Z6040,Z629,Z629⟩,⟨(R u65 Z1700 65),Z6852,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u63 (R u57 Z3019 57) 63),Z4702⟩,⟨⟨(R u1 Z823 1),Z6292,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),Z7154,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3415,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5494,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z6600,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z7750 u28 28),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3806⟩,⟨⟨(R Z464 u12 12),Z5763,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u76 Z1430 76),Z6780,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2766 u118 118),(R (R Z4372 u29 29) u93 93)⟩,⟨⟨Z681,Z6080,Z681,Z681⟩,⟨(R Z1762 u100 100),Z6908,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z3119 u116 116) u128 128),Z4960⟩,⟨⟨Z882,Z6352,Z882,Z882⟩,⟨Z2164,Z7265,Z2164,Z2164⟩,Z3470,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5355 u90 90) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),Z6408,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2245,Z7490,Z2245,Z2245⟩,Z3579⟩,⟨⟨(R Z269 u38 38),(R (R Z5546 u29 29) u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u20 Z1187 20),Z6714,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u121 Z2548 121),Z3876⟩,⟨⟨(R u76 Z577 76),Z5964,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1614,Z6810,Z1614,Z1614⟩,(R u57 Z2940 57),(R (R Z4415 u29 29) u93 93)⟩,⟨⟨(R u7 Z716 7),Z6176,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1828 52),Z6968,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3319,Z5030⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5418 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u93 93),Z6468,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2319 u61 61),(R Z7589 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3649⟩,⟨⟨(R u71 Z327 71),(R Z5588 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6735,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2657,Z4090⟩,⟨⟨(R u76 Z593 76),Z6002,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1656 u128 128),Z6832,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 Z2961 121),(R Z4591 u107 107)⟩,⟨⟨Z754,Z6240,Z754,Z754⟩,⟨(R u104 (R u102 Z1952 102) 104),Z7035,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3359,(R (R Z5222 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5450 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,(R Z6544 u28 28),Z1110,Z1110⟩,⟨(R u126 Z2380 126),Z7631,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3732⟩,⟨⟨(R u1 Z405 1),(R Z5668 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1378,Z6760,Z1378,Z1378⟩,(R u52 (R u20 Z2682 20) 52),(R Z4294 u90 90)⟩,⟨⟨(R Z649 u93 93),Z6048,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1726,Z6857,Z1726,Z1726⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4923 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),Z6304,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2095 57),Z7181,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3425,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u7 Z1143 7),Z6614,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2455 48),(R Z7763 u28 28),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3825⟩,⟨⟨(R u76 Z479 76),(R Z5790 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1542 126),Z6785,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u62 Z2777 62),(R (R Z4383 u29 29) u93 93)⟩,⟨⟨Z687,Z6098,Z687,Z687⟩,⟨Z1773,Z6920,Z1773,Z1773⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4969 u29 29) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6362 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2185,Z7320,Z2185,Z2185⟩,Z3503,(R Z5319 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5373 u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z6420,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u48 Z2254 48),(R Z7512 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3615⟩,⟨⟨(R Z294 u72 72),(R (R (R Z5554 u29 29) u93 93) u107 107),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 Z1212 120),Z6719,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2596,Z3880⟩,⟨⟨(R u76 Z581 76),Z5972,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1633,Z6815,Z1633,Z1633⟩,(R u121 Z2949 121),Z4464⟩,⟨⟨(R u7 Z723 7),Z6192,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1838 52),Z6979,(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z3323,Z5042⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5423 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u93 93),Z6492,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2339,(R Z7594 u28 28),Z2339,Z2339⟩,Z3665⟩,⟨⟨(R u7 Z335 7),Z5611,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z6741,Z1358,Z1358⟩,(R Z2662 u116 116),Z4104⟩,⟨⟨(R u76 Z597 76),Z6014,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1663 1),(R Z6840 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4603 u107 107)⟩,⟨⟨(R u76 Z785 76),(R Z6256 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7096,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3376,(R (R Z5229 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5468,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R Z6560 u28 28),Z1119,Z1119⟩,⟨(R u126 Z2393 126),(R Z7733 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3756⟩,⟨⟨(R u65 Z424 65),(R Z5681 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z6767,Z1388,Z1388⟩,Z2722,(R Z4322 u100 100)⟩,⟨⟨Z653,(R Z6062 u28 28),Z653,Z653⟩,⟨(R Z1737 u38 38),Z6863,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z3034 57),Z4933⟩,⟨⟨(R u65 Z854 65),Z6316,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2126 121),Z7220,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3441,(R Z5277 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z5517 u29 29) u93 93),Z194,Z194⟩,⟨(R u7 Z1149 7),Z6632,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z7772,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,Z3854⟩,⟨⟨(R Z514 u12 12),Z5823,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1558,Z6792,Z1558,Z1558⟩,(R u63 Z2836 63),(R (R (R Z4388 u29 29) u93 93) u107 107)⟩,⟨⟨Z696,Z6116,Z696,Z696⟩,⟨Z1789,Z6926,Z1789,Z1789⟩,(R u126 Z3199 126),(R (R Z4977 u29 29) u93 93)⟩,⟨⟨Z917,Z6370,Z917,Z917⟩,⟨Z2194,Z7326,Z2194,Z2194⟩,Z3524,(R (R (R Z5330 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5380 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z989 20) 52),Z6434,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u76 Z2284 76),(R Z7528 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3620⟩,⟨⟨(R u7 Z308 7),(R (R Z5561 u29 29) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,Z6723,Z1235,Z1235⟩,(R (R Z2612 u116 116) u118 118),Z3885⟩,⟨⟨(R u76 Z585 76),Z5980,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1638,Z6820,Z1638,Z1638⟩,(R u121 Z2953 121),(R Z4494 u100 100)⟩,⟨⟨(R u71 Z739 71),Z6204,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1893 u38 38),Z7006,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3328,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5429 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z6508,Z1082,Z1082⟩,⟨Z2346,Z7601,Z2346,Z2346⟩,Z3707⟩,⟨⟨(R u7 Z340 7),(R Z5620 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),Z6748,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u52 Z2668 52),(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R Z620 u29 29),Z6026,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1692 65),(R Z6845 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u121 Z2992 121) 126),Z4636⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z6268,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u7 Z1992 7),(R Z7130 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3386,(R Z5238 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5479 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u118 118),Z6576,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7742 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3762⟩,⟨⟨Z440,(R Z5753 u107 107),Z440,Z440⟩,⟨Z1392,Z6771,Z1392,Z1392⟩,(R Z2740 u61 61),Z4350⟩,⟨⟨Z663,Z6070,Z663,Z663⟩,⟨(R u102 Z1755 102),Z6871,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z3071,(R Z4946 u90 90)⟩,⟨⟨(R u20 Z868 20),Z6334,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z2151,(R Z7254 u28 28),Z2151,Z2151⟩,Z3449,Z5288⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5524 u29 29) u93 93) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z6652,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2512 57),Z7791,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3861⟩,⟨⟨Z519,Z5855,Z519,Z519⟩,⟨Z1585,(R Z6796 u28 28),Z1585,Z1585⟩,(R u63 Z2843 63),(R (R Z4400 u29 29) u93 93)⟩,⟨⟨Z702,(R Z6132 u28 28),Z702,Z702⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6936 u28 28),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z4997 u100 100)⟩,⟨⟨Z958,Z6378,Z958,Z958⟩,⟨Z2204,(R Z7355 u28 28),Z2204,Z2204⟩,Z3563,(R (R (R Z5336 u29 29) u90 90) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24412 ok24412)
