import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s41469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 954846689523728408) (lf 15235063971) (lf 15235063971)) (node (lf 13490512067) (lf 9372062987713613070400) (lf 13490512067) (lf 13490512067)) (node (lf 13134568224772871192612) (lf 6272631650169745866760) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 918828887084204072) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 9372062998708729348180) (lf 121510062301325) (lf 121510062301325)) (node (lf 140753461969072) (lf 765688905285763084) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 2214731789) (lf 900814492802809900) (lf 2214731789) (lf 2214731789)) (node (lf 100067571941522) (lf 7527091331768779194412) (lf 100067571941522) (lf 100067571941522)) (node (lf 14698569875) (lf 1103512760522489876) (lf 14698569875) (lf 14698569875)) (node (lf 1148553160883421374) (lf 999881586956828694) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214797333) (lf 981896874993221643) (lf 2214797333) (lf 2214797333)) (node (lf 1144019871287656606) (lf 900819987743703094) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305051) (lf 1103490772168654896) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 1071957877390688292) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 6778298373) (lf 9371720692151699734552) (lf 6778298373) (lf 6778298373)) (node (lf 5436416009) (lf 8486484168583169130568) (lf 5436416009) (lf 5436416009)) (node (lf 131407143297191) (lf 7305703361494888349704) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 614411) (lf 819738704125280280) (lf 614411) (lf 614411)) (node (lf 846773498580123812) (lf 1116992771199516712) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449862223) (lf 9372063005305799114848) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 8781415867995595816972) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1144008872681259052) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 9371810775139363586092) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716423) (lf 1103473178505953306) (lf 16577716423) (lf 16577716423)) (node (lf 3260675) (lf 7674737329858134196246) (lf 3260675) (lf 3260675))) (node (node (lf 10404368998033136959498) (lf 1035944471588290644) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027620231151792) (lf 8265123229802647207990) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321435) (lf 1103496271069052996) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 1071957877524906022) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 900803495069286424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175202411205714526218) (lf 8486457149184428113996) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857051963562) (lf 666609712812425228) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 13758472325) (lf 1116976279532273688) (lf 13758472325) (lf 13758472325)) (node (lf 11879702699) (lf 1035937872303685672) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 1103489669972656136) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023655) (lf 6124994653782087483412) (lf 2023655) (lf 2023655))) (node (node (lf 5704425477) (lf 954868683447631936) (lf 5704425477) (lf 5704425477)) (node (lf 136901614297241) (lf 8265096202707324796972) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120967241) (lf 134705073340448) (lf 8120967241) (lf 8120967241)) (node (lf 3260685) (lf 792723697592205344) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 1117012563415990362) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 7822320312737077985344) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 7305541231908302716936) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 936857586492899398) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3539315) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732491784) (lf 8265123213309972791320) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 59928551710789) (lf 9371981929517390020684) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718439) (lf 7231799293808627335180) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187975) (lf 9060515880) (lf 1187975) (lf 1187975)) (node (lf 35737416605713) (lf 1008926169741606952) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027399313) (lf 1103492968776024076) (lf 14027399313) (lf 14027399313)) (node (lf 140753864720572) (lf 891813891221798932) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 100615582834835) (lf 918844284475113544) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592311) (lf 1144008871808630828) (lf 4362592311) (lf 4362592311)) (node (lf 122610245066955) (lf 1103486373450989606) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 936857579513495584) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 126450683117579) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 9150539929242110165056) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589652176) (lf 7010438362724686807048) (lf 140752589652176) (lf 140752589652176)) (lf 3227973)))) (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 1035911484024356888) (lf 12013887651) (lf 12013887651)) (node (lf 15503843527) (lf 918844281857867848) (lf 15503843527) (lf 15503843527)) (node (lf 61029808136231) (lf 7305649318299359805448) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532859376786292772) (lf 94564711235624) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 990904631520952460) (lf 9371954915616207143002) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 203417570787410) (lf 828752500785184780) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 3288473609) (lf 981879282806915079) (lf 3288473609) (lf 3288473609)) (node (lf 20669825044) (lf 819749696892747820) (lf 20669825044) (lf 20669825044)) (node (lf 5704818709) (lf 1103473178237517846) (lf 5704818709) (lf 5704818709)) (node (lf 17249067201) (lf 7674584207470803320854) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715094462613) (lf 112159514984524) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 7822338321638029361206) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 134702926594110) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 7674737337554715590692) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204359) (lf 3244383) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 9150404799263056248856) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399367) (lf 8486511190180933402696) (lf 14027399367) (lf 14027399367)) (node (lf 1892553) (lf 7231979435594699227144) (lf 1892553) (lf 1892553))) (node (node (lf 1663115) (lf 900803497418096664) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 954868679756480552) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040730831) (lf 9372063008604333998182) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 909828289194442764) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 954863185621057590) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 8265042159511796252716) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254830104774) (lf 1103486372645683226) (lf 135254830104774) (lf 135254830104774)) (node (lf 3449251) (lf 765696601867157530) (lf 3449251) (lf 3449251))) (node (node (lf 10403094669) (lf 1117009263874179083) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 9371927874227233570870) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 1103496271203270726) (lf 15101321423) (lf 15101321423)) (node (lf 3375413) (lf 7674737338654227218470) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3539303) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 7822338305145354944536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893214411) (lf 981896875664425036) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 6493920523659648335884) (lf 1957999) (lf 1957999))) (node (node (lf 139271) (lf 100059182333963) (lf 139271) (lf 139271)) (node (lf 11745452199) (lf 981896874993221672) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 1103503963624030216) (lf 14027448525) (lf 14027448525)) (node (lf 25233924214) (lf 6272586620770541846548) (lf 25233924214) (lf 25233924214))) (node (node (lf 14295408787) (lf 1008911878976176192) (lf 14295408787) (lf 14295408787)) (node (lf 136351858475160) (lf 9371900847131911159852) (lf 136351858475160) (lf 136351858475160)) (node (lf 1549291054011318296) (lf 1103478676735262756) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3211535) (lf 999889283538255904) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 123152013983751) (lf 6375612447) (lf 6375612447)) (node (lf 42336097181763) (lf 9150485886046581620800) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510338081) (lf 6124985639985762959368) (lf 6510338081) (lf 6510338081)) (node (lf 3522875) (lf 7674737355146901635140) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 3020251171) (lf 1008889886126374936) (lf 3020251171) (lf 3020251171)) (node (lf 44535388872717) (lf 8486484175180238897236) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 693631310576697356) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302667) (lf 126452897726504) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 1144034160575987752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 1103464382010146836) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 7674728321559367811092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 100615985488019) (lf 1008916276754251848) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956063) (lf 7379562420672666271798) (lf 69823350956063) (lf 69823350956063)) (node (lf 999920078253867210) (lf 1103496269055787046) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195163) (lf 7674593222366639472676) (lf 3195163) (lf 3195163))) (node (node (lf 10625612834976808763408) (lf 139647305891940) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 7822338331541218279556) (lf 8486484164185122619456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778806307) (lf 8191029983444245594120) (lf 6778806307) (lf 6778806307)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 2751766563) (lf 7379472332187444281368) (lf 2751766563) (lf 2751766563)) (node (lf 4899528773) (lf 8043735289215570313288) (lf 4899528773) (lf 4899528773)) (node (lf 15504007367) (lf 7231871349203642138632) (lf 15504007367) (lf 15504007367))) (node (node (lf 7379382255801213173892) (lf 136348770959367) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 864791188308672552) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 9150621008329054142554) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 828753600296828940) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 1008900883859898412) (lf 5436219409) (lf 5436219409)) (node (lf 1396180759832092710) (lf 7379562415175108132908) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1098999269653364932) (lf 1103486372377247766) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105569) (lf 6494019608349008805910) (lf 2105569) (lf 2105569))) (node (node (lf 84122707067016) (lf 1117004867103031372) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926222913568) (lf 9150503894947532996662) (lf 175926222913568) (lf 175926222913568)) (node (lf 1810645) (lf 134704134553680) (lf 1810645) (lf 1810645)) (node (lf 3195179) (lf 828759099599880230) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 8043645190834743672856) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 1117002666804543560) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040878283) (lf 7674728314962298044424) (lf 16040878283) (lf 16040878283))) (node (node (lf 9887652990688889487364) (lf 981868287690473479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 1035933474257109032) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1103466580228128776) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 7453376395475658784780) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 100062269456395) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9371846803936382615596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830006422) (lf 134701314785312) (lf 135254830006422) (lf 135254830006422)) (node (lf 3211529) (lf 7231889373497756303386) (lf 3211529) (lf 3211529))) (node (node (lf 12684796045) (lf 1008926169741606919) (lf 12684796045) (lf 12684796045)) (node (lf 97322144410151951708749891) (lf 9371954895824997842998) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202833862815) (lf 1103512764549021776) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506485) (lf 7674737340853250474026) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 9150503878454858579992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198019) (lf 1008918473428697164) (lf 13893198019) (lf 13893198019)) (node (lf 1648378493358686254) (lf 7305577262904345001996) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 253963) (lf 109960223064104) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 1117004865827602472) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 134699569905676) (lf 123709085556937) (lf 123709085556937)) (node (lf 893021) (lf 999880487445200916) (lf 893021) (lf 893021))) (node (node (lf 14295408773) (lf 1035933476472012864) (lf 14295408773) (lf 14295408773)) (node (lf 21072691242) (lf 9150566939844758159404) (lf 21072691242) (lf 21072691242)) (node (lf 52232909840411) (lf 1103490771363348516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 891803990382395424) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 1035951068658057312) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 8265060184905422045248) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600452128) (lf 7305577260705321746440) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408193) (lf 8191291228506517274698) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 1035911484024848408) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 8486511196778003169364) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958065) (lf 7010456379322219577356) (lf 1958065) (lf 1958065))) (node (node (lf 1433735) (lf 136347495235595) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 1144037459110920232) (lf 12953460911) (lf 12953460911)) (node (lf 1745107) (lf 1103475377126588436) (lf 1745107) (lf 1745107)) (node (lf 140204310388959) (lf 8191291198819703324692) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1253401) (lf 1035937872303685643) (lf 1253401) (lf 1253401)) (node (lf 106115691372703) (lf 8265006136212335362102) (lf 106115691372703) (lf 106115691372703)) (node (lf 999919527894007962) (lf 134702523826218) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178785) (lf 7010555471708161441828) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516176400) (lf 1144040758250029158) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 954875284611965060) (lf 8486511185782886891584) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15504007363) (lf 101164196823048) (lf 15504007363) (lf 15504007363)) (lf 3342663)))) (node (node (node (node (lf 548899) (lf 3359067) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 8264916047727113371672) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528713) (lf 9150539933640156676168) (lf 4899528713) (lf 4899528713)) (node (lf 16577781959) (lf 7231889363602151653384) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 83572212170776) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 981884780365135912) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 1117015860944076896) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 8191102043237306908684) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 1116987274648551468) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 1103496267982045206) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3187075) (lf 7305766419586253045782) (lf 3187075) (lf 3187075))) (node (node (lf 101165338624136) (lf 1008922871206674443) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115557171377) (lf 954863183272247350) (lf 106115557171377) (lf 106115557171377)) (node (lf 69825498701855) (lf 1103496270666399806) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375405) (lf 891813892429758502) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 9150449835259330035736) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 9372062992111659581512) (lf 1663051) (lf 1663051)) (node (lf 15973761226) (lf 8191246156226359771144) (lf 15973761226) (lf 15973761226))) (node (node (lf 11611021453) (lf 83569594793995) (lf 11611021453) (lf 11611021453)) (node (lf 7449468971) (lf 954873077803057192) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1103475376321282056) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 8781559983183671934988) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 900825483422728199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 918828888695078956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 134702925594656) (lf 6510256153) (lf 6510256153)) (node (lf 3326217) (lf 909828290133966874) (lf 3326217) (lf 3326217))) (node (node (lf 120958896783508) (lf 119856096378970) (lf 120958896783508) (lf 120958896783508)) (node (lf 15235326147) (lf 9150620988537844842550) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612367) (lf 6051162634893771505672) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424567) (lf 7674737344151785357360) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 954846690597830680) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 1035940071327170636) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 8781316788803793485836) (lf 1958119) (lf 1958119))) (node (node (lf 647199) (lf 116553870016523) (lf 647199) (lf 647199)) (node (lf 35737416622125) (lf 116554944118824) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556881) (lf 1103478675124649996) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105533) (lf 7305658332095684329492) (lf 2105533) (lf 2105533))) (node (node (lf 10256524826167014998022) (lf 1116998268757737483) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559213) (lf 9150593961442522431532) (lf 12953559213) (lf 12953559213)) (node (lf 12765561280206010400794) (lf 1103512761596231716) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3277077) (lf 108863999754272) (lf 3277077) (lf 3277077))) (node (node (lf 12819095707) (lf 1117015860944044043) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 8043735284817523802176) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709958095056) (lf 6051207670890045292552) (lf 123709958095056) (lf 123709958095056)) (lf 3547567))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 9372062965723380514840) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1117009263874310228) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105553) (lf 8191048000041778364428) (lf 2105553) (lf 2105553))) (node (node (lf 1695919) (lf 864785690750451723) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 1117019159478976552) (lf 12953460881) (lf 12953460881)) (node (lf 1794259) (lf 1103489670777962516) (lf 1794259) (lf 1794259)) (node (lf 1153061708850118878) (lf 792716001010778134) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 18143619768329) (lf 1144024264971190283) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551833775) (lf 7527172402059630149686) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241869901) (lf 1103512761998884906) (lf 6241869901) (lf 6241869901)) (node (lf 3326241) (lf 855785095276511268) (lf 3326241) (lf 3326241))) (node (node (lf 2886000675) (lf 774702701744554008) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1116998268758032448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162520101) (lf 909801896485847048) (lf 59930162520101) (lf 59930162520101)) (lf 3342667))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 981868287690604568) (lf 11476983971) (lf 11476983971)) (node (lf 13893181639) (lf 7822338331533634011208) (lf 13893181639) (lf 13893181639)) (node (lf 1603340847750348836) (lf 6493992579054663139336) (lf 1603340847750348836) (lf 1603340847750348836))) (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926672416805) (lf 954857684640038952) (lf 59926672416805) (lf 59926672416805)) (node (lf 990906280989769924) (lf 1008926170010091610) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974947) (lf 891789696731185164) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 918828891312324652) (lf 3288473613) (lf 3288473613)) (node (lf 2523172) (lf 7822239236948668891180) (lf 2523172) (lf 2523172)) (node (lf 1744981) (lf 1103466581167652886) (lf 1744981) (lf 1744981)) (node (lf 17249067257) (lf 6272631657866327261206) (lf 17249067257) (lf 17249067257))) (node (node (lf 1677893641) (lf 1008918473160097799) (lf 1677893641) (lf 1677893641)) (node (lf 1144019871287591070) (lf 8486403093894271664182) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832853205) (lf 1103492971191943216) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 7305766427282834440228) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 7379517368183718068248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 9150566955237920948296) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805189808295) (lf 882806691161735176) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155211) (lf 864774695634010119) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1144014369366392872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 1117019159478976612) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 7010555458514021908492) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 864791188308672523) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 7527172396562072010796) (lf 135802102669479) (lf 135802102669479)) (node (lf 14966907031) (lf 1103475377529241626) (lf 14966907031) (lf 14966907031)) (node (lf 3293443) (lf 8191246163922941165590) (lf 3293443) (lf 3293443))) (node (node (lf 14698143899) (lf 1035944469373550603) (lf 14698143899) (lf 14698143899)) (node (lf 1153027620231119024) (lf 981884781036519478) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025195727) (lf 1103503967650562116) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 7305766428382346068006) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 8486403077401597247512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175256455500821782538) (lf 9150539935839179931724) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7315693645) (lf 6051198665889813790732) (lf 7315693645) (lf 7315693645))) (node (node (lf 13758734477) (lf 1116976279800709144) (lf 13758734477) (lf 13758734477)) (node (lf 11879702695) (lf 1117002666804314152) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632368042000) (lf 1103490769484300296) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781943) (lf 828744804740546580) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981044251920580612) (lf 981890277923356683) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136902151184537) (lf 954857685714108460) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510157849) (lf 134706147213344) (lf 6510157849) (lf 6510157849)) (node (lf 3293453) (lf 891802890870751264) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 1117012562409111563) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 8265042170506912530496) (lf 15235375299) (lf 15235375299)) (node (lf 6510338141) (lf 5534689829625983565832) (lf 6510338141) (lf 6510338141)) (node (lf 3440955) (lf 7305793463174249873470) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 981868288362102808) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9372062994310682837068) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 7305586270103599759372) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302673) (lf 6711214091) (lf 1302673) (lf 1302673)) (node (lf 35737416572945) (lf 119853479051304) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101206673) (lf 1103496267310956556) (lf 15101206673) (lf 15101206673)) (node (lf 2089087) (lf 7674701299961603538964) (lf 2089087) (lf 2089087))) (node (node (lf 10268893331) (lf 954873077803057159) (lf 10268893331) (lf 10268893331)) (node (lf 8523358271) (lf 9150620983040286703660) (lf 8523358271) (lf 8523358271)) (node (lf 122610245066907) (lf 1103489671985922086) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 828753601907441700) (lf 3293463) (lf 3293463))) (node (node (lf 35736342749209) (lf 136348502524004) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111478853765) (lf 9371900858127027437632) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 7231799291609604079624) (lf 1859683) (lf 1859683)) (lf 3260741)))) (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 1116976278524985368) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 8486421118188385828936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400242012121219142) (lf 7674584199774221926408) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532859376786292748) (lf 1035922479140667432) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990906280989720716) (lf 1035947767908565082) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023669) (lf 7010501415318493364236) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 981879286095626284) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 8486322023603420708908) (lf 1499191) (lf 1499191)) (node (lf 12544200348022960848916) (lf 1103475377260806166) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2105593) (lf 828753600967917590) (lf 2105593) (lf 2105593))) (node (node (lf 101715094462601) (lf 1035940071326973963) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356162593) (lf 8043699250522946633782) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305037) (lf 134703329247300) (lf 15101305037) (lf 15101305037)) (node (lf 3408169) (lf 8191291207615796346916) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 11074289796) (lf 7379562404179991855128) (lf 11074289796) (lf 11074289796)) (node (lf 114912455614601) (lf 9150593976835685220424) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711999689) (lf 7305766411889671651336) (lf 16711999689) (lf 16711999689))) (node (node (lf 1155085) (lf 900803493189845003) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 981890277923356712) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1103458883646619656) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7305766414088694906892) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 954863185889493046) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 900814490185564204) (lf 105015642742935) (lf 105015642742935)) (node (lf 122059885166742) (lf 1103492969715548186) (lf 122059885166742) (lf 122059885166742)) (node (lf 3547567) (lf 828752501724708890) (lf 3547567) (lf 3547567))) (node (node (lf 12684845205) (lf 1117009265149542484) (lf 12684845205) (lf 12684845205)) (node (lf 5033730115) (lf 1008906378800791606) (lf 5033730115) (lf 5033730115)) (node (lf 17114603743) (lf 1103512763877933126) (lf 17114603743) (lf 17114603743)) (node (lf 3391797) (lf 828759099868315690) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 8043699234030272217112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 8486484170782192386124) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291535) (lf 828743704692031500) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253969) (lf 100064886702120) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1008918473160097832) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 1103512759717183496) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130745) (lf 101165002129428) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268876933) (lf 105559827677191) (lf 10268876933) (lf 10268876933)) (node (lf 1116998273120780440) (lf 8265123224305089069100) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1794139) (lf 134702523777060) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 792724797103849504) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 123154362826848) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692867) (lf 9371846814931498893376) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332689952801) (lf 828743704423596040) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 8191246189211708604484) (lf 3244351) (lf 3244351)))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 8486511163792654336024) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114947084) (lf 9150566961834990714964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718415) (lf 6125012663782550487052) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433739) (lf 126450682626059) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681310224) (lf 123152013983784) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5704933443) (lf 134700106776596) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563509310) (lf 7674737328758622568468) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12282159251) (lf 1008916274136809483) (lf 12282159251) (lf 12282159251)) (node (lf 8523341879) (lf 7527136373262611120182) (lf 8523341879) (lf 8523341879)) (node (lf 999920078253867162) (lf 1103503965637296166) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 828755800930730020) (lf 3244315) (lf 3244315))) (node (node (lf 10625756950164884619280) (lf 1117019160485757030) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 918844288368394372) (lf 9150566950839874437184) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6913024067) (lf 738665108095631368) (lf 6913024067) (lf 6913024067)) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3227993) (lf 548875) (lf 548875)) (node (lf 3020202019) (lf 7527046284777389129752) (lf 3020202019) (lf 3020202019)) (node (lf 40136939708425) (lf 8265096218100487585864) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007335) (lf 7305658325498614562824) (lf 15504007335) (lf 15504007335))) (node (node (lf 900799099506311300) (lf 83565568262151) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511147) (lf 900819985864507432) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 9371981937213971415130) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7010510422517748121612) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 94564711235591) (lf 9731940489) (lf 9731940489)) (node (lf 1396180759832092694) (lf 7527136367765052981292) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1098999269653364884) (lf 1103489670912180246) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105537) (lf 7305676347593705472022) (lf 2105537) (lf 2105537))) (node (node (lf 101165338640532) (lf 981901276059746388) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115691421881) (lf 9371864823832450269238) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810637) (lf 134705074077790) (lf 1810637) (lf 1810637)) (node (lf 3244331) (lf 7305703377987562766374) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 30239321546787) (lf 8265006119719660945432) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490495625) (lf 1144024264971419720) (lf 13490495625) (lf 13490495625)) (node (lf 16040878251) (lf 8781532959386884407304) (lf 16040878251) (lf 16040878251))) (node (node (lf 9887797105876965343236) (lf 1008889888475185176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449485359) (lf 1116998268757737512) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 134699301470216) (lf 16040714439) (lf 16040714439)) (node (lf 17114800375) (lf 7674737324360576057356) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 1116992772206690358) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 7822338316140471222316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568218308758) (lf 134701583253536) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227913) (lf 7453250302382673575962) (lf 3227913) (lf 3227913))) (node (node (lf 14832279693) (lf 1008926169741606923) (lf 14832279693) (lf 14832279693)) (node (lf 13356277955) (lf 1035927976699265078) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 5460866824533992112136) (lf 14967070927) (lf 14967070927)) (node (lf 3522869) (lf 891813893100847152) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 9371864807339775852568) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698537163) (lf 8486511192379956658252) (lf 14698537163) (lf 14698537163)) (node (lf 1648386740299874350) (lf 7453151215494289850380) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 385035) (lf 109960491499560) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 1144026463994478632) (lf 16040583343) (lf 16040583343)) (node (lf 14027432137) (lf 1103472078054785036) (lf 14027432137) (lf 14027432137)) (node (lf 25502253148) (lf 7305649324896429572116) (lf 25502253148) (lf 25502253148))) (node (node (lf 954846693886673028) (lf 1035933474257109003) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 21072691226) (lf 9371927868729675431980) (lf 21072691226) (lf 21072691226)) (node (lf 12765570287955625001034) (lf 1103492970386636836) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178773) (lf 936839987327189024) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 1035951066443415563) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 918839883811356736) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 7674512142180183867400) (lf 123710025212113) (lf 123710025212113)) (lf 3440961))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 1116976278525476888) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301387) (lf 9150593983432754987092) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248936145) (lf 7305604284502109274124) (lf 17248936145) (lf 17248936145))) (node (node (lf 1695879) (lf 136348770959400) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 126450683117608) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 1103478675661520916) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388927) (lf 8781587009179482718228) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143619768341) (lf 1117002667811340360) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200686117047) (lf 864791190724673590) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 1103489672254357546) (lf 1810525) (lf 1810525)) (node (lf 3211553) (lf 7231916400593078714404) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 1144040757645852683) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 855758700152094728) (lf 15504007331) (lf 15504007331)) (lf 3162443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778331173) (lf 774702705502683160) (lf 6778331173) (lf 6778331173)) (node (lf 5436416069) (lf 9371900862525073948744) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 7305676339897124077576) (lf 16577781927) (lf 16577781927))) (node (node (lf 106507) (lf 774702707851493400) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 1008906378532012072) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 1144037459110953056) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 828755799320117260) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 1116987273641295883) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957911) (lf 864785693166534700) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005383) (lf 1103503964563554326) (lf 14967005383) (lf 14967005383)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1008922874092453972) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 8486457137089800208438) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393756454942) (lf 1103503967247908926) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440941) (lf 909828290939273254) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 7527172385566955733016) (lf 56628540137507) (lf 56628540137507)) (node (lf 50033081294923) (lf 8043735291414593568844) (lf 50033081294923) (lf 50033081294923)) (node (lf 15973761194) (lf 8781541966586139164680) (lf 15973761194) (lf 15973761194))) (node (node (lf 13758505101) (lf 83572212662296) (lf 13758505101) (lf 13758505101)) (node (lf 4228243495) (lf 981894675969933352) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 1103478674856214536) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 8781650055176219508748) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 900825487650652224) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9150503889449974857772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120868937) (lf 134703328296992) (lf 8120868937) (lf 8120868937)) (node (lf 3178765) (lf 7453340374375221149722) (lf 3178765) (lf 3178765))) (node (node (lf 120958896783500) (lf 1035947770123173978) (lf 120958896783500) (lf 120958896783500)) (node (lf 13624729795) (lf 9371981917422762115126) (lf 13624729795) (lf 13624729795)) (node (lf 17114587343) (lf 6272523563778688778248) (lf 17114587343) (lf 17114587343)) (node (lf 3473719) (lf 936853188446388286) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732508196) (lf 8486457120597125791768) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388921925) (lf 1117004865827799116) (lf 44535388921925) (lf 44535388921925)) (node (lf 2089199) (lf 6051207673089068548108) (lf 2089199) (lf 2089199))) (node (node (lf 647215) (lf 123154362794024) (lf 647215) (lf 647215)) (node (lf 35737416622121) (lf 1035944469373550632) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432081) (lf 134702523580428) (lf 14027432081) (lf 14027432081)) (node (lf 2007261) (lf 7674593213570546450452) (lf 2007261) (lf 2007261))) (node (node (lf 10256632912558071889926) (lf 1116998270033264704) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1581245) (lf 9371954890327439704108) (lf 1581245) (lf 1581245)) (node (lf 122610379350219) (lf 1103475378334548006) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 891820483057057824) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 1144037459715145824) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 8265096213702441074752) (lf 117111478853827) (lf 117111478853827)) (node (lf 140752589668572) (lf 6124994647185017716744) (lf 140752589668572) (lf 140752589668572)) (lf 3457347))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 819749693805658152) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793849485) (lf 1144030862041186388) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105521) (lf 8781343810401557757964) (lf 2105521) (lf 2105521))) (node (node (lf 7600842271574581133446) (lf 900814488306286599) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 1144050653250650152) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728707) (lf 1103490770289606676) (lf 1728707) (lf 1728707)) (node (lf 1153061708850118846) (lf 101165136347158) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2214797335) (lf 954875276826345483) (lf 2214797335) (lf 2214797335)) (node (lf 140200551833759) (lf 7822320307239519846454) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321749) (lf 134702523875376) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 882806693040783396) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 864774695634141208) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 1144019866924908608) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1603340847750594628) (lf 936823494652723208) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1008889885857480728) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 8043699260418551283784) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 828752500516749320) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416781) (lf 981879282806915112) (lf 59926672416781) (lf 59926672416781)) (node (lf 936861435992506508) (lf 8486511200076538052698) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974931) (lf 1071933684510359564) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 954857684640038923) (lf 5435957261) (lf 5435957261)) (node (lf 2523156) (lf 8043600165833586163756) (lf 2523156) (lf 2523156)) (node (lf 5704933397) (lf 134700240994326) (lf 5704933397) (lf 5704933397)) (node (lf 2105599) (lf 6493992586751244533782) (lf 2105599) (lf 2105599))) (node (node (lf 2214797321) (lf 1008918473160097803) (lf 2214797321) (lf 2214797321)) (node (lf 9371810785588483047582) (lf 9150485880549023481910) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832853197) (lf 1103496269726875696) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 7305793448880598712356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 8043600154838469885976) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 9371927884122838220872) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 891813890416492552) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 864774700399067160) (lf 1269899) (lf 1269899)) (node (lf 846773498580123788) (lf 900825483422728232) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448519) (lf 1144040757645852772) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 7305703363693911605260) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 900819990092513334) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 7822320301741961707564) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716375) (lf 1103478676064174106) (lf 16577716375) (lf 16577716375)) (node (lf 3318163) (lf 7674755344256643710998) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 1035944471856726100) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620096901296) (lf 8486484158687564480566) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140202833862875) (lf 1103512763743715396) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260721) (lf 7305793449980110340134) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 9150485864056349065240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 9371900864724097204300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315693613) (lf 6124985642184786214924) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 1143997877296545816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1144024264971190312) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 1103492968507588616) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023607) (lf 7674521155976508391444) (lf 2023607) (lf 2023607))) (node (node (lf 10268876947) (lf 1008911876090232839) (lf 10268876947) (lf 10268876947)) (node (lf 105565532897432) (lf 8486457131592242069548) (lf 105565532897432) (lf 105565532897432)) (node (lf 8120967193) (lf 1103473179177041956) (lf 8120967193) (lf 8120967193)) (node (lf 3326221) (lf 909817289648668704) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 1117012563684425818) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 900825485301841984) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051105) (lf 666607513789169672) (lf 53332690051105) (lf 53332690051105)) (node (lf 3473723) (lf 7674728344649111994430) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 25841543503907) (lf 9150566928849641881624) (lf 25841543503907) (lf 25841543503907)) (node (lf 51132458688525) (lf 8265123246295321624660) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718383) (lf 7453160222693544607756) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433745) (lf 9328951336) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 1035947767908483112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8265082710607389065360) (lf 1103503963892465676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826438225983) (lf 7305793440084505690132) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671562903) (lf 954873081225707592) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956087) (lf 9371981911925203976236) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 1103490771497566246) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 7231871364596804927524) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293657) (lf 136347495727115) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289221) (lf 8265123235300205346880) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 7305586267904576503816) (lf 6913040483) (lf 6913040483)) (lf 3342661)))) (node (node (node (node (lf 286727) (lf 3490133) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 1143997876691861528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 828753600028393480) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 110511187435657) (lf 9060024331) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532857727317475340) (lf 1116987273641295912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 1117012562409193562) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 7305649320498383061004) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 1008900883591462956) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 9150404810258172526636) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 1103478675795738646) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018081) (lf 7010510428015306260502) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094446217) (lf 1117004866834595916) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028272) (lf 8265060179407863906358) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843421) (lf 134703463465030) (lf 1843421) (lf 1843421)) (node (lf 3457321) (lf 828755801064947750) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 7527136356769936703512) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512009) (lf 9371954905720602493000) (lf 13490512009) (lf 13490512009)) (node (lf 2040009) (lf 7674701293364533772296) (lf 2040009) (lf 2040009))) (node (node (lf 42334217707533) (lf 918817895927611416) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719403) (lf 1008911876090232872) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1103463281693196296) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 7453340366678639755276) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 8486403088396713525292) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830104726) (lf 1103496268250480666) (lf 135254830104726) (lf 135254830104726)) (node (lf 3383707) (lf 7305649328194964455450) (lf 3383707) (lf 3383707))) (node (node (lf 12684845197) (lf 1144030862645379156) (lf 12684845197) (lf 12684845197)) (node (lf 5033746499) (lf 8486511180285328752694) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 1103496271471706186) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 855785095679164458) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 8265060162915189489688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980291) (lf 9150566957436944203852) (lf 13758980291) (lf 13758980291)) (node (lf 69826438291503) (lf 7010429357724455305228) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 385041) (lf 105562176487464) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 112156897542184) (lf 16040452267) (lf 16040452267)) (node (lf 14027448521) (lf 1103463281961631756) (lf 14027448521) (lf 14027448521)) (node (lf 17249018041) (lf 891794094777696276) (lf 17249018041) (lf 17249018041))) (node (node (lf 14295441557) (lf 105562176782400) (lf 14295441557) (lf 14295441557)) (node (lf 136352328261784) (lf 981879283478380588) (lf 136352328261784) (lf 136352328261784)) (node (lf 52233044189211) (lf 1103486373316771876) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 101166210138144) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 123152013983755) (lf 4228112411) (lf 4228112411)) (node (lf 55530236715075) (lf 7822338327135587500096) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510321697) (lf 7010429355525432049672) (lf 6510321697) (lf 6510321697)) (node (lf 3350935) (lf 8781541999571487998020) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 9150593950447406153752) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 9371927890719907987540) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105583) (lf 6272586616372495335436) (lf 2105583) (lf 2105583))) (node (node (lf 1695883) (lf 126453166161960) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 1035951066443415592) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 1103472078591655956) (lf 5704933395) (lf 5704933395)) (node (lf 1720444884026638398) (lf 8191246162823429537812) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12282224791) (lf 109960223293512) (lf 12282224791) (lf 12282224791)) (node (lf 96114251527134608588390430) (lf 7822284278442500816950) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999920078253801626) (lf 1103512761730449446) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277083) (lf 7305676355290286866468) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516225552) (lf 1117019159478976523) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 954873085387358340) (lf 9371927879724791709760) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6913024035) (lf 747672307484590088) (lf 6913024035) (lf 6913024035)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3277145) (lf 286739) (lf 286739)) (node (lf 6778298403) (lf 7822194189957278826520) (lf 6778298403) (lf 6778298403)) (node (lf 5436416071) (lf 954873078876897352) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 7674593206973476683784) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803497552822404) (lf 83571943735320) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292621) (lf 918834384642424872) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 9372063002007264231514) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7305658327697637818380) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 94567328940076) (lf 11879456909) (lf 11879456909)) (node (lf 1396180759362191382) (lf 7822284272944942678060) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1098995421161226388) (lf 1103490770423824406) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248821441) (lf 7305703369191469744150) (lf 17248821441) (lf 17248821441))) (node (node (lf 828746454143238280) (lf 1008922871206674439) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691389105) (lf 8043735279319965663286) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 134706147819630) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 855785095410728998) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 864774698050256920) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399305) (lf 9150620998433449492552) (lf 14027399305) (lf 14027399305)) (node (lf 16040681643) (lf 7453376393276635529224) (lf 16040681643) (lf 16040681643))) (node (node (lf 81000834017446539126980612) (lf 1008889888743620632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1144019866924613672) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 8191246158425383026700) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1116992772475125814) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 8043699245025388494892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256201) (lf 134701985955872) (lf 6510256201) (lf 6510256201)) (node (lf 3260681) (lf 7674611231267590848538) (lf 3260681) (lf 3260681))) (node (node (lf 103364428988556) (lf 119855827943514) (lf 103364428988556) (lf 103364428988556)) (node (lf 13624713411) (lf 1116992771199893558) (lf 13624713411) (lf 13624713411)) (node (lf 17114587355) (lf 5534653800828964536328) (lf 17114587355) (lf 17114587355)) (node (lf 3359031) (lf 7305793455477668479024) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 8043735262827291246616) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698504387) (lf 9150593979034708475980) (lf 14698504387) (lf 14698504387)) (node (lf 13503584176538181550126) (lf 7674512144379207122956) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647179) (lf 112159246352424) (lf 647179) (lf 647179)) (node (lf 8781505959783715651750) (lf 981901273039798312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724066449) (lf 1103473177566429196) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105589) (lf 7674584206371291693076) (lf 2105589) (lf 2105589))) (node (node (lf 1237015) (lf 1035933476740448320) (lf 1237015) (lf 1237015)) (node (lf 172627486654490) (lf 1008900881242652716) (lf 172627486654490) (lf 172627486654490)) (node (lf 12765570287955625000986) (lf 1103496268921569316) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195157) (lf 891806189405683744) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 1035951068926492768) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 8486421113790339317824) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490641) (lf 8191020976244990836744) (lf 141302345490641) (lf 141302345490641)) (lf 3506497))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1143997876692353048) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9371954912317672259668) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248936113) (lf 7453178237092054122508) (lf 17248936113) (lf 17248936113))) (node (node (lf 1433759) (lf 139646432772107) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 136347495727144) (lf 12953460909) (lf 12953460909)) (node (lf 14295916739) (lf 134702523645972) (lf 14295916739) (lf 14295916739)) (node (lf 140204310257855) (lf 7305604289999667413014) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 13745439023113) (lf 1117002668079775816) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117039) (lf 8486367065097252634678) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321755) (lf 1103492970789290026) (lf 6510321755) (lf 6510321755)) (node (lf 3244321) (lf 7305703376888051138596) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 1144050653854679160) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 9371954901322555981888) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859779) (lf 882780298318970888) (lf 1859779) (lf 1859779)) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 3020201989) (lf 8486276976612030644248) (lf 3020201989) (lf 3020201989)) (node (lf 44535120437257) (lf 8265123239698251857992) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 828759097586614280) (lf 15503777959) (lf 15503777959))) (node (node (lf 221195) (lf 774702701744422923) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 100062269456424) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 7010528436916257636364) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 8486367059599694495788) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005335) (lf 134700509429786) (lf 14967005335) (lf 14967005335)) (node (lf 3227907) (lf 7453367393773962166294) (lf 3227907) (lf 3227907))) (node (node (lf 6107160603) (lf 116557293060180) (lf 6107160603) (lf 6107160603)) (node (lf 869299194305118384) (lf 9150539923744552026166) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12913288357932668928030) (lf 1103490773510832196) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3457325) (lf 936849888703545382) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 7822320290746845429784) (lf 56628540203047) (lf 56628540203047)) (node (lf 50032947060803) (lf 8265096220299510841420) (lf 50032947060803) (lf 50032947060803)) (node (lf 15973564586) (lf 5534689831825006821388) (lf 15973564586) (lf 15973564586))) (node (node (lf 112711552868493) (lf 1035911486239457304) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 1008916274136809512) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 134702523547656) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089207) (lf 675621310113693716) (lf 2089207) (lf 2089207))) (node (node (lf 5704425491) (lf 900825487919087680) (lf 5704425491) (lf 5704425491)) (node (lf 106115288719513) (lf 9371864818334892130348) (lf 106115288719513) (lf 106115288719513)) (node (lf 5704851481) (lf 134703462531104) (lf 5704851481) (lf 5704851481)) (node (lf 3195149) (lf 7674737332057157451802) (lf 3195149) (lf 3195149))) (node (node (lf 990895282450497676) (lf 1035947767908483083) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14161600707) (lf 9372062982216054931510) (lf 14161600707) (lf 14161600707)) (node (lf 17114587295) (lf 6493884492663606050824) (lf 17114587295) (lf 17114587295)) (node (lf 3522871) (lf 891820490707484740) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 1333088032240467976) (lf 9150539907251877609496) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 59928820162635) (lf 1144026463994675276) (lf 59928820162635) (lf 59928820162635)) (node (lf 1958095) (lf 6272568601973985820684) (lf 1958095) (lf 1958095))) (node (node (lf 81605370723245044590002182) (lf 123151745089547) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 1117009263874179112) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206729) (lf 1103489670241091596) (lf 15101206729) (lf 15101206729)) (node (lf 2007229) (lf 7305703368091958116372) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856673923078) (lf 1144019866924613643) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1548461) (lf 1035922479141126188) (lf 1548461) (lf 1548461)) (node (lf 121510733439179) (lf 1103478676869480486) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211543) (lf 936856480001851424) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 1144037459110920203) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 954868680830386240) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942032) (lf 6493929528659879837704) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178821))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 864785690750451752) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 9150621005030519259220) (lf 121510062301381) (lf 121510062301381)) (node (lf 1712305) (lf 738667307118886924) (lf 1712305) (lf 1712305))) (node (node (lf 1187857) (lf 900814492534374444) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 7084369473998944649260) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 1103496267847827476) (lf 1728659) (lf 1728659)) (node (lf 1153061708849987774) (lf 855766396733489174) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1677910025) (lf 954875280517398604) (lf 1677910025) (lf 1677910025)) (node (lf 864796144030826654) (lf 8043681236124437119030) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321741) (lf 1103486374122078256) (lf 6510321741) (lf 6510321741)) (node (lf 3309861) (lf 891813892295540772) (lf 3309861) (lf 3309861))) (node (node (lf 11476967587) (lf 900803493189976088) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347334) (lf 9150620994035402981440) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1603340847750594596) (lf 999873890375434248) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 83569594925080) (lf 15235080355) (lf 15235080355)) (node (lf 15503777987) (lf 8265060189303468556360) (lf 15503777987) (lf 15503777987)) (node (lf 61029808365607) (lf 7231862342004387381256) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 79791760605869320014209030) (lf 3408255) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 1008900880973791272) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989769868) (lf 9150593986731289870426) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 811091) (lf 6125057699778824273932) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 954857688331354156) (lf 2214731785) (lf 2214731785)) (node (lf 20669825044) (lf 8264961094718503436332) (lf 20669825044) (lf 20669825044)) (node (lf 6241820693) (lf 1103472078725873686) (lf 6241820693) (lf 6241820693)) (node (lf 17249067233) (lf 7305649325995941199894) (lf 17249067233) (lf 17249067233))) (node (node (lf 84122774184073) (lf 1008918476045942860) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019320927797406) (lf 9371846809433940754486) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1810651) (lf 1103503966308384816) (lf 1810651) (lf 1810651)) (node (lf 3309863) (lf 7674728330355460833316) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138823) (lf 3211615) (lf 1138823) (lf 1138823)) (node (lf 11544076450) (lf 819738701776470040) (lf 11544076450) (lf 11544076450)) (node (lf 110514274869385) (lf 1008916274405441608) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040039) (lf 936849886690279432) (lf 2040039) (lf 2040039))) (node (node (lf 1400971) (lf 900803493189844999) (lf 1400971) (lf 1400971)) (node (lf 846771849111306380) (lf 918839882200645672) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966989007) (lf 1144050653250650212) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 855785093665898508) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 900819990360948790) (lf 5570207763) (lf 5570207763)) (node (lf 105015642841239) (lf 8043681230626878980140) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577519767) (lf 134702523695130) (lf 16577519767) (lf 16577519767)) (node (lf 3350935) (lf 738675003700281370) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 1117009264881107028) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1597507) (lf 9150566945342316298294) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 1103492972668338246) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 7674728331454972461094) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 9371846792941266337816) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 8265123241897275113548) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315497005) (lf 6272559594774731063308) (lf 7315497005) (lf 7315497005))) (node (node (lf 139275) (lf 94567060045864) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 954875276826345512) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 1103496267042521096) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 8191029990041315360788) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235091) (lf 1008911876090232843) (lf 117108257235091) (lf 117108257235091)) (node (lf 136352328261814) (lf 9150539918246993887276) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120770585) (lf 1103475378200330276) (lf 8120770585) (lf 8120770585)) (node (lf 3162383) (lf 936838887815544864) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 1144034160575987723) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 8486403099391829803072) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 6051198663690790535176) (lf 6510338129) (lf 6510338129)) (node (lf 3506491) (lf 7674737351848366751806) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 9371927857734559154200) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710733) (lf 981901273710936148) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718439) (lf 7674521151578461880332) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695889) (lf 126450682626055) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 1117012562409111592) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 1103512759985618956) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 7453367392674450538516) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12282175639) (lf 1008916274136809479) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956079) (lf 9372062976718496792620) (lf 69823350956079) (lf 69823350956079)) (node (lf 120410684874907) (lf 1103492970520854566) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 7305658340891777351716) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293649) (lf 136348770959460) (lf 53330676293649) (lf 53330676293649)) (node (lf 954875284611965122) (lf 981890278594658368) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6778806339) (lf 7674521149379438624776) (lf 6778806339) (lf 6778806339)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3539285) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 7084324427007554584600) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 9371864833728054919240) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238163494748198) (lf 7010510420318724866056) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 684626317392527492) (lf 112159246352395) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786243596) (lf 1144008871808172072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465227) (lf 1144034160576069722) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 6494001588452941152268) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 1008900880973791243) (lf 5436088337) (lf 5436088337)) (node (lf 1396149973036613654) (lf 9371765739143089799212) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 121510330671253) (lf 134702523662358) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018049) (lf 7305658333195195957270) (lf 17249018049) (lf 17249018049))) (node (node (lf 828746454143238280) (lf 1117004865827602443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223028256) (lf 8486421108292781178934) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832804045) (lf 134703731900490) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 7305676356389798494246) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 11544076420) (lf 7822284261949826400280) (lf 11544076420) (lf 11544076420)) (node (lf 14027399365) (lf 1035937872303915080) (lf 14027399365) (lf 14027399365)) (node (lf 16644882632) (lf 7305793433487435923464) (lf 16644882632) (lf 16644882632))) (node (node (lf 42334217674757) (lf 954846692946640920) (lf 42334217674757) (lf 42334217674757)) (node (lf 3288719399) (lf 105559827677224) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1103464381204840456) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 7305793435686459179020) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 1008906381418037302) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 9150485875051465343020) (lf 135802505322647) (lf 135802505322647)) (node (lf 135254024700054) (lf 134701180551200) (lf 135254024700054) (lf 135254024700054)) (node (lf 3178761) (lf 828753601236353050) (lf 3178761) (lf 3178761))) (node (node (lf 14832328845) (lf 1144030862041055243) (lf 14832328845) (lf 14832328845)) (node (lf 5570617411) (lf 9150593966940080570422) (lf 5570617411) (lf 5570617411)) (node (lf 140202833862863) (lf 1103503968455868496) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473717) (lf 7305793452179133595690) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630683653) (lf 3260783) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 918817893578801176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698520779) (lf 9371927886321861476428) (lf 14698520779) (lf 14698520779)) (node (lf 1648386740300070958) (lf 7231790286609372577804) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 647185) (lf 105557411561483) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1035940071326973992) (lf 12819226791) (lf 12819226791)) (node (lf 15101206735) (lf 1103464381473275916) (lf 15101206735) (lf 15101206735)) (node (lf 1153058410315284664) (lf 936830091722489876) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108257235077) (lf 105562445217856) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228210715) (lf 8486484153190006341676) (lf 4228210715) (lf 4228210715)) (node (lf 52232909905947) (lf 1103489671851704356) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 855775192826560544) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 123154631262304) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 8043699256020504772672) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510223393) (lf 7231790284410349322248) (lf 6510223393) (lf 6510223393)) (node (lf 3375425) (lf 8191291226307494019142) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 9371954879332323426328) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114897932) (lf 1008922871475208276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958097) (lf 828747003226963980) (lf 1958097) (lf 1958097))) (node (node (lf 1302663) (lf 136348502523944) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 1117015860944044072) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 1103473178103300116) (lf 6107586627) (lf 6107586627)) (node (lf 141304358887615) (lf 7674755343157132083220) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6715326495144419672198) (lf 1035937874518523976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691372719) (lf 8043645207327418089526) (lf 106115691372719) (lf 106115691372719)) (node (lf 990912328639266970) (lf 1103478677137915946) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326235) (lf 828759099465662500) (lf 3326235) (lf 3326235))) (node (node (lf 87046201075363972919787536) (lf 1117019160754192486) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 954875284410613892) (lf 1008911876358930496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892579) (lf 792708304429383688) (lf 1892579) (lf 1892579)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3342681) (lf 548883) (lf 548883)) (node (lf 3020234789) (lf 8043555118842196099096) (lf 3020234789) (lf 3020234789)) (node (lf 44535120453641) (lf 8486457146985404858440) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 6494019600652427411464) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803498022609030) (lf 83565568262155) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 95119232770189) (lf 954863182198259752) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1035951066443448416) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 7453232280287582666764) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 1035922479140667403) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 8043645201829859950636) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 1103492969447112726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 891813891356016662) (lf 3162371) (lf 3162371))) (node (node (lf 101165338640520) (lf 1008922873824018516) (lf 101165338640520) (lf 101165338640520)) (node (lf 141300197744825) (lf 8265096208204882935862) (lf 141300197744825) (lf 141300197744825)) (node (lf 69825498701915) (lf 1103492972131467326) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326251) (lf 882806693175001126) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 8486367048604578218008) (lf 56628003282983) (lf 56628003282983)) (node (lf 936859236700815496) (lf 9371981927318366765128) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15235375275) (lf 7674737322161552801800) (lf 15235375275) (lf 15235375275))) (node (node (lf 9887797121270329483274) (lf 83571944226840) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4228243499) (lf 918844280247222312) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 1103473177297993736) (lf 1712209) (lf 1712209)) (node (lf 2040055) (lf 8191264172823892541452) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 1144014369366392843) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 8265060173910305767468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967253) (lf 16443179040) (lf 8120967253) (lf 8120967253)) (node (lf 3293449) (lf 8191120065332397817882) (lf 3293449) (lf 3293449))) (node (node (lf 120956615032972) (lf 119853479051275) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161584323) (lf 1144014369366769718) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 630578716770140168) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 7453376415266868084784) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 8265096191712208519192) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 9371954907919625748556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503584176538181550126) (lf 8191020978444014092300) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385055) (lf 116557292929064) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1008922871206674472) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 1103475376589717516) (lf 15101206733) (lf 15101206733)) (node (lf 2105565) (lf 828753600833699860) (lf 2105565) (lf 2105565))) (node (node (lf 84022336846697872777953286) (lf 1116998269764829248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 21072527386) (lf 8486511174787770613804) (lf 21072527386) (lf 21072527386)) (node (lf 12765570287955624935450) (lf 1103503965503078436) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227925) (lf 891809487940616224) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 1117015861950873696) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 9150503900445091135552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 675614713043927048) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522881))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 9150620972045170425880) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 1035944469373681748) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040730801) (lf 7674539165976971395084) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695903) (lf 819749693805658123) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 139646433263656) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 1103486372243030036) (lf 14295916691) (lf 14295916691)) (node (lf 140203773386943) (lf 738672804677025814) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1677910037) (lf 1144024265575612488) (lf 1677910037) (lf 1677910037)) (node (lf 140200686117023) (lf 9150449851752004452406) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241869909) (lf 1103496269324222506) (lf 6241869909) (lf 6241869909)) (node (lf 3277089) (lf 7674638258362913259556) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 1144050653250650123) (lf 2885984291) (lf 2885984291)) (node (lf 12027628456416746422278) (lf 1035933474257403968) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1859747) (lf 891787497707929608) (lf 1859747) (lf 1859747)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1138821) (lf 1138821)) (node (lf 6778363941) (lf 9150359763266782461976) (lf 6778363941) (lf 6778363941)) (node (lf 4899512329) (lf 981894676641169480) (lf 4899512329) (lf 4899512329)) (node (lf 127008828350631) (lf 7231916385199915925512) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 774702708119928856) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 1035927976698888232) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 9371981940512506298464) (lf 7449731143) (lf 7449731143)) (node (lf 1108019663920054450) (lf 7453250294686092181516) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 936845489248239752) (lf 1144008871808172043) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091735) (lf 9150449846254446313516) (lf 105015777091735) (lf 105015777091735)) (node (lf 14161600663) (lf 1103472078994309146) (lf 14161600663) (lf 14161600663)) (node (lf 3252619) (lf 7674728322658879438870) (lf 3252619) (lf 3252619))) (node (node (lf 6107127827) (lf 116554944118795) (lf 6107127827) (lf 6107127827)) (node (lf 1153027620231151800) (lf 9371900852629469298742) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12913288357382577569822) (lf 1103492972534120516) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178801) (lf 999900283486847014) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3539301) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 8265042148516679974936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 954875277900152908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15168258218) (lf 5682263784414951669772) (lf 15168258218) (lf 15168258218))) (node (node (lf 11610988677) (lf 1116976278524854279) (lf 11610988677) (lf 11610988677)) (node (lf 7449600047) (lf 109957874253864) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502292496) (lf 1103486371437723656) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783927) (lf 6051207677487115059220) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704458261) (lf 954868683179196480) (lf 5704458261) (lf 5704458261)) (node (lf 136902151184567) (lf 8043735273822407524396) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120868889) (lf 134704133701664) (lf 8120868889) (lf 8120868889)) (node (lf 3244301) (lf 747687700647411744) (lf 3244301) (lf 3244301))) (node (node (lf 120958896734348) (lf 1035947770391609434) (lf 120958896734348) (lf 120958896734348)) (node (lf 15235342531) (lf 7527172407557188288576) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161129118) (lf 7231754255613330292744) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3359035) (lf 936856486981271620) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508168) (lf 9371900836136794882072) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535388921869) (lf 9150621000632472748108) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958063) (lf 6493929530858903093260) (lf 1958063) (lf 1958063))) (node (node (lf 1187979) (lf 6711214087) (lf 1187979) (lf 1187979)) (node (lf 26941055115281) (lf 1144030862041055272) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085524113) (lf 1103490769752735756) (lf 123709085524113) (lf 123709085524113)) (node (lf 1810621) (lf 7674638249566820237332) (lf 1810621) (lf 1810621))) (node (node (lf 10256632915856606773254) (lf 918844280247222279) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1116987273641754668) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 134702523793446) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227927) (lf 909835981346619424) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 126452897726564) (lf 14966579351) (lf 14966579351)) (node (lf 117111747322053) (lf 8486457142587358347328) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589668560) (lf 828744803935240200) (lf 140752589668560) (lf 140752589668560)) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964965) (lf 900814488306286632) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 9371981933915436531796) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248690353) (lf 747674506507845644) (lf 17248690353) (lf 17248690353))) (node (node (lf 1140957193) (lf 900814488306286603) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 7379517379178834346028) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 1103503964429336596) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708313116862) (lf 891795194289324054) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 18143619751945) (lf 981896874993221639) (lf 18143619751945) (lf 18143619751945)) (node (lf 1144019871287656622) (lf 8265042165009354391606) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6241820749) (lf 1103489672657010736) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 909828290805055524) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 918817891967893528) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 9371981922920320254016) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603336999258325028) (lf 6125057697579801018376) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p41469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c153478780d643944168787047e005400390aaa1cb01ac39b876321c9436e86d8242a2f701ac0bc815ca167037485981eea2f309d417d51778ebe1daa85cc01b01ba42e438d47e190c61f828bac227045645ce0fe82a4a2e304ac88f47f18f9a1fc286ad0d501b945be02e916d852e45ae0fe82248e931d2406e500381ba400c25d516981ba1304801d0030e8d459e08a82faa2cb44440f4516385ea0a92864c1fb2191453e0bc914ea2c301ac07f80b10106457e887873ea2bb04a40ab509380ee424a3c6c78d10d9456e843915990ce1eae43c87aaa2af018402e81bea2ab0d8c1c65153827606428a8c8870f8321e43e0514f80d6041c0e281e902ae45363af8774a26344c43e8479590161f343a247438f2a20b43a1514b822a0a6c17d514990d21f4a8a3c363220d4516258852ea2870b0c12451418d9244fe369886710f221da3c6c8570f1a096a89ec7af2277215c3c65139860a1ecc3ec886f210d41ce8398304a1270b0c8495137910e206e43c881aa0ff1aac83f50618d561b223dfd0610f7d21a64358868a26b1d3c06e513389ba1782898c8790f820d4a897c38d20cf419c3df512d89ae1a02895c1d9070d44a61b58352910722144419074a24f1d544398730a24b12d42df512383b206e2890c05d0375447e03a81dd063e05ba3c8c26b01ba42e43c8511d90e21e3a88dc6ab22014466089808ea22f01cc08d8435012d44560f080faa22707e430482448f07218c3c151118eea443e4318732a1ff01bc12b90fea21b01b40ac510b82f207a238fc06d0e3d442608880dca20f0c0c82b8352a20b22143df510381ee0e1a880c30320e741cc36450e18f22438417350ff808202023d5c7ab06051cf6439873ca1fb426c1734feb8d121b4c7f58858a11f423c37550fba11e41d2396c72d11061baa87cc5fd21431a248508834a1ef027c03781f921d209ac87ac78121e721cc3c850dba1b61e0a878c06f21d143563a388710e751c9e081828105cd1c963f880dd0e4e1d4238cc77f0f0e1c64392872f0fde4352877c74b01b9435686a8084a1db218c3f550eb8f0e20b43f750e983f20902873c3ad07fd4396040800502ad438e02b900aa1c321cc3d050df8152128c07d50dda1ba037286cd0d901b91d7e431875ea1bb1d7c86dc8630e9543663a6901f02ad1c7e06e874b0e3e1d7c0af50d781ba1d3c17487a78e4a1e9a86ac00907f1434e438875aa1a3014c867c629012542be03690aea19b01b4021810702f2432e040909981ba426439750c9859e01dc18e82488edb21443b650c788460faa862c18b0a5d429e853877ea187072c0ab50c190e21dfa85fc073011d1da64398768a17b21c43f350bb81ba1d2c38f87eb07ed42e64398748a16f1c6485ac77103d542ce84c8770a163038c17d50af825242b606e874b0e3e1d7c0ac47618ec221443c250ab82ae0204854c75b214f21c439750a58ee6428e4398754a143221442c509f8e4a1e1a117c78701ba1c943a74227844e008c11741a7814a069a84ec1f9047d069e09781a6a13703743cf909990e21d1a84bc0e301ca0e1a84ac077059e424e0fd8248812b01cc04a4ffd80b23ff2848c6e9211f220c396887590ea1b4a846c0a5034d422e1f9852e9fb71a9c7ed50898962175a843c6a70d910e060f085da86ff0e0407a837ea10b03dc1c150838e0a198437d50818d8a0cf40b382fd06691ef635183df0b1e1442395c72b0f7941fe1a987bf0e5a21943645057a0ae1efa83ec6a30d9d41ee10282070d3d40e61ad8593207141e60b38336a0ef02ec24550758d4e1baa821d0430f7d41ce433907190f21eaa394c8690e521f4c1c6506f85ae0e32836c13b060941ae35c86a10e1e0cfc367506983fe00ea833c72d0f9d419635786eaa0c707941c750618e5a1f3c1c7505f871e0c4c82ec7cf0f6b22143da505b8d4613c42c8814d0a251eb63d6838f0e521f4a82cc88320af22143d450558b221b82829c305202b1b4c80a87aca0a31614370504f84720c4242ec85d0d11413626d8680a0971acc37d5049826a1a7a823c0610451411641088330f8d20664428818a087221443250418e521ee4189503f90d61eb281ec3a120770be417880faa07302ec0dd4fed8d1a3fb281bc35b0dc140d61658272a06716142278482a0631abc1b28310a05f148c28d8138a05b01cc08c808e8a630eec298502b85ce40a63bf88710f3d409e384902586b21b82811c0790d82102a810c7ed203f21443b0501d80f212ac80dc40b0c22186434f501981da03cc01d50178da620e480ac86b10f507fe0ff82010d3d404e25a80faa0231a4c34c852ca01f165c2e8482590e22092806c58b0915402e03984350125402635086b30d9d401e03981190125401603984330125400e43888008a6302a425584568a5714c434a852aa00317542e986e09fef02a41da8ff69fff129403c84230766102a7fec073023610c40494ffb80e61294215840a9ff301cc08d843101213fde23884a308ad3fd6369838d10ee21e43e84ff38b263fc61ae86e09fdf1a3c7f6c35b0b261b827f5c88510e93fa610182729fcf1b242fe8fe590ce20de43c88369fc70a24369879d10ae21f27f0c58b0dc13f7e3108fd29fbb15d42aa44cb8996137c07d4fdb8d921ba44328fd9910a220a7ebc4f509ee00ea7eac36106a13f4e10182c904a1) (q (ReplayFast.packedGroup 6 0x1b82911c23f24430c2c1be521f83fe08b290ed10f0109486e1d9840aa4331c8c3d4521785a61be290ac6bd0df1484e0ee9211825605ba907c1cb02524432906c0470161482e11282010c7d48261d9842507d9481e80f910ca3e70e241a351d78ebe05628eac12903861cfc3a0875f0eee055c0f4830b238f0e241be51c5a1a60562344c3110e561a228d6c11708fe03128d5c3b307d91d0e058874304d546963af910ca1c30ab40fb90e104d5467e36987d7071d0ede1dc83b70d3d466e0e78832a3170204854907ca0131c0c80451878e0e1af42d586f8a2ff020439790d3221945f618891718f6a1ea28b2c055217d45863c091438e7a02c2889c785203e057a87fc17920f943de362833a86731d7c0af433186621a5c19c50eba1d60fe2874c03f0161439e094815ea1cb01ac8d550d581364352117c06f045d436e03790daa03701e480d4725892e1c92814c2af20511c660388718a19b0714866501d87764072871c10b2359434624990e4a19f0ac48be48858142471a440c4a1231521fe15d91a490fb01c4889487b8932439a43cc09b22c121ce0e291f290e301cc868486b80e6433a431c07923ad218603c91d482b307140ac485d838a45fa42bc4912335215604d919e90a70ad487b408580d60212040c06b0101020e0358082810f01ac043423f80de08fa05ac09b016909ae04f826a834302740d043fb80e20fea1fcc07107f102c604d80b08883028422043f780e20fda1ffc07107fd0ff603883fc848b01bc122424180de0902121c06f0485057e036815e82b701b40ad415d80da05720abc06d02ad10fe050843e8887028422140b3813602ca05bc09b016d11160508444811f01d4047485190d62172422c86b10891ee643587b8907321ac41c484b90f2218238ec8630e39204e43188128ef7218c3bd475790c61d5a419c871230d1c5e43887168fe721c442547d990e21fca3ebc7d90fad1f263ec87c88f671f643d94831906620c2410c83310412036419880c8fff20cc3ff43b190ae0ec2423c857108d1ff642b87fc9077215c41d4723910a1c8a420c88510811f363e68854905f1f3441748178f9a205a405c7cd10151f963e687e4905b20b4429477d905a1df2415c8511055205642888148eef21443bb471b90e61c6a3efc8730fbd1b4e44086d290ef21fc369486190ee1b4a42fc87d0da5216643d86d28d13218434447db90be1a22391c8590d110ec63ed83b080371c8c00d47218e42006a38ec71d00351c6e38d801a8e2f1c5c00d50c3820e01ac8b2509d80de471283ec12900da430a81ac11300a642fa803c07722853fa635b907c9fbf029c81a44578152115a062c0a301893f4e03b8fde849301dc124425180ee0942126c0770499092e03b824a849f01dc1274273814e09ca3c7c0a71fd1144e3518512881701e4205416f80ea05ba048c0730121025e03980968a331a8c28c45158d461452288c6a30a21145e3518516812701cc04946cf8d421b3a3bfc18922e11d9e02b90068eab046c871473380ee3f4a277c257021a070c0fc809d055e01bc092817f008243fc39787310e6621c443988630e2e1d9c3bf878f0eaa1dd400d81a121d24274135814303d617ac27786b104f615ec7f55165a2ca02028d5c5cf084246aa902c5f50075480e39988630f460baa3cec8570f39480608490fe8cdb0d6415041b78cda1b820dac1b70dbe06d28ffc2b1021a0e2c172511980a601d488c51fd84a60b9a8e7c10d239d45760e6806f061a45728fdc5bf23f313e42b751f78cb60e8e38286fe873b0e8c36c839c8ff31f343fc51f580ae40b2047c055011d44264388766a16f026c0818281009202c23a3c10d014244242e790b70e8d47ce091817302ad47c605281db23a547be215852ea3db086c7f351eb8c5a0d1a8f4c1fb05a2479e03b8617049547960c3852ea3c707ec11551e182c204e23a6c4050a5d037606e874d10a220ac2cd4ff980b23fe28efc07300ae024a8eec4a70d01476e3a680dca233062c88c5109891e44228ecc02b0046475e2168092a3ab047425280faa3a704748e8c4a701f5435686a80b4811f061c047475990a21d628e7c38b03d11fae04f871e8e9703743a588630fd6464a8e6c0fb022a06fa8e5d0bd0e5d465606e91950e8d1c9603580a10e4a4662814c06b205147268a681eea38f0eb422250dba1b603728e2c2b52139470e0c281eaa38304748de51bf8fd21fd643987f4a37b029c16080faa37701ac06e874710e21cbc0428007045d46e617b80faa36f03ec05181ba8eb742dc3ad51b581ba1d1c3a5887110c61cbc3f5808300120fda8d9c32b070d1f9e3f388712363200426051af80ee0b0c07d51ad883a12ea8d5c087235344440f751a5839a02748d251a7861a1e1a8d2c12923470c3438f51a186160e1a8cfc03f01691d3e06e874f233b20b44298654a053095c8145199891e01ac1d69198a33701ac8ccc41707f1465e05c82a8a05340a484e518da31a03728cac871100212f28c9c06b082e0ff28c8c4db01f5463e08b82a8a31b1d2c88780848ea31d4406e518b8dca167a0acc06b02f205628b4c5cb22d146268878804a30f1d1c06e518584ea0b9a117c22f048140a681482ea90b721e442d8688a30701ac12a80430101460688787a2a2ff05e40838257055e1e1a8bec38b05d543962e584c0a157) (ReplayFast.packedGroup 6 0x4a661d99298a6d7126c1d6860907fd4da630483fca6cf028424c88329b6f040c0868db6a6cb04240858f76a6c705f40ae53618b8e16729afc115052a03129aec6ad0dd14d6e160829126b307f41394883910621927f2cfe50d914d2e03a934aa6af117c22d8e4ea6ab0eb424b841926a74b1c1fb535182fa38f29a7c70d0d6e4d361a286cea69701e4295534989661be29a3c03f08be02ca9a2c06102a54d0e16282faa6831cf4059514384f2450c9005231809e48c299fc0a7059603ea99ec7570285449e20f8509224e020a99dc135211a16d41bf5339824604a471f5337858a0df2893d12702854cd609a908ca287450c39850ad80da42b2999c06504554cc6032803aa65f17c4361869e9f6f0eac1d48fb6a6570ab40fb827704d54ca607c80e70496008c049446b895611aa86ec1c521ba0572989c1d905960df2975d03f0fa54b8e2c980c3037d43e6162838693e70e9493685e093db08e47ca49e18bca17f24e9c5e521f126f62c685da93471c3c37049718b121b8248bc5890a210a2e145932b0c5a27b240fc64326511fee279851088d70eec205428ba6260a2a1f8c0c305510f9e1f3802507e10a2e4b8846b13460a2c1ae881f13790a2e4b8846b13460a2c4e987fb122d26f699589ed13171a844a9c70b0dc123ae08b80c490ef017c23c83b507d11fee3fd89e1013e026c2bd885f0f3a4b8a3fdc64513c10a2e4b8846b1346207c99589ed0d421c34370828b06ba245c323898b0897135c2f0428ba65627b44b8846b1346028404e882325be26f4145844b131511b6406887688971adc27c85a1257614a4225844708150a2e40f828b0142026c1e7846d26161fea145c6d1265627b438686a10136027c370835d25f20d6c48b87c512a61e7414582dd11d5207e29a858d13a511ae97589f3013a028404d932d137a4c642b9858f0b12262c4e984b90aae207c3fe846b0c862782996c58309e6144a995d31710ce4bac84389f2a6530f54236532789e6145a992c36306a94c8e3628532a6431b1419a531f89e21452899c71122654c762ca86e6a6370d94189531989e2144a98bc7c125f14c5622792baa62704ec988d2f9261f1f0c81f8304a61b1c44370530ba20a4be2984c585089e15a2983c6c502ce14b2982c4f12607164428845578b2e155a980c2cb07054bfe38986e0a5d71c1497552fd82a2145a97dc4f90ad546e617791b8a5d74bac411c8230f924be604e809f06ad4bde26b85dca5bf15dc96f52f58cca198c07d84e30bb94bce33280faa5db45241c752eba5d6274c2d592ed0bb54bc60a68512a5db027405085730b02162497852eba5d61b4497692f30f8e208404e80a10b22161c97852f38d7a027404f865b0df60d7c1aa52f1937a4b7c4d152ef86be0e3a976d2eb0da21af404e80a10136027c4f086430c8a262c48b865b06ba030c37c86fb0dc233842ca835f089e0d544de87c71042155a975c09d0136027c97585730af6268c35186e106ba245c1ab87c50f3a0a3410b88eaa5d7027404f92e990ea44141ab52e78b6a1bf2972c65b0df54b8e146821911d54b8625384e301f54b7e2748558a2570b2c89552dd80de1fbc876909f21de004412052db8142126c41951b78b2640e41ad91b6a5b316142b752d780c208aa96ac73d0fd14b4e1fc91cb010921ee036887b2042057a968c04700da04040588873259f434c39d52cd8bde18e2965c58d037d4b26022841307f24b1e8e58082a58b106420f8fb49d633ae43048eb08bbf16cc27c85688bb3177c36b85d8a4bb02c492e81eaa5870464802c05920094b060c4816ea57f0e2c0e390c2a57b07441868156a57713e42c085a10ad14ae60cc816e816b041402584690169438613b90e0a56f010c04252058bee481295ac29d0dc14ace35f86f8a5631c3437052af8b56175a956c3bf077a1a7a955c7f107ed4aa62c58482a54f0c348ae8761047d4a96252840aa547054c950c59103754a7e2788510a53b13a42a950a783ea460c853823ea5371c4c1cf5299884a102a94bc49310654a5603a81dd01f50e661cc86e0a5271af438385ab0df94a468af80b2a51f1084041928d8e72202c260528b83be05ba944c67b0dc14a1e33a86e0a50b19ac37c5283823248b2940c39506f949fe0c5911f004242fa93ec1dd058a0e5418f837ca4f7196c31e522d80aa48b2911c2b503f2027c03790ef0f06488a93cc57510b149de24a9194a4eb0ae4877527381f21392938c1e106f949be2c786e08cff19fc370526d858a07848e9526b83c2404a934c5ef0c7d1ef627887bca4cf173c25d52658cba03ea931c35d054d4986302840aa4bf07ac059925d8e7a1dca92dc3b707d949662bf86d2a0270b4c80952578eae1cfa3a1c10d008e1d0a92ac6d30f920d42929c30324a3415c1a8524f88d202ca805c11b20151d0e13c8742a49b434c907524b807208aa924c30320e21f441c652478b9e07aa922d10d203e1c82921c4a509c949060d981b124490a7e14f86e0a38b4714397523f80720faa91cc8330ea21cbc3f89238a47b1cd43bb81eaa47710840434397872e1b8291cc085246f00241fb52358b9207ac8a6d14d221948ce0298113201548be087922ea46314240a1522f8b9e42d641990b4a45b063485f5177a21a45dc0d0522b905a194a90bd21706f948a637b837ea44f00ac11252258cf2))) (q (ReplayFast.packedGroup 6 0x506c0a98dc91d8322cc45785350c5a22a26e4c07700ea01cc6e48ddb03063b026e4c07700e605f40bb8dc89d971adc761833f06863b2ca0dc07900ea13c42974ecb9d9618ac88988b3115e14d44545113a22614f429c8968a227265c2a189649d973b2c88994110a7250664d0823912515046496823913a1444e46d853911ad3b2e44a941111413b0e9a580f301de01e403a938b0e0616fc35b8dfd89f214ba6efc17b1bbd372e6fe8ec31b9601d403981731bbd3b0e03a8dfd00e637c26fecdfd02f205fc7614dfd9d9605d477d4de9a22609126eac07500e637a46fe81731ba9505e1b29065282b0e34a09c7d711154b8e1ae92e2a82308e445e540f85220beaa06c5870dc1502e03c807500e63c5c71281791eb13dbe12b82551edd50264689407924a08e44b75405845e500e00c83fe9f6701e40398e2504ae3ecaa00c01d005608aa9cfc6dd273d4ffe39a87ed082e4ff61fb800901054fee854815ca7f30abc11747198e32090282fc1cb039a417a9fbc587037d4fd61d4841107ed4fce0fa93f1857a09029f7d30302a5487690e8804a7db014c0898090a033406420553eb8966102a9f4c61d26e14f9e3829284a3670b3c8d953e588f24f8e1da8456a7c3038c9efc0e50b6a0e1a9eec6bf0df5158e2b1908ca7b716d484653d9a0f60922873c1cb21cd4f5e03681d322694f5627d83c30d3d4f4e2b28530a7a30ad412253cf83a2057a9e6c585088e177a9e5c1cb025205cc8bb53c98226024a9e3c26b0f2e1f3432850b9a17219429e2c6310d3d3a9e3838ea6a74700b400e87110bc244cc26b83eaa727087c10b88e0a4d301dc125803101f5409643388370bf53dfe3308f2b8d761be2744c4f11ccf1b1434f47ff8c861ffa4c8c715204923ce02a8094912316342ee483d8d7e0dcc9d147ff87a217ea236c44f091110ee3ff883c84d315d42cb8552845b0d7406182a4833f191410c82dd051d02be05480a724d102b68388306804f009c733846d11e63dec4c89391138a247444880a90146026400f80a7006202944f3822d043e3cac7448f7f1ed606740cf80af015a099c134843a9ef7163c9c948f391e602a40518f7b25414f0e1af90838d76420a7bdc0a9014e3c7e337863c91e7009c733846d11e526ae1408e9a91e723cc4c889ab123a00cc00f803113ce0fbc11483d504323dea733c46d2705398678f8e6708b6398278fc45f08c63c7a9d4c58b27514f0626885e0a77f028c017801f014a054c0de489f8e121b82013c027113d4ed62c8939386b64efa950c593090d009e07680eb01d2009c05180a506b606ec0da91b70ae604ec18287b30da62626323898892230d6c05180a52541241e32486e8913f227c488890692fb16049c94911927a14dc488489f8146029444f859112f9227e44f893d0a8a2442951d071060925f61ad814d037911b6951846d12fa458c9da53bf8d464bfa9dac35b127a4ed44888537120d4ef63218914a777028c00f80a700624e7a9dcc0a3014e0a929dbc83b0f5d458e1ac9162a76b028c0528591037a05341a4493d86b624f29d9c4f10e9b1b043a653af8b124c6285cc82d226910f681f8302887710ec21e90b892fb4a8c4be846c9d4709f413b8ea29ee340541814e8b9d1609e47b853ad842e087c47253a98152028c26b8486a72702a405285a50ad92626322898892fb0d6c07680eb01d2009c05180a5069224f40da81bb236e04ec0a68573060a1ecc9c9897ca5470d0c1ad92a2a727191c3695391815202942c193ae88db11b49d69391272624729c8c0a30062029413a9047036911b605180a5275224749d685730b22164c2c389ab132227142369391276304ec0da539189d24e42236c64708d9203e3d9880ea547028c017801f014a4a8c0da53af89e615ba9d6c35b2757028c05281baa7530d6c9d3c0a3014e0a9a9d2c03f01014e8e38486fca7431c2c9c5539f84560a9a9cec85f107617ea9cdc2a72733007c018822aa72f0c4c9cacfad0d914e4e36f91638146029c8b1538f8152029c93d520b8f821eda820d04111113eb6395886e9d4f16ac2ed49358b2e1552495c03f0106457c42a4927805e03a40b7815501460294753893512564e3c493492b926a00bc074816f20b6055407580a3014a0d7c1be835b127a06d409d892b130f1aac1829171062525f64c3853712f9249e493894986b60e7a497c7ab0fa1249e82d8927127a25247d6892b925614dc4974949928214dc4a4493d814602942c681ba924f416c36f89271f5a250429b853b129244cc49e4fad8d56028c052836106261edc0da907120d9249e36f905b125614dc29d892f2266249a49ac02f01d205bc75380eb27261b641ae835b06fa24d2753c0a3014a256e0c481b4926b02a4051801f014e4e2c49a895b123a0d847d68ea704fa482c7bc5393805e03a40b7905b014602940da81bb0276062436b85730b26161c9c58991138a26ac27483050f6220349c8c50b07aa279a9c7c6d70db206ea9c6c0a3014a06d29c5c6b70d9d4e264288888a70f0d6417a83a4a70b196c34053838d6e1c3c36753818592080c125537fa152055a9bec2c326e14dee02f80c4a6f32b6456383d115710a1e838884b050e0c229bbd10506a14dd6104820b0d3d4dce04f82ad22694dc60fd824aa6df0d74475536d892e0eb41ff91bf08891c5e03781f50e2d) (q (ReplayFast.packedGroup 6 0x4040594e358dc60e1243bc40d2906140c016801d00f201cc2848e2f07d214d403a8de502ee048c2c9887700e601e46e0813b1bee06fc08090f090ef1034016801d07d2164c03b807900e6384c03a8de5198621dc23f8e351c6e0284247839b1c420abc08890ad038a37daa41c07300f201d46f281770276064445794818b224c62a3fc047028551f63ab876a9b6f00b400e85891b6d43c6039807900ea37940e2812300ee384c07880ef00d207ac3ba875f10e64af418590f11c550a7e00e802b053e089292bc0470202495aa3dc30b02b951e6186885c9dbb05e476e52b58d8214ca1cdc0f101c20e6417d867b25690e661cd8398a8e71d4440584bea8cf07d411f544b8d3a1a5c29945d58baa50fe2ca934aa817042412b82af274720cc856872f000a020244ac4211f8117562ea8419112948f633e85e0a1e30e4c1be50a783f208ba76ed23d0101373e322821f061236fe9db8602912b373c76e85d50e22103403c8895083e10846df8fc89e370ad4878489580ea01cc78d819728163ecc44a4fcb84aa429a78dc5d5083e3b746e78fcb0ba61034a1f944b274603c4077807900ee01d47ad8f1b1f4a2174186830b06fa3f0aa25c07900ee01d4a258f5b1e363e946ce885d061a48941c98fc2a8975194a0c543f8cfa01e49d192c49f9f0b5c12b94069f971c442068079083e10847e58fcf287e176a2eacedd1b9e103403c80730baa519c71b841b289638baa36c7110bc1519e039840d082a1044718944b8e2236fa441c883210d36fe2f0802d003a143c6dbc58b07d1175676e8dcf2696512ca33840d0baa174c03c80731b6e51cca3694711b8210446df4db7881a01e403b8073005a00746db8e1308220fac7084db7881a00b400e83eb1b6d51d614090fc9b6f01e4039867d0cde36dca3a8e2f0c1238caa3ac07900e61044a3a8e209b6f01e4039867d0cde36dca3bce1f082238826dbc0ab013601e403a807300d20abc6db94751c5e378c6fa8e3302f6071424f90ad28b6005c1ff547580e602ac6db807900ea00ac208804b1bca37dc0bd81c524ba09d414090471c1151ce016801d07d551c600e936f0dc151be3c18240a8db01e40398cc3082233029fcc25327f151ae2788916a8d305ec0e281eea8cf135c76e5465805a007435183eca87f00b400e847d0a1e0fa27aec029003a1a8c0a94eed9eb6105c7ae4edd9dba265ea25868913ae14ec4cb4ee58b1e4a7a76ed44b0d12275ca17913913b537461868fc69b9f373c03c80731ba23b742108eea9dbb01cc03c8dcf1ba23bb42068edd083e3b94016801d275e1684a1f4edda896373c03980791ba201dc76c867d1dba518612b88da9b9f10646e7543f87d211fca1881b49b9f01cca1f86890822517c6e7543fa89650fca3054638dee0e1aa30c0730822373ca2f88b30a8e275aa2fc40d275e5112a2ec72310c9516e3f690ed203e43bc007910ca897170434480f301de01e403a85410a6a269c295942f0b7e512c99654598f5e44ec12e54578d321a4c29754558aca4232a29c20f061151462f285faa89f0aec8d3544b8d12512aa26c6c12835512e2a085350a86269c0a688c0a893163c98c54479c82071471e4fbf88263efaa22c02d003a0fb27d9c07900ee3e6433e8fb2a887434c0ab4ecd80f201d477f81751d9951062c29430a87f01d40398190a87b1a9c373543b889e18e2a1bc421286d0a7614e82faa8730c3415d90dca86f105403c80730b9e37daa1ac0c3091541d61b19074a8670eb421f50af839642baa18c0ef00524232a17c6bd283550b610d8302a857087c3228602a8331c4c81b52578166495c0a154119f7a3892969c019000e4b4a96ac45907dd372e0a9807500e6372a90cc575211d444ea0c88d69f7b105c20e8fbc9d971cbc85e83f69c734b54059492d843625b2344d4111d961a2435c892d0c5a507a496c6b901e203bc03b807506821b3c198870307051a26316892d0d1203c4077807900e60074015822b222610542108e251c72382436586cd1bfa094c710867106fa412a889c92504723b06313896e925b1a2403c8077125a3b04a1591130c5a25a42e78f50a22718b4248810b0a0624b403c8075124a444c35b852f09ce01dc016801d005608ac4b683ed2432086c7b292c987524b22a15c689125a01dc039801d005618b4115896d043637fa4a6c21b12993b063168ec0a80f01e403b80731c263b0e7b382591f253b06344892d283a2592496c07900ee01cc20a84211c251a2603c807700e63b0c9a586b71d820d04a089407125a50ac3448e151f521064316941b12c91a2635b8dfd0e06189c273866f20960d7ca0d89291342267435885e50d1150ae35b942980f201d4297492d8d6e01e403a852f0d6e5044a038627285624b4a1489d0a8571adca08862d0c4e501c29a892512de50a6273801d005608ac316850300ee00b400e83ed243214d44e5821b07a63d9290cc6b112da086c2f292190605504635b88db2822509e31688d0a82314d4a0d88d6a80f501ca138627282214d4a0d89a0a84f181411c94110a6a506c49454078c4e18b4a035425a76e0c0aa11d18105cd507ea11941b22253b06a0f8ec0a84722cc454941b0a6a22ba760d41d1d8137f607980ef00f201d46fe85bea8430d7c19d541fa83a18b4889541d8d6e506a765c6b71d860d0c7658029003a) (ReplayFast.packedGroup 6 0x1a643b80690baa106403a80730276103420a84111bce378c38d867d1b6a3774447934b00ea01cc657813b200206446eb940103023764140835d1135398e2c981be9c6b07d49fc4dd182764eba6dbd09f0481369e347868b0a651df60e2877c9a7b1c1437c4d1583d60714091914c932f0c2c989490d8caa0e5471a48d5a0420ffa38dd4650e35231ea1f868890ef21dc20c806890ef01a42ea813b00e6105420888771c62231c447c40d01e603bc03c8075005a0074295888f07d24cb4a1785be918f01a4208841500e621dc71885d50276517a43bc5d510ee01a2447c07900ea14aca248595132d21de0bb813b081a01e403a8073032214ac2ca888f0b4221dca32871b28624ec2447c8b30d1215044604877882204ec03b8073263e3844457853b1182189c45e86090cde38ca3bec10d21591c6e07980e1003a11fc272936f0e2236dc37047178efa088a2eec1c502464432277c1c903d50f2e0e9910c879311c47fb839ba65a0fa20c7c4e5275e0fa2034c8770baa01e403b818f1eb23d441e58f5700d213bc1e4829b1e86095407080791a7a1034079839b11aa163427288db09723d821e4c0791a7a0f22277c0791a7a038400e80c50793164c1cd406980f201d477f812300ee3d4409d8ecd00821034034802d003a3a0c04d80ff09de1cfc05880b304ea11649138f43230607d4398871b21460f240a18f5b0a060fa2277c07900ea3bfc091813b1d9a010420687570286140ca22867d1eb610747b043cb8baa063c43b807900ea3bfc091813b1d9a01dc7a892010e5e1cc4851873d0212010420680690286140c2778f610bba3d6c1e783cb016652147418f5522de3d0c38b80a1111e11d47af45dd80f200b400e83e908b211fc0598e8289df01e4206802d003a12dc20e83ed1dd9063e43b807900ea13bc0c785dd038a108479045dd90ee17540bf807900ee01d44638fa91e423ee409185dc918f21dc2ea817f020e0104206807900ee01d420e943703d61dd48878757121a480478788c71f49243603c80751f6a3c54463d4450246140c0a1418f831e108443b418f831e13bc43b85d500f201dc03a8fc11f523c8409188c707120e546e8914e918f01e44638f3d00f236a407780292512161c84648c780ea01e4790817f0082231c03a80791e4201dc7d4810701e203bc07091831f120bec14d935b04ea3acc7d880b1069e47547e348c7824647122eed1c524010a7e2c28486831f21dc2ea817f031e13bc36f86d90bba1704083804100f201d414f88c701021cd43bb81eb038a070c77a48c786b60d7407880e112190a7e2d09430853b0d8c441418f89de063c46385d5027606d446386df0dba1b6443b85d5053e3454a1b88db1f9e0e6414e4d1582fe041c02080f101de01e403b80751f523c8479e8f89038a0954861918b07120c2c186837d1f8d231e43b807900ee06b44638eb31d2a50dc68a94611d49345603b80791d2a1b7c36e80f101c20e6446d82fb04aa0a64746418f89de21dc2ea817f027601e403a80731f82063ca1b88b2918f17540d688c710ee05fc0208d15286e01dc03c8fa901e20384015835d06b609cc7d88da705f63ee26d3c17f020e01048a14d15838a041c07880e124ba3b7413a835b121b0bec9138fce918f01e403a8f171e42398ca1b80f100f201d4015835d04e62434789827904fa231a277c8770baa103407980f101de038403c807700ea13bc0e281c3038e072478b8f0f1dea3c647918d1528620e4c1c185a5035a139422c8f669a2b13bc0e2807500f2072479181c31dea3454800807500f2345420680f301c21394a20922489df21dc2ea840d01e60384a3884e509de3cb46d38f6d0b2648927b6c13b1b571b6c0df4da781e6038420684e502fe01e403a806908ea12049128d151b4e028433e866f1b0236ac24d940a9e5b03cc070840d09ca21dc03c85d500ee35947968e9509024892796c07500f201dc787812301e60384272845900823cb2277c40d01e60384a3884e508b221dc2ea817f020e010407880ef00f201dc03a806909de522433e8f671e1e3a547c990f103d21cfc1c4838b0ebe3e8c91088729ecf19f47b394011f9d3d9e0bf8107008203c4077807900ea01a4040872f0e621cdc869873d0f4e43c47318ea510e6433c15782eb0616471c7554f2da1e2475c39f48c78dbe1b7403c922729163dd2277c0f301c21034a3884e510ee17540bf810700823ecc39a877703d20e24020810702fe3ecc397847f08ea04ec078807900ee0074015829d280e223497181ad118e08941398fb709de3e3c13b8f6689df01e49c98f2d09de3db27dbc07900ee01d47c98f151f6a3dd40918fb70e2d501e36f86dd0db20a7c7e7429d81e2038414e4fcf9f9e01e4a03948784aa3dd27d9c6df0dba1b6407880e101023ecc14f948707320a72a43cfcf00f25232a38c8770baa521c3ba948f221e05fc03c807700ea51c4787949182464692a38c17f020e460ca4884d70b1a1c44a38549180f20074015822b1aa1523e2ea813b2596522643b85d502fe041c0208775221e02043b9873d00f21b7436f9489016209d47d9948b244e3f3ca46d40723063dd2913c01d244d522e07880e107320beaa44c07900ee3a54900867d1d49521e2e088770baa05fc08381ea90ef01e403985d510ee3892a42c09f03f21c6aa41c04721e3)))) (q (q (ReplayFast.packedGroup 6 0x3062ac3c0f709c9561635d86faab0719241af904aab0313eca6643c589f610041e2557f89f61a7aabed0a30fd155ee02f81bcaaf3161c4c5557785c20b648ed55758b26262aab9c19b037131962e48390988f311c6325571827e2912ab7c4e91fb943de0b390f6aadb008c01c83e898cb31942be85751875319661e857918c924d62748934aad355a4aad556b8a6e14ec29f8a3eaad314e429e8c2aaacf31d42a08c1aaacb2ebc29a8b84aac715ec2bb8c8697832f045ed556185ba0e325e0c5411781557e5cb853b16fd55762bd857717c9556e5368a450a6a2972454c069115155662ba8c6aaaaf1a9c35586a91775555625684af29e1554e05280a3037955462be85751495553e381934caa9b050c85281eaaa97416c523553f8b2254faaa3c4e72a8d5056a0a86e8a8a704eca295549a9660d94a0a5547a0da145aa50d4a10f35551610b8302aa871f441c8554185020c22a78c70329e154fe0a68518aa7b4edc4f0553b843e2d3aa9cc57d0aea3122a9bc21f04362a1aa9ad5350af215d462a5535990e15f462645f38d8617cc34f5533843e086c546553190d253ba448c713112154bea978bd10af22f92a97c5750afa2f3aa96cc510af2320aa95c21f150954a603183eaaa4f085c5755525993615f462e552380ca018428b552186ca220aa8fc3651fe954766378b4123ae2b5aa8dcc6d0af23112a8ccb950aea2e5aa8bcb3f0aea2d02a8ac21f29fd1ca639486c8aa27087ca88c3652491543e41d91d6aa1b1914425550b843e086c53e50778b2641daa84c5770afe3122627c5770afe313aa83c06507d954162699406988f15dc2bf857b188d540e2bb857b19114bde2c592f6aa0350944f054ff842e2b62a7ec21b151d53ee011900690bf15fc42f4fe78bca1aa47f354f98d621c8aa7bc35f20dd53d610d8a82a9e711ac29454f18d661be2a77c6a90d9153b608c82faa9d7087c18154e990b220e444d54e7823a0beaa72c0691249538e16b82a0a9c3128c2578680a9bf086c4f054dd8c86223aa6dd0170bf953661698680a9af1b0434f54d581523f5c2888513076a052401d54d3a9a2309c2a38a68a9a315042a28a40a99f03dc1c246858d0a1baaa66c6bd0d3d4bf62c783e525f9532e1ac89a2a9931c0ca2254c780d225daa62c06912e524ee034893aa9870b2c0ec8382a983046c04954bf83360d5aa5ec037004a054aa5dc19b037552e626a80faa96f04fc18252b18d424ac2a5ac34d1a9552ce35783650dd152c609d819b037952be8dc8680a95b1c2437c54ab8d821892821c363210e410c1a85045a08a4b7aa54c6bb0c4951c6a388888a94f13f401d54a5a0b21ba2a51c6b70a51528681f8308a93f1ea4181549d89fa1a7aa4dc6b327cd52661af8882827313f409c54978b2e220aa4ac1112329524e012822aa91f1a2c370548d880a3ec2a45c2f30551268e35089a2a9130184154505786ae415c181512fa25e0d42a43c065091552161f0848aa8e321a4843546585ea3c8aa30c84b10ce421a86ec06d21b9517e29a85371861517635b869e92cb01a44b254458d661bf2a20c1fd045550fe8a886e8a86f171c2e78d40a7ff1b049ba525d8202497295cc1df257148d60e49234a1cb042c8724f5b82163d6a3adc1070eb53a8e08593fe9d173a8c745543589f24c1a9edc1db27b550c608882eaa387041c8e1536189264d8299dc1e1267521ee0e9887aa54f0aec9534743855a1d0a392c10b0e4940a608490289ebf028c7af446d8b0a11b2744c6a31d114da624f9368a49f041492745578aea155a868c10f21a1433e08690cea85f126c2225183892e2212440c1d5110121f615c887c90f300fc43c500f8aea403a102c20523053d560328f549e27076c78954078b2650d29c3c713270d46ce0ee91b2a7f30d94832527f823249fa438c11310e121ce0368872a7e30464431485581fe21529e8c609051547fe38491fe8ac7076c2b14e958c263a529e4c70d27154ef632393bca7631c147bf539380a64f22969c3432705412e381904a8f1f0b243c747198c121c62960c4b5059a03ea95fc21f05194ace0fd8248a44316842eb51ff86e64f728ebc2190c8a27828eac2c3049d471601a8021045546d68da800300264d4a8c1c319049945ae0fd824ca29b4ab4952514380260fda878c1090e31409634e8336a02742a40414fcf82fe010495f4fb984ee47fa38cd2d30e313ede25a81e10dee16fa7d9c1f927a13ec635e84f90b6a14a27d4c5b525f53e8e38386fc9f2704742ec4f8f8d8a148c19b4f6d87aa0f4c55b4f6798fa0f5462f4563826e158a7afc0730226404a7adc4210b9e13027acc76102b93d5e0fa82bb047d3d56148916a9ea313cc2b54f3d820a125486a4f2d8be600ea791c7130d013c8630a93ea9e3304dc2b3908c9e2f076418f812f2256423427c93db0d7a14a2761cec304ae521a3adc1cb02f21d6c87f4f1587064acc1be4f13895a15942df4f0f825e447a77fc5f5089a18e277ac58d06ba4c32776c025076a4fba76ec12b06364b02766c35b1d671c241cf4e958d261a3434c907b1bcf0b0c1254de3883611a4025810509220ea49fa87e921da1f7c40283d70a7212ea6dad0ed07ed22ce02c84330121226e32185fa911f1aa42f290250d9121de2f2945d0d911c6e459807900ea14dc460852b0b2a1a222eac60927e1) (q (ReplayFast.packedGroup 6 0x5ba620e80450105550e3c287350102001c120535382f23a8c20b901f02b2005c0029352aa830274857428780ae41a2142d541050a0a1caa15541909621643e8903f2a820e42176c2f305da03eab73c58d1d4d5b962bc8858adc7162475354458d661be41699444adc3018c1f452eda5da1b22979c66325e516be2d793e6adbf0ddc1ba80faadbb4bacb2a56db8b2e4192a45c0b929155b6602c8094adaf017c03181b4adab18ec3c786248913028c0548488ada70294054856eada305ac29796590a595276b18949cad9f059c983869d26415b361b187acad9702ec24356c982260312b04c5872c115b1e3b48730a5970d6c96556c583c20e0ab04d6090ade177c0ed80faaacb128c272555faabe5592b61c4f309ee4232b60c5911fae1442924c3632491595eb2b8c00ad7f1a9c1079100aaff1b14abf51e1828a4782b5ec14d0bb606d42b18512a94b0d8ca528302ad772594034853712d15a0632f96810d015ae632f863aad6f085c8ad56b58b424beab35d66b0bb55ace0a6932cad633744182500d89ae4032497c217125d5abe2bf8f70ad5b09dc1c656ab8b42176ab54c6590c755a9e18196a584ee0d42b51c6490b2a1bb2b50c151037d14660a88518ad3f098c1a8565f84c6597ab4ec363125d5a6e36c81be9f570d8cab04f6b9ed631cc2be8c429ed715ec2bf8c5493573eac4d58f6aac4b589463a857f18ad59be054966ead3315ec56f569786c20d4ab4ac36306a55a4e846812d1cc55a4658a857b16315a3e1078302ad1b01840df568b8af615f45e6568981be03ac17d568781c203c417d4333866643dc1a656858b2a588aafac1a52be9399e27c8e66ad0747ec2b6567781f259dab40c2c1058e18eab3fc21722b159f61608272ab0f038cac3567b85ba0982858c0f5216159e6b1e9342acef039c17d524f8096493ab3ac1d7025e05bab39c6710c7559c60ec908cacdf0ed401d566d88ae12b4295566b8b2a220ab34cad7047231c2b33d10d001e20cab32c2f50551598e32e96618782115a3fdc5910ff5557eaaf85412ca11eb63d68302acbf192431d565d8b2a176ab2dc7c110b6153c1a94dfd9bfa4d2aa79d4f32c115966258840aa6371abc98d565786c22ef2b2ac363071d24be4979560a2e30c0c8b8931aaca7068c2b5565196f62dfc29b8b84ac9f1b0cb18869e96ef0d8c5bb564d8082020ab25c123038a42b2b24c711156b16342f04aa395460d8455a564786d60d427b7c21720ad2a461b583631521387670e8e051ede3d8ab22c4f32c11590e10b825aab5b0d8c5f05503ab5a540ab20c33702661a7ab1fc1e10a5558f607280e3070558ee18d852ea93b1b14a4e56398c7e197c1395637965214dc592563185fa58c2afcc07701e257e28d6c05f235958d61b18fdaac672cbc5ac8535168d588e27c96089c3b588c70e563185fe00eab17c4a709c958b603488d0ac570b441255589ab1228f42a28c12ab1314fc29b8a3ea81701bca054b7786d62ddaab4d5692ab656246395629834a15ba1aac3630dd645441aa562782ce0642b12c57b0afa3112b11c25904a63832a6ac59129a9276e4d689f50a6e276ab10c6c509fa0bfc34f561d8b223f5c01d81490a25586e44387c106a1559eb0e961b2acd41e63629078ac3f030c950543f86c650fc1aa5565aaca2e725e0cbc117922f8429a8bf297832f0429d85371785587661c8c810a6a3282b0dc53b0a6e30b2b0cc36306a138767c88f6f1c39585e18083b6a36b01c48da561580c6054ab09c36b16d949469288304ac23161c0d1856ea64705b4991560f97d6165c5f9560d8f722222b05d08d036958262c38568ac0f0c0c1b19250a9435284a595605aaea262c2c38456ac0708e481856018d8a14baaffc36326b957f65778239193957ee2c6930cabf301d40778383066157de05c81baabeb14042b555f386c24922627cc6b189e51c6a38943cabe344743b855ef81720a92af6c58d1321546e533853d1849313e627951a805b0074016807300f20fbc21b55ebabd614ec29f8a10abd72c942a38a149b7f36fc18155e98a5e4a2c29455e780d223f2af2ca650af22942af1c0e501c60e12af0c21f16c5577e2bb857f171557761628384a5eb0f5497a55db8b564ec2a7ac21f29e9576638685ab1379575e44494b2a55f1c1c95755d58b1a262a635cc6b0aee15e46214c6b98d615fc62652f587a6303226cc7070b1a4bd437c44c789b2131c07d55d38b2a1cb2ae8c5910a25573e38983a0ab9b04ec28955cb8f6621bc83055c98aee2e82ae3c71320760e92ae2c4950572476aae1c13b20a53cb6a1285fc8be317c479655938c8a564aae0c80b0ef156fe2bd8ad4ab7b087c8ad55bb82e20d2a89bc6af10a124d62bd8597126a44dc83255b98b2e2992adbc795097556d638286fcab671c1437d55b18e0a4f72407c80f0a15540ea818c74a9fb087ca7e552b843654aaad7c21f087956b62bd857518d956ae82d8a74ab53164494f83c72855569e10f82dd051156962bd9516ab474fe4a50d05906050a3610f94a1051956861a086ceab3f15ec2ba8c66ab3b15ec2ba8c10ab37418c975d2eb0609566611c860cab2f06240dc559587be54faa5cc023006a054a262c4c52971564e10f8f70a5df07949775591842e2afaaa7c6b32a9d563e58b8219155556360dc81bb2b17016c0a955898a86) (ReplayFast.packedGroup 6 0x29cc505821b0c5229dc2f292b1a84a17fa850c6a114e6282c10d88c10db61b54beb86db0dba1b5435097d521424ac41a4903b0bc2176c1d0836f25c142863518d8b1a96089c8e28065045600e41f7971707d9141e28397bb0d46280410d90a114b644063549100a1431a8c5008629147a150452b90a12f56297abddc53b0a0e5eecbf297e9af5627f2bddc5072fce141443b86292f755f9e36d91328a0f04ec36d86dd0d46296428285070a7614dc5208a69214229d4843886710365f9c2ca85a114c655cc2aa57e78db61a2c36a868f0a5210a42eb57e58d4656248508a46a397472cb8357e38c8a5e82850c6db1d4d21de35488768bf742842fd57e1883e10846d057df855e0902a1bc73d290536bea1b8d3f0b92173c6d757dd88f20fba71cc1052e0e117c71c57db884a362abecc10b2dd15ed601997b4afaf16b42ed57d58db61b54be9c5a9099e175ab5cc68d2d710e0636d86d507015f4635592ecaf9f16ec9f357cd8d421a8cb19821f2f9731e4a2f8c98af8f14ecbe357c9984e517c60a57c78a8231babe2c6a323555f0e07d81db2ef15f0635086a3173a0dac64057bfa8521b6c36a85db0bc216b426557bd843e29cabddc5370a7e29aabdcc16503215ede09d86db0dba554aa14c68b0d1e50a2bdac6db0d46007c054848707dd5ece09f8a76a39b1b6c36e91ccaf630f9c6605521809e548284dc11121355ebe361833aaf5b17bc31d57ab8436456aaccc6b12b315ea689e9642af4f17bc333863aa9c70d847ea838d04c6538abd2c6a306ba4152bd1c2cf27b15e8610f9730af3b1a7c312907b2f395e7e70584191f1148fe011923eaf3b0b3c1928248af035e0498c48b594d228143138a6d116a5e6e10d9730916b29a445a88db0c8a190c50c8a4d0bde199cbbd8ed10e0a4ec4841844903c24cfc8dc904caf33199c8ff549da93a00eabcbc6bd0b7a1bf2bcac36b0d56413c7d69086af2712d425692ccaf2313e4b3052b1a5620d32bc7c5cb03d90b96bac825905c95e36278978b8d8a059c29757898d46160c370543d8b2e50f2aa6c123038a5532bc3c6df05495b2602996c8af0b13c49835783a75e1624bc0c0630a215aa62f796a8a0570a04081902aaeff1e8c173577d88ea016c47552a989ae4aa2bbdc65925995de636e86db0371090e15d824297ff2ffc1b58b748e33127c38c5777838e043c3a849d18d6208e44e857758436085c584577393ce087c48e575980865d62bb8c04301051e963bb87a49bbf06146ef4ddd830a05ec6ee4dd9830a05ec6ec576f88323dd2bb6c2572a855dae127824b064641eabb4c03307d55d9e1ad81baaecb4dd41395763895a15949f15761895a4f8abafc20323cd5d769ba8fde85cb4604172575b8c261a7abacc25901015d5e39a88150a915d5601f8082aea71c542c485e0ae9f0084ba75751813e0274736509b8566426ca18574f806e0faab0bc039006e585a8e4c1c523915d360e2974b239347240ab574b82e6392aba4c7e50e895d1e1ae95d4ae8b1c342f05247821e491aba1c20305920922ba0c05502a55cfe64b8c770a6e328ab9ec013003208ba933c41524cd5cee036806f06295ce622792d8ae6f0b4412757358b063ea2b99c167032d5cc688086831e595cbe084942301095cb624784bcae571654a0b5389a7121baab94c6bd0df216d4b93c4ad08ad5c9634e86970a595c86b908a190a6e2852b91cb4716b214e450f57218a8a14fc5a0571f8b3606843b48826ae3b163c245465da9c2197431c511589b64452b8dc4550ad15c6627e852eab9f0d6417a95ceae2f134c8dc822d280e030c1ae83e1055207f401d571580ca59bab11c5b52c4545c63579170a1e30abc87850418d5e4104832571387560144390518d80d64632b88c61d25315c3e0208125020e0684b638082ae1b12749fa570b89224fd28e8c11b00e607848e85709814e0b2407d5707892e0eb41fb5705824a070c0d0420b84e6082c31c56ff8b9207248e151278082449aaa3c1d302bd54861d484111ea314241eb4f01a9064b3c4394ed18cb618ea763c5831ea137561b9834893eb071cb7f49db8212021249fc10710e6010480949338e6a020a494c0751baa24a476881791d8d24a60ba817f1e01229635b88db1266151429b9547114a1af449448a5927e416c452492991b624cc2a285370d8a4d2c2ca89db2a4224a482d88a093b7276c82d88c49267551c46d807500e65c14b8385c903ca230435e819113ea04ec362893327f2416682c8304ae0f551cb8286bd13ea4d2c2ca86c51266504e9fc94132ca95c1635b8956ae07127c0fa90eaae0310e431c48b7a9ba22dab7fc10703d2444404156fd833644a2b7dc591206d5bbe2c78510aa8f03cc35e80ef269616fc1ad868b0b0e4bfa4ebc6bd00f201d427c85b50a65272ea59960d206125a68388723109615ccaa348db91b6272c4eb80690c5a25a24e8c3610621272e4e596ef13a25be635496f78d925bd643396f3a0e250b2b78c20f04c60a82b77c0690c5225a233ac6d90cea0aa2b76c6212c553a8e2488ea2a8630acca1845dd82e61772978c59125e13d7e0f08f5eadd71c344de520d82024832a22c70328895ad62c096b4abeb161cafa55a18d721c34ad04eed87823bb28d2c177234950e60379438a1b301b486c505f8386417aa2dc06d28b543ae30490eb0ba9))) (q (ReplayFast.packedGroup 6 0x5c466490d10b96201c277c77709dd600685f97fc8f2b1e5425e57ffa7024df415357fd8d420d3465e539f807200949cf52cfa59e0572be2c05f2f895fee15c8652aff342b4a2d97f7802e0fdabfad1d52fe75d0cb544481822e1204b1757f18b7e549c07d57eb973e0d845f157e7aa162ababeac64316455f060f296dcaf770464bdbc05901255d5e08c8096ad0711dc2ad9760acd3008c01c83eca9af13c4a6b55378b1a44ca931c0a3014e498aa93c0ed01d202a40529682a55f16349575515a5ae06d26ded0ed2e0d36ee89e83029b7336eca8a8db904ee36f2a8ac27904fa380aa2cc76d0341492e07580e9004e0df2900c0a9014e18fa70bd0ed07f138063f897769b7736ec70082811c2d0c1ea2c8306a36700e401b8300a2bf1b44bcd51458b6a485281ec6db0daa178242ad15f10a9368e22486389ae7451429649f58062029c00f80a3273e009a201c4030a5d249e321973091b3042c0848d8490ef07d418148179aaa19f46a445078a4610da237c06524960fb20f8c8d90a12141c09d8817032206640b886db0dba1a84351814108de0d1c4938877071206fcbbc9201236607c497180b9017e27d42918d7307660fba6b9cd4f1b4634ec660829b045607246bf81fb2186095c6b149f580ea1a2c36e86d50d1e14a44fa8d4f1a7633046ce916f053608ac0838d73074235fc0fd8419055a49ac6b1903d1b4927d61c486dd0d460fbc1f38039081a08ac4fa83951e2e0a820f8c6a3044e32d46978d4f020e46b402f8d552412173c6a881f10eee3a8a8d9c1912ef2075c09786dd0db606fc49386a103320d1c03a868b0daa1a3c8d983a12a2a549c294903b0b664232a93c5232a4d545636d868b0d1e0bb484685b30ad212ac29451b3841e075c350834700ea1a2c36e86d50d1e0e548d985292a4e0a84a8a93492255549e9ed85371b5e10a4be655158dba522c99f82a0a7b754dca938b54a3670e541af820f03ae04bc493807502aa1a3434886dd0d421a8c2ca852327b63c5c15083872366039415582d3041a545402f937b00760f648209566aa2b34ec6b18da519823674083841904aa1c62900c12f0db61b542ed96690b4259c2237c5070276205cb13443b8c8611bc21d860290ef236428388170d4204ec0cc8347071205040c881710db61b7436a86a310ee0e84a8a96692abe2a6c5d5840d240159a636a86dd0d420d1c1d08165124e01d436d85db0b5240eaa8ac6db0dba1a8429a853715422ed4900c1bf043627d414d822693eb32d469789f51a9921de09d86a106be21dc29b8aa1176a5de410d819b220d21de09d81990322249c36d86d510ee17842ed85232fce5eda81ec2570e3121de28286a10d46557c5d58baf10ee18a45d648d98a0e04ec40b819100ea066436d868b0dba1a84351868f2eae236481e920102ce0d1c4938b9d02c6059429485952a2a0d7c44197bb173d54563518a971732086c3508b9d0d161b7436a83a12a2a1becbd58b9ea403141c09d881703220664bab88d9207a4804347868b0a52165435086a315ba31e410d816502c60c2c493834700ea055436d86dd2cd20d7c8208c812f774f6cacb56698d1e1a2c29485950d421a8c18586dd0daa0e84a8a86fb19025f048205515896a0b1c17691d3044e35549cac5cf1a5d4806283813b102e064418586a103320d1c0aa86ab0d92219c43290710f6a0c4c1af83032b9e428690086a321422a0a900c6a32a2940f603a81550d1a1a2c36e86d50d421a8c347899b18e631bc0b281670a520d1c5cb86ab272a0c5418982312cd20d7ca5583a1096a0bb4bf18b4091b35d5c283813b102e064403a8155033205c436e86d50d421a8c1f997bb02ca059c1a3892711b231cc6378b970d564804204939506260d7c81e520198e259a42f2860f062a350e395884891b31a843518daf094a5f546598d41085201ac317866f20764ec430e8d431a6a559c69884a1057a0424900859904ae1cbc46c8832afab36bc25286dd0daa1a8435185c90852557c317903b27620e84ab3835f20815eee283813b102e148c0c857b783be01d4346868b0dba1b54350862f25c219f4337862506420b3c1d08346aeaf141c09d881703221b5436d85db03be178403a81990d1a1b7435081670a460d1c49397e70c5e19f433783a129560b3c970547faeae020a862c75f0eea491a40bc507102e1424345868f2f6e10b421990c51b15205e28386db0d161a84351868f102e51fc69b818b0a5e10b49c9862f19a2187469897bb258619f469d8d3f0916106c2348c02af77334410786dd0d4634d4154828104a62a0aa3fd7d5102e5c5c28385cf28fe062cbdd8d90a8ff1a2c347852f085a5eda40bc50702e25facbf88d4b0316341c09185dd0eba1d9485188172fe64e4ca3f8cd2afe7103421a85490b9e3552bf8d7f300ae08ac0fe82270eaa5f5cbf857f380ae08ac0fe82270dba4e4c3b382a4afe3141c0b8840d08665fb40c58d8b1b2236342e784910a924fd4bf7d0bd10215fb6345868f0a5d5fae345868f1a6e34bc0c5822700ae08ac0fe97e58a5e5f5e36e842d27e24e4c15257d58db61b542f097bb886a5ede09d86db0dba4e4c0df50a184362d0a283d0a10a0d5c5e3518c6f04362b5a850c183030204ec36d86dd214206faaadc34d1a6d428681a8cb28a0f141c35097b70d46297428490a12ab6) (q (ReplayFast.packedGroup 6 0x4c1a671c75b19a24a0c33e8ce29a0300942054ce384ea338c68081f119d134060378275038a07c4666867125864fc46808cf9007a0af42348f3c99e349ac9834ce399c633f49688d1899a302d436d868b0d220bdc17a8275066e601466d8d0f25a233d402a8093226610ac2138d910916362c2e78469171921ce0f88cec8eb71d6c14a80b50d161a4417a833710e660123adc75b052a19c4678867d016a1a8417a834d19a221ce43997ec99a305c46578cb9198e027c0878ccf892a4372439c0532fad1d6e3388295016a1a2c3478ccb00a65f9205ac6a105ea02d466782951a7e0d341a3817106161d6c18e831f19a2041c33e867110e63f2c678c2b5057a35e2439c10700d6356c68488731ad235b404f81c5203e5712439cd0910e643fc67781a91a41334669f82f50d420d1c3ad831d06160d340b88ccf052a02d46998d31056a3f2c0858cd08eb70bd43508d3f068e0c2c1a68ccf052a02d403d914b19e206440d48d031a46342c699875b0b9e19f46bb4d03999e01ec35082f51a7e0d3405a8295068e452c67881910352340c69c834f1a39340e667807b0d420bd469f834d016a0a541a3914b19e206440d4830b1a063444694875b0b9e19f46cc4d03999e01ec35082f51a7e0d340c881a91a5a0d3c6814d2d838e333c03d86a105ea34fc1a6819103520d1c1858d2d23861dd43af93629a5b173c1a7867d1a5933c6185817103120c846758cf119ee33bc08382b71f95452e17a86a11a7e0d1c1a6807b0276589a83ec495251d3c066878d271ae21a2c348837d07060c2c19b86e320fa01dc8d7876325e6123441697fb1b2934fe66781610d460bd469f958b1b6307c4c054d3f9a6e041c05a8ccf052a35c40fb81710cfa19c46c88d951b621cbcbb896e9081a105c69f8d8a9b630ae413a911d04d534febe28d8c99a319f469f4ccf816a010c17a8db11e02042c95380830e5e434c96a8cdb199e07c46664ccf8d420d1c185914b0312333c9cf8cd0a5ab36c495392d4a73f07140ae52a79e02042c6d886dd016a010c35082f504ea05c41a6914b01621cfc876910f010a09546af86712ffe18746ca86051b1a12541fe4f018d420bd47808171069a19f46c84f019b6209d47805161894220ca780c879254d36c636e80b5041e0a9c0b086db0d421a8c13a840d0cfa19c431786050842338c6d891611ad201dc30e82032e8636a418584131b420f9c22c84872cde018c67e8d91064234647808d3ea2c303fc021825522c24fca9cdc06507dd4b5613a8878a54f19f4671514b8d420d3466d4ce78d4252d2672c3ab19a9337e14d84bc99bb017c35197dc99ab116cb96829b90061fd422040b585de0bd405a810701fe34bc8a58cd0816b19f405a8671053624ae2108d5485371a34148863a816b02d433e81610d460bbc17a8275053635546d08d3f22960a44032945919c64e7c96a892a853702d40b082f504ea0a6c9cd8cd51a765c4c66e4cd585224e7c35086a305ea09d403283ef08b2335466892a712553356032822b03f600ac148816105ea5164351939f07de116436d86dd0d420bd413a81bb10f2335c66a8ce5100a1e0c66d867124120d1c6738cdf061621f2672d0d1097a339424681db1ae54e6e669939b10f10a6e05a86a30536353c02f97b92fbb0ed4bee57b9816a0a6c6a782951a8e027c17a8d2f273601ac36d86a30d1e354c24797b9010600140208ced0352030c68f856f069e0f9c0e18d4d226660343b7875103420ae42a88d591f6e355ac06c48f2ce55ee624787392ce7202c7ad40b5816a0a543469672a7371a84bdc40b584ea0bd4177867d273601141e381610db61b7424580b519c6334c20e829128b24e7c041873910164344672980d096a5cb467084570aca06eab96c45b2e596036346863a816b058435082f504ea02d4206841d0c5e355414896a8816b011435097131aaa02d439f910f01065ee60b894b4ae2721e4a2cc6a302e205fc9a2980aa73701143508d2f1a7e452c20e8cd1016a1cfc8878083254f05c4aad4d738dba0bdc8dc91bd01464e6a0b0c6a105ea35cc0b08145069905860b092a7020e34da953c029005e51648dc848d1ae604ac687812d1a4e072c04e8161238a352c09080350db61b7417782f51a6e05e495381bb052a35c41c1837d0cc60c2c6ca82b921b151660b08d730256343ca2c81791a6d516607b8d730256343c0968d27039647146a5816100d6048401b8021006a1b6c34782ef254e07846c9856b1a4e027436d86dd0d4606ec14a80c31ae20fbc22b81f71b16363cb89855128b14a9e687868b0d220cd46c482491abe09540fa92a69ae7058403d8029005e1a2c34782f503e2602cbdc81631ae646e2c05c6a1069a33d2947c10b251d60060f88cf482c3008417b82f5300205849f881632fd9602610d8aeeb00f07c4677580383e233ea0b0c1610cfa331abe1c1f11959058617a82f700426004c028161195e0c2c8e28cb502e2048401b86a10d4632ccbe1840d07da18bc33881c502ae33043028ccb0ec6103c84f8cc30c3a32dc15e81f504895f0e17a82f730065f0ac02c6a1068e32f2c01c021028a6002be1ccb3021e0bd417b8021006e00a401786a305de600c3388ccb092a601440184bd08b20fbc660845b198a12b4be15805995a1a3413a873d241a32ac14a863ab00732cc08780213002) (ReplayFast.packedGroup 6 0x19f472a58279c7a071404b8171021e609420d85cf092a394c255846b0d82550471f9667097611649e997910a59599e40288010ebe599ac12c48f0142043c2169005012e024c7279357004a3c8472c98231c8a01bc15e8e4b031638f42e7841b038a400ac11c42d0c3a4ca42055821803e02a406f8e53012610d472a842d1b7a3942c0fc073023203eac0ec1c7056220cac0dc09f056e43ba8e0c2af056a39248e08e46b033095472583211c894cc61db9330b02f01dc66697590102390c01e81fb008a00ec1db8e4eb02b0744c09ce4b064238f26dec415021e36f44028cceb02319c472c575f85560ab415782b31c8e3914baf8e58b01f12d42578e571ca6028472081c921de43b420a9706b01b392412c811105664e04173980b84ee391ac03c3951c955fee24a8e58a3b34764073842d007218742055653893a594c72b51ef80e646bc8de8e4523de391abf6c10b01095f9608884c0a3fb09dc8fe484da5a239140fd8111109a43b4416849f00e25814302938126e2391c16793731c9a074471e824d2faf0c847255605882e1e8624f83fc85d30ab404f932b04ee1e5c87987cd0f421d24bfd836905d153eea7d8092a78f4acc721447785724f1a1e0c6351cb2395c25082c105f60a4414984771c8639140fa97d7057a0f04328884d0f0609141858e4b2c0a0d1abebce451cb20af434c869501ee123425584ad1ca2189472b93e70c120e0c3288e4d109a1b943c18bbb0616091223bd3810cfa395430e8476aeef5d0c2aec31d1c9511de16093810cb2396424a860505f60a4c1e08ccd1ca219ec370855d2eee03dc22b845908ee393c1d4840f07f21fbc876882d100a194406684bcaeef4e0434a8e5100e2196472c84950c0a01dcbeb8f191c9a38fc15f809d0ca21f34bbb8e40afaf46f4980979327cd429e04f90a6af8b0c2cbdcce472f474c4c71f572384a6095c7218db32e434b443aa8e54a5a3182424f81111c82333c20a92d110095c4e08882bd04ae595e20b871890a7094c13b8852aca7125c2488e531caa02a48e853fd838a4ff2ae2c2af00de08bc87e81f303f209d47ef8e46ab1320b4404556b9c7a55a62918e56a96b3c3c72554599c82047c0e3926b1c994ff62918e3ca34f38f49a891a6a7573c5c725530f84b2390a96ac38b1c994b4687683fca58f392c953c18b250710646d94f179c82070c0e481c71c7e395c726967502e2062c2918db31ca2106478b90ed221e4ff278bc51d0a4a33343d18f172f46391278bc5231e2e391c7289675031636cc20c8171250639649148389072a392412b82eaa50721f49b48009258d21f624f860903f2027c15e807500de333487583f904ae09543f790ed0fe23924721909f0e7221f418592a721de4a0c0b892c901063904727803d038607240e38e3f1cae3934052812f0a4a14741ca81ff26760edc01d52a7820e3902941d67524ff38fc0e18e40a3df48b421691ef1ca148b608c921da296025a8f7d2c31c9e046404f82bd00de182424f83a91c82392c93f818b1c9a025c206843507f2380472a51dd804a402a427c2bf092a102c29186051cae1b940ea865526c220ac427514b8316392a885c6090752127c1ff50c5a61e0d4a79ec4251e413c161ae80b9037d3c0638280fb25e647749f34a57aad25624ab585470a82295a77dc5cf0b8e3d22777ca1b1d7b191c5274e5f8c8a190c59e4e5b8c86284a6f8c53f0a8a31ba6d8cbef0a6e2f726ccc36315bd2ffe1b18bf897772ffc1b08bba9b1f2edc1b08bfa9af30d8c1b58b729aef0d8c5ff4afd9aee2bf41b58b209aef0d8c1b08b0e9ae7146c290907a9adb1884b9b4d5b9be205f477d4b7796ee595a69fc36b16e134e65b38d2d96b614dc5a44d2982fa060c0c28ebc9a4f16dc6784d23820e442a68ec493251d3446688827d04ee397a688ce5b04f23c12687cb15163214dc58f4d0bae425c8a681c5270d3d33c62c3965299c71c14bcb4cd18b26120a438d3571dd11d6e3ad8eef08c639523adc46908b6394a177c10b243a5cb20b0c10d21c102d605a816119660bbc0b081f119d50bbe0b082f7245a34da0b0c0b502c21a8435182f705ea0bbc1858347300a01cc3ad80552e82061c04981711a1e10340e288711b22043c2e792470ef2202c8688ccf0982130c6c98d8d091a123c22c8d731b1e32e62db853090e31a2c34791ee8eb70bd435082ef06160d1cc0042ef82c20bd465c8cd10eb619f4177475b8d465d046d842ef9972334417b82ef011e6002177ccb919a21d6c17b82ef05ea064c02a91e324c6338c14a81a910e235c4693834f1b1121c60c981a900aa024c0b8868f10e2093c678842d1a0607847804d039a1e36446c68d711a4e364c6ca810f093a027c15c90ae99e301dc6784ce38dba0bdc43597fe99a302d417a97fd19c6065a65cc75b016a1a2c36e86a10d1e0bd41a6834706420c746688191197e32e4bff861d0a5d32e614a8cb903520d3c6584cd18cfa4a0c3ad82f50d420d1c19081f119d207141a6817119fa43140ae475b816a1d6c65b8d5f2506601a3adc75b19a2338e17a80b52ffa059cc024cd18eb60bdc17a808f1b62062cc00475b8eb65fb2667c4910b9e1054260475b8eb602d436d868b0d221b7435082f519a20d341a381710676338c6578cab013604049d58d03198e19c466582bd199d340e03c868f24da))))) (q (q (q (ReplayFast.packedGroup 6 0x391403781c12196027471f81d703b2469c72651d9861a39328bfc10d1c8143fe0e081dd03b261bc71e500585660baa3a7c1092eb105a60ee81d91c8243fc71e407d8e9e01f46d997d7200901f6c3281690e9e3904083806b03be395c0ee8e4d00fa070407a80810e6e443c3d3917f04925d0c0fd8e471c863ee4c0d8e490942124c72c86771ca945febeb874e82d31d3c07a80ef01d2333402180451c86393c0fd824b04921b0c194816926611d3e03e8e3d22fe39643a78db326c66194c278e408e9f38f4720817b0e9d23562ae8e4c8e9f4014185917f1cb238f407180f523b2394446a86050496008c01c874f0125476607a91d9307f187412553639c7a01f40e080f51b666194720810726c6407c39a8087010210640218e5127d2390a8bfd83f01c6008c8bf986d217d45fe7208db31c7a05e48bf586fa6724432c36d005199a064c18c832330da4ab4c11586d832605c471e852b1ca2401418e986d04064e04c1f860511aa3962c36c1db1c7e61867269819869e391a802d0052297076c0da500581ea09240718023217e47640b2852a80fb038c07a90051c7a606403e98610492008c8a590beb0c34014c095819a00a38f407180f502e261946d990bf00465f5c1245005b03240146d9807d30bf05e4720581981c603d41248023303205c485f9859b0ca36cac0cc0f5049e187407a824f0c2e394407a82490046038c03e80932e86391c04f81c11cb2127c15c840d30c23902802d8190c0a390430b861d1cb239440bd88d5893e038c8028e4f06163904c2c8e55086a2354726985f30d70434c135859893e0ea4087840f30be0fe472687ed03b2078480f93392a8e395ac0cc0e301ea092c127802300720c2c85f809302e21d3abbbc49f1cb11d3e7209005304610d47278e511caa4e7c810970a80fb03d46d9807d26e2093c72198191c7a392c18e977680fb36cc03581c10c0a185c30e8e591ca2127c03e8e3d03ba075c0ef8e4d1c7e395c72082bf0dca0274083874e80fb185c72c861d1ca2127c6d9807d01ea09240fd8e431c9661643138346b0b336cc72582591c920e54bbbd8591c8101f67288e590c0a0704185815d0eca1fc41fe83ff00fa004c00b90d9057e0ae4bbb8e4cb07f03d48f3563f83ba58fa8bfcdb3038207ec721804330d660fc72681dd03b2390471e9339020e45fac1fce410406391c6d981fb30d6390c021810701021cdc3d38fb9307d61ae7218259307d61a6720817b1c7a075c0da586790561fb2c32c1851c81618ec148e48b09f0c2cba18e470572027c07a824903f6390c011824f0382038cc27809323b21034728849f30c35fe408784351ca9613e6d990cd093e613ac2ccdb3020e39340e080f500d6616418592b32e86093c7218e470c3a185c12c8e511cb2392424f981b221e5dc420b9828b0b336cc0838e4d01ea3334c2c8e4304b239243388e59057e617c728861d04964e047238d73013e395c25090dcb0bf070415f849f30bb516c86e809f30b7004c72383ff0c0a4e02c2ccdb3020e03d40fd93e926e2394430286171cb2127c96493331c9d43fe87f8e3eb0af5d647215855ae86027c72358538cee3922c28c30b0491613e30e8e50a4530ae472c82ad1c92185c9145777aeee391ac26c2b1057e392472c811d095246bac25c60523256126ba18e46b08f333c4058764b08b0b0c9be824f3032390ac21c48f08830eac22058418922201487693f491ab0b3c08d8e41038a3ff40498e4f00460ea4125860511aa0572c1fc6711c9160f61698f21096600cc07d484f9cb212540888605055603e4202884f1c7a01b40e8983b1c8a0b247239373105a1942c1dc1d100da0c346f490ef0e3e1e0c00a82449bd3003c0088de8b0730b3c9688e44909f101c42750e785560b0c1628e451c9a07e418682450ec2439ac1bc2a304ee096453f5833871620cc3b883211a4638f2195c1c5038e38f41958e4caad30ab413b82e6a8d3047472a8491092655a47285229823236cc720811d1caa03f407292291c8a51a4c19824ab06b42a48bd546981fa04646d9811d1caa39049148e4501ca60d47289469049560d672081191b66047472a80fd26a551a607e81191b66047472a8e412452391401c8179038a01ac0738ccd081610346b997711cae173c3978735221e434c4128777303605742ce94691c9a0c2c37183892bc560ce6668491092639446b98e56a453027c0bc81c5056a09547e590cd289e0c2c24984951c96393472b8e59072a48a2c18c17102f205bc71e51dd9c8206442e785231cae124c0e4859ca38f0ab413b91c705c945a60e48e40a1d7124c8b4478588523952192c56300f20784258933f01fa0b2c66687851c9204649ad8db31c8605e41928e451f960c2c824d2811c950c96ba193810d860c9430f869e8f0b158c0f08ccd0f0a394c2b28521211a18dc824478580da05ec3a3418f823643ac0c78e510f0a60c43028ffba3ba3fea3c2c785203e0574886830d02524312c18d3f323be390a0c7d0eb02360af4304849f30624dac88583ff1ca6393c1d384a308e201640c758318fda1fbc80f909f221a481e00a8240a1d7103421584311ca2393c1d4849f221643ac3f68015240d60be21a982d8236477c721982b84a6609e33e8e48a45b015c72182531c9248b408c8e4100de016472780251e42396415e98273053) (q (ReplayFast.packedGroup 6 0x38f471f8e4d30f205c4a5a5879808a34762e38d1cb0eb01ac2e38493077a20cc40090e3305a1164298854b01b9615e10382030c750a6e24a84b71ca61d6cc1683ab053521860e490ea8f97125424f849b1caa394472980a910c10db63718e41038a0c2c07e80df1c920b4403e807b02f2047c725831d1c9a61341c5836d0f96185c887937130ad430e0bc81c5000a430ac37c1d1221e01b41de981b1c8e1cbc00788330576391430b9380b0db07440bc984f306a61a61de98658842020ac27c1d100da0ef40018009000a010c0ab8e430eca1d7c9be87f10c0a215c72886211cb2612e24a82bf21dd611e0378e47013e1cbc41998459c9a071c720583d84ae276ac17ce51081a61048684e179c9e39441d4849100e202a420683bd00fa12b43388e591c8260bc0398119303e46bc8de82c51c8a391c7268609038e385cc0d582f896e10da83ec82f0fe2393c83e970b1ca141f620685cf077a41f472b84930392516625d845925ab5c0c298507d9c9e173c21692d51b663964022818520f94b5620685cf077a12dc259807905ae10b430a92991b66047c72781852dd21cd439c8777101660b4054945924d64b540f7582d877a12dc729875b091e12eac15c4b300fa0b1cc0f801f27e150e60508493077a3904039807d02f650e472687471c920464c1e474782f601bc0e482af0e8d5c0e2a5859aaa830b4c720807300fa04641ca9821070a198c07d43f987f2391433e97231c910fe602283a9093e104430283f90fe21ce487680710cfa392408482590566020c721935121920c8472697431e2e606c72353fd820e0614041474ba2d2105c1de849f00e20ae404f91db10661d4480f872f0fe24ff43a586091c8a4df48ea8e430616010c04298451c7a5fdcaa3474b813e0ae424f8071077a1d2a9fec071077a1d443f8984aa7bf0ae41355339a702391295ec11b094e090c7288e4100e601f43aa8e43257a392496198211c9e03ec8d783a908220b1c7228e59305a5c0a95ecffd0eaa046c25382431ca201cc03e8e4f0752104499c8e53015203ec725975f1c82043416b8e4330ee38f40e2939f093e396416882cd1c8a391c151825325794e7ea2d83f6a673090c7288e4f08225d7c720810d0236028424b8e4b30ee38f40e297f8a57b09dc53f42438486009480590ff804a4fc4724975f1c8204341dd8e5301420ecc7278e55090a1d6c24785cf083612ec4af880127fa20ca121d6590486404e30e8e449eb301f415582b32025090e25885231c7a146cb2c86051c8201cc03e8ccd21fe39547ac83bd0c22185480d8e59057a5504c1d82431c7e393491680a5026a024cb2793df2119404ec0f8e488487596430285231c7a07141218e4d077a429caa08e47064a38fa7acd0ff1caa12548094243861a3d6412150ff8a46063c809cf211cb132e684f8fb2831f390471e81c5305e063a602ce3d098705ec720407d898636cc03e840d2026395407197b70836393a261c07d2026108472a4169add2393a03ec07d1c8a404c72a81690926395c0f08e4d03be38f472081db267243fc728848f1ca60ef42e7817b257a1d9440584c308b232e20b4d0131caa070472081691c9a07740ec81e11c7a4ce472b817b221a1d9440590d082d3404c72a83bd02d23014720807d1c8a01bc0e082bb273e38f40ef90eb1cad4e7e03e8e45202639541de91d9857660ea602d0131caa0ef403e8e45013a034c71f81d703b238f4c1d8e4c8ae3604472443bd821e39020b4c60521fe39440b48db3085a390487f8e512026395403e8e4501ee038c205846b004a0ecc1de8e53090a0244050935702e2059471e94391c9a07640f08e3f0ae2395c2a88c0482d3476403e8e45057608f411b8e4d309e61b40b451d98c0a43fc72880f723b24d8e94c8e4ea3b361948098e5500fa391403781c1008a5ba49b1872f0472434c419809d001e38fc0ab81d71c7943fe8ec90131caa43fc71e8e4103be395c2e585d930d210540b28a3ea3b3404c72a90ff1c7a075c71f809d038201f4722806f1c82043c0ee8e4d0576077c72b840d21d543fe72090131caa043cc23817b00fa39149cf90ff23b145761868f56a027390403e8e450cfa3924157810d202636cc21a80e322ba45860b88096a2bb404c6d9843500fa39148ae8e5730de61d404e800f1c7e075c0ec8e3d1c9a4584186982aa2bb45740ef8e3ca2bb076c71f81e11c9a01f4722830d22ba60ae3b0982ab0df1274c378e50b057393403e8e45202636cc3aa8e4330563d5ac3ad0131b6610d403e8e4500de07048ed901f30f261d471e587981c64872c3bc18b012d61d6720807d1c8a458499c81d9287239328b0c1c12219404e8b08e4d03ba07647208e3d2672404cc39d01f02b1404e8b08e4d03c2395cc2781dd1c7a076499c8e41020e404cc398e5130de38fc04e807d1c8a01bc0e0987523b561be25084991cb261bc729587580fa39141579826b0e7458472681d91c7e02740f08e5703ba38f4c27807d1c8a070424e940b304d404e206842f1c9e011480983caa2c34584c13586f87763c828b0d86f1c7a390408381d71c7e02740ef8e5700fa391412b807d1c8a0aec03781c10cde433c72c91610f3d61bec32986eb0e319bc72c586f80fa3914c378257304d61be03e8e450382513c0849826b0db42a4043584f83ba4d429b1d86500fa) (ReplayFast.packedGroup 6 0x56ca608db282b7187c724917f006e05a42058605026623549a8815b203e5db4809461f8672395401b8169081600a403e811d237a5aa219cc03702d2102c30281331c7a23541de861f1cae46846d9865702b64d442108e490ec6407c19c909f0e6a391404180070489468626182428caf04cc46a815b0ec6407c9a8909f08421cd44158d031c89187e1de803702d2102c30284fd026638f446a8121199a074c249871f013a37a471f8e45026a187a0b4c1330cae407c39a91a11b6605a472283391c9210a472a9351105745fcb7497111c9d0ce601a807d06720b0c4154169a34236cc32b901f0e6a1d8c84f840d11aa340c0b48e49019e0ce28d0c6570eca202c206842b084e390472a8e4f0b9e60b483e8e49067260acbfd4169826610a4212935102d23952681c257307a001c11f4657826638f432b8863838a39020adc1331c7a04849a8815a8caf04cc71e812102bd0ce60998e3d00da235409080370cae0b0c16282c11c8a393472381d1013e0ce487783bd1caa10a42058605279e1d863b08fb28caf04cc71e88d5024200dc014802f00fa333407d981f01fa36cc7208179038a055c86c901f013a000c39a8e3f010604d409b865690571f2c72c862104950cbe46a8121006a1c7c0b1c30b049904e617f8138826704bc71f81630266073672c82d3059a6182099c12f1c7e058c0998e49058a39341609818826707347228e4b026204cc01a832123ce09320e6c16301ca00840e682572e4636cc4318e50839b45fc0e6816301f204bc71f809d11aa00dc1978e57094220ac6d988811ca2340c302902f885a102a681ce4100de45fc89a87a7214e391c16590cf1c9922068bf86091c6a5c84721482b839a01bc0978e3f013a235487790ed226a427c4158e510c121756a0185d4905707340978e3f013a23540b180f9026604c401b8ccd0c46195e206901a8c4746ec8c68605008a4d8a197d1c100de45fc0e68163025e38fc04e88d5226a1e9c84f832f1c9a110e8678e40865f0b2c72381f90baa22020e6c12f24fd058e720832f1cb247040978e3f038607341978e59005e00a403e844301f603f43118e4500de027446a9135105a058c32b41cd9a063944221812f1c7e027409888d5006e1814205902f081a4a64214842d1cae393c72a98751b65058e0978e3f0386027446a802f005201f422180fb01fa188c722806f0ea2202c6818e51026200dc37181630c0a102c817840d0852395c8688e5482c7188c722812f1c7e027446a802f005201f422180fb01fa07340b1882b1c99340e1978e59039a00bc014807d088603ec07e86231c8a04bc71f809d11aa182424f8e4103864b74a02432f80fa058c726832f02d60e1a415d1a121b50cbe017802900fa110c07d80fd02c639343118e4500de04bc71f809d026604c446a8ccd0dc61bcc37b869f1cae073c3188e53093215448ed882b0b3d0736017802900fa110c07d80fd02c639343118e4500de04bc71f809d026604c446a8037199a0734728901b081a1094214842d1c9e39546d9804504ae392c724831f072a578c72081c327fa61d43978e5710661bdcbfd41cd82c639343118e45039a49f472c41cd825e04c40998443005e00a403e80fb199a188c7228d0301fa058c726806f1c7e027446a832f0d3e590437b8e57039e1d443fc81cd0c62394ab20c07d070e0c7c725432f8de60cbc1c3527dae46392c93e8e488887110c78bc3bd1caa61ac7204443891a058c72688d50886392c442c31f1e2d110e24686231c8a01bc0978e3f013a235489a8751105a1fe44428e59088612acb204443825e38fc04e88d5091a188c722806f0ea21fe44428e531cb2123404e88d500de1d443fc9135105a110c2a88e570962590672886090ca1110e24680370042111422183ad075611647288e4f084a0faa442c48d096612d42578e511cae394c0e6c5511109058e0b181cd025e38fc0988133199a149434f8633303107360b184c5025e38fc04e88d5039a188c722806f026204cc68187510ff2333472b96411ca615441a78e470c661a7c22283ad0a4e3942b20ce3f0c6a6062681cccd2c82395c24e84991ca2394c3188d02ac8333342918e512c82125c72956418c62149434f48818a463942262c029005e01f407e83bd01f612a472a4163825e38fc3118e45005200bc03e8e5902c603f41de80fb1caa129425384a31ca2395c729855126d6619c44041639cb204bc71f81cd0c463914037809d11aa59048e091db21de20ac8768163098a394488593691c9e1034b6c9282898b04bc71f81cd006e00a4017807d0a46395c372888126c2152c2a88e551ca64a942628530ac831b040998131199a17bc34f51c1826204bc250849f1cae40bc7284623afae470230fc61f0c461a7a8f3cccd0d825d6a8e0c035049123568e082ab006a09248e091e71cb20afc46a51e7a3820aac01a91e6a38339141578e4900fa00bc15591c10576393401480fb056a391c15e8e59006a33347ef863305e658841be51c1805239148e08e55056a391c1578e490576393415e8e59019a0aac090807d199a12d472b9881070e0e0c18582ff1c820e241ca86330b965904197974d1c79620615e866b1cb1470615e8e5900fa12a48e0587f8de618cc34f587d81ae075478b831f1c9961ee40597e4b0f312ac9b198791b6552d60e981cf03aa))) (q (ReplayFast.packedGroup 6 0x4e471f81331c7a235409085651ca602842cf86131cb20b4c72681d12345184e09c8e3f02d2395c2b28e530a960cbc722815b1ca218249b6459f81f205a472b81331c7a048406583bd22fe3954724833902be1d743fa859e865f0cbc09c8e3f026e04d48f3459f827238fc0ad8e510a9615948c18e52865f167c1618e4922fe04cc71e82cf1c9a07441648e47013e0cba2cfc1391c7e04dc01b8021005200bc01a8ccd0492092c309964e898b00a4017807d01fa0ef407d84a71ca905a601a84c51c8a167c167985102d10cb6989912b0e123caa0b4c4c51c8a167c16781331c7a074c0ad8e51027238fc09b813511aa048401a8ccd2a8e1d943f881690e3e027c05080131c8e394c1ff860504a218dc196869e82d300d40b4459f898a391401a859f0cae45fc72482c302d305a4302824a8caf393432b815b1ca204840998e3d0b3e551c3b287f10ebe131472281d3027238fc09a806d11aa00d438f981b0026391c1ff82c90c0a4c84128465782b6394409081331c7a167caa387650fe21d7c2628e4503a601b446a86570e3e606cc2d4657827238fc09b8ccd22fe3924161976b0c0a05a22cfc4c51c8a0c2c099815b0b2a04e471f8137006a4ad412644c5826638f4262830d0dde3932262c59f1c92056c72884c51cb2182432b81331c7a074c46a812102d237a438f46ef9c82167c724815b1ca2131472c86090cae165409c8e3f026638f446a8121004200a4017807d0616392c1ca9313070a391ca78809f0dde03f41de810701f639546d984cd01251bbe0e995bb2159195e0998e3d02420b041628e471c9a0c343b09546898b130c720859f1c920b1c26281331c7a074c46a8121215a1c7c0bc974b06160c346d995411c99167e0998e3d03a62354090917f1c82167c72c84c30bab05ec856459fa2fe04cc71e81d302b6394446a86092e460732261c09f0142391c31a8e52839b4b74b9e83fe827304e42ea8e59026638f404e815b1ca22354014802f00fa0b1c26281cd01f6607c08e8db31c8239540bc8491215d07362ea8e59026638f40e5809d02b6394403688d5091a12bc25487511ca639543f881cc8273175472c81331c7a072c04e815b1ca201b446a8e4922fe195c3a887f1027212bc2548e531caa07361d6841507ed04e6724917f026638f40e588d5013a01b432b8751105e04e472284c31c960c34726830b039a175472c807d28c6395c1c381331c7a175472c81cb006e01f466686e30dde167c2ce854b0aa2394c22b837d0726390437085cb08e6395232bc1331c7a04e472284c3061a393418581cd0baa39640ad8e5100fa1274a318e56898739240e681391c8a056c72881331c7a195c72684c32ca636cc42e8e40898739248bf84c28caf07348bf81391c8a04cc71e887f02b639440998e3d005200bc03e848d092203ec72a811b1b6651e472041cd839a175609c8e45026638f40e5809d02b6394446a8609093e175443d8e4922fe220432b8db3061a24cc726487b8baa056c72881391c8a18240998e3d0582439c72345d582b6394409c8e450c1204cc71e807d10f617548bf81691c920c348248e4c8bab056c728849f0272391430481331c7a072c04e806d11aa44d43a8909f0fe2243472497230ba924360998e3d0272391432b8e4b061a39340ad8e51093e072c46a809d00da44d4416887b0c1201f4486465782b6195c728487b82b6394424f81391c8a18240998e3d0396027446a812106161c7c0b4c15b1ca204cc71e8121005200bc03e80fd077a03ec72a84a70946395c43d8e52827300d40b4813922fe379c7244139833605a409c803502c6130a09cc15b1ca204cc01a849f1cb20b4409c825082d300d40b482cf0f0b157412441699e2e393430b816902b6394472c8657893e130e0998e3d013a072c09088d50e3d05a618597433031056e0998e3d10c604cc71e815b0f0a3914725830d1c9a195c6d984c302d2181418588d500fa24cc80992811c91404e46a917f098605a430286571b66095c8538e47026638f40ad830d1c9a0c2cae29013013a0e24bd15013a2fe5714175801128de1e8a499c2c505963924723917f04ae429a3c2c61d02d1195e0b484050f0a04cc01b80210486024c073902309fa14b2261c1331c7a24cc72684c30cad24ce0b4815b061604cc71e830d2fe6391232bc6571b6612340b4802900fa24cc602d33f2d5124ce216811b048639542498e568f0b04cc6024657826638f43c2985f0cad1e160b4861d0c2a391472c8257092a618a32bc0cf01b205a430281331c7a2354090910d203e550c809461f9c9a4cfc7234339826638f4014802f00fa187a0b4c03702d2102c19c87848c3f49b408e8e4d235e0c347224339806e05a4205840d026638f425b83bd0c3e395c32b8db326a20ce406c81cb1c7e109472796e90e72202c25e845927a61d6a19cc0370266195c6d99351077a38f4090910d0672407c24a87351cb25ba479e8e4e8caf00dc0b4902e8c3f0ef401b8169081610340998e3d00da23540e9849309863904b3390d0867300dc0b4840b081a04cc71e88d502420ce488690ad203e000c499433982664d420b4c1331c7a2354090848d096212ac2528e571ca639540e980a1077a3014856415b826638f446a812102b6123425884ab094a395c7298e5503a602841de871e82b700840b483391caa) (q (ReplayFast.packedGroup 6 0x1f43388e59058649a41218e51002636cc74a874b1cae12b431f42438586004c1958db283db05c40b7418fa0f6092a0b1c09326523402009c1631caa07b471e82431cb2004c728842d0c2a3c84235803921fe394cb768e5728723912009c18f1c925d7c0b18e55077a39040f68e3d092207140bd8415064a004cbfc4243831e3924baf81631caa0ef472081ed1c7a07140368495048639440bd9667199d0c960bd84151101090e0b18e55092a19240c78e492ebe0ef472081ed1c7a07142168e4b048639143a3809f014202747238e531c7e11ac3028de930763934192830b06591d1e21681ed1c7a1d1c8d08e568e8f058c72a83bd092a07b471e806d031e3924baf8e41038a1d4441786491c96090c72285cb28e611643a392d51ca51d1e0c78e4902c639540f68e3d0e8e3902121cccd0c3a608c1029857077e55fc126418f9c826084121818f1cb1090e0b18e551c8201f4c1589331ca236f4729418fa586393c08c8e413042058c72a87e70126458401285cf0836063c72882433046176465c418f82c6395420d8495077a39040f68e3d038a0fcc6de83a9273e063c29547e7a586393c0b18e551c8210b4728982f1b7a395c70b8e52831f394c2568f5882c7609c0b1866f1cb207b421a811b22c2024c0129823031d058ebaf917f0cde396421a81ed1c7a390408d9161257a395c25081c51ca2402c011805928b6393c88583a91c8a0ffc302816330b907b60f68e55086a046c90e41ed9c82032c03e81ed0392070c72b8e3f0a4639446de94551ca507b6720807d03da392408c9821121a24cc3f38e591cae12b48f7490d9c82394c6de890d1ca11f9e2ca81ed1c924b0c72788d5096e1f9c21693f107761764c11841b19732af49168e448fcf124c0f68e492586393c46a83bd1ca2103c1d487e707ed24ce25782c7303d24367298e4103da392408c982483db032c03e8ccd03da3944725842d031661dc0b7809501ce147c18d8025203507b60f68e4f00b210cc725818b012923562e78e4083db0ea42078e4109220ef42e78e4b1c82032c0c5911f1c9a0fdc1c587ed0eee07b2440c1c5273d21fe7288e45055e01c41de848d25a2603c72c487b9cb212bc72984b51cae10541d680a100e20ef424682031c8e0ab48b490ba86570cac259882bb0ae60fa195c7eb00fa49a20aec07d0962057416187eb24d105762588ccd1c92148c6b98e3d26a220ac39790d3049a092c18582cf02ba074472643239c960c8c72482b7013e1fc4083830b06421d8471e8e5521ba0474161807d091a1f2c8d781351cb10c8e15b8263013e1fc4195810700ee01ac06582d7064609647258e43064260cc0fd8e3d091a21ec4408083083e393c032887e9103123403b80cb007a0114727887facde5c4472984971ca121ee1c587350eee348a191c7f106560c2c724917f01961574726838b10f6392c1908323063238f4c0b90c326fd21ee7268e47014a0d3c71f47f182f2604a3f5d1d51c82047472a87859c961d861858321063a38f4c368e4c8e3f03949b88e430e6e1e9c38f8e4d0f0a38f419087608f0b1cbc38f8e4d01ca4dc472187370f4e434c0e8947b0ec31ccc7238fb91c811c7e07293711c8603f403e831d0e66471c72346ef80864ff47204657819605c49a8911f1c95184e12b82af22fe032c03e910f0f06021c68185d582e24d44185816e8b3f45fc26044d19c9e0114210825705de394c39c880b095611ac94c907d1c81131e71e81d1234d0ce624f82b322fe106419c8e47013e131c72297230e31131e20c90c922d639341908e3d26a20744bfc4339856645fc19c93812e463912262c42908d64a94261c3bf0c710db620c841f1ca23ffc727418f831e391219cc4190e324ce2172c2d10c2e49a20b4c3b31e79056e1618784827307249b341339c8236cc09c813330a504e609a807d02720b1c8e94135819600c400f80330152394c24b8e510c2a10a480c4133826601f403b81351c8904e67208db31c9204cc246807d01f604e4722815b1c9a0b941b692e11c8236cc099848d00fa33342df81691c7e0d3c72386331cce0cbe18c8e4a85cb39341c58db3026605e406780db2566390c30b82e50e66602a0b4cccd02d1056e7208db30272056c72241699e26394c24b8e510c4235cc125415b80fa1bdc099855d070d04e6099807d026b2174a3c830b28c63932099c2d105a63914a3c8e4c819701f4666802f005200dc0998e3d02b6394409c8e3f026a04dc065848d093e127424b84911cb2395c7298e550aca115c318869f0de23c4c72084c709a20b4416382d302f639147248e4d257a51e46d940cb9c82032c1978e59098605a472b84c5026638f446a8121038a1752197c1691cae032c26281391c7e056c72881331c7a23540908021005200bc03e832f1c9247c472a8e41038a4d4c6d9981f023212b485f8e5302e20284856432f82b639441978e450c1205a472b80cb098a04cc71e88d52e46218c0e640cb865e39140ad8e51026638f446a859f0196184c72c86093076393416282cb1c92391cb9198391e3639543c487f126d6442c7298ff71c9d032e07c832f1c8a05a472b815b1ca204cc71e812101960ef48bf8e551c920ce416382c102be396472387630c1232e2309c32f1c8a04cc71e88d502420b4c1668e4d1c8e074418687ea8b3f0cbc72281691cae) (ReplayFast.packedGroup 6 0x396401982c11caa0b24723809f059e3934155917f002636cc20682e91c860cbc114832d1ca108a6206849522fe004c6d982290c0a45ac19581fb007a08aa114c2e504510cbe019829905560b2472382c11caa027c1968e5107320cba196c0131b661874196815d1cad0cbe00982c107e610da160c2990592391c1688e59006645fc0098db3058210341748e43065e392c214842f1ca2393c1fc8338865f0b2472382cf1c9a0cbc1de83bf8f3e110a1dec09f22fe004c6d9806b303a3902197c2d11cb2127c2148e5085d3010c12c80850e6e1e9cab442c185320b2416882c11ca21874952846b077e1902160c2990592391c1688e590582127c1678e4d006645fc0098db300d60cbc1748e428733004c6d982591c860cbe0fd93328583004c6d98e4f08260b0414c82c91c8e00cc16b832f22d660dc721432f802636cc14c82c91c8e0b3c726832386463902195d81523190b0614c82c92d510a6603b807d0582395486f8e53053239441608e5500ee01f421c832b1cae129cb848f1e86570b0472a80330cde39648b482b3075a125c050917f002636cc03590ef21da0ffc159917f002636cc03592db0e5e032c03e860526e2390cbac8e410fe260c2177c2ef1c950b0601980131b660a6472884910582181430b8e5905660b9411482591c8621343284229a2fe004c6d98243007a002402188571c861fbc0fd87a7230a08a2172c0131b661cbc85e960485830a64728803305ae004c6d9807d26e2390c021825904861cdc3d3980d049621ec93442999056187403e84b324d100ce0098db31c920a640198e45058618741954033b04e3954724829900f201f41978033092a123c72c8e53058e02a407d40339c92604472480330582391c15a98271caa0ef40098db300d60b941608e4703f2392c724803301b2611416283950ce20bec72c827508ed0cbe1608e47056a004c6d98e4b304e39541de8e49053200cc035848d096212cc72b8e5905ca0bbec3e81d31c790b9604f90b88583004c6d982e51c96095472198271caa0ef4724829900f201ac03e91bd05823d5425884ab09660e547278e571ca639647208e4d083a028415e81c721d50b96c138e55077a392414c8079006601f472582ef237a0b9424684b1095612cc7218e571ca639640fa80a127e60af484f8399045d0bbe72598271caa0ef4724829900f200cc0098db300d601f4723809f056a3c6c3c1909f065e0bbc07d848d096244d472b8399b0fa4f5c71e42ef81520bbc476432f9c8e027c1de80131b6601ac16382c51cb23934c22984a85df184430a864085cb609c72a8e49053201e40098db300fa46f47aa84ab1c9e394c14dc045083a0bba14cc67d0536394401980131b6601f472a83bd082e124414c8e53233243b440282e51c8e029c8d78e450ce212f472c9357057a24347aa82551c850b967288033002636cc72a82991ca646643f7909f09220ef41cc82e51c8a0ad47d9832f0e4a0c2c9d58e3c85cb394401980131b66395414c8e5323321fa43fa829b00fa0b948d78e59014a0ae48c18e3f033a1c921ccc2630532394c7288e55053601f41cc8e451d2a0b9432043998066004c6d991990fd243cc0fc82b50e4a19c472c984527be0b148bc432f8922004c6d983bd00d6392c1ca8e4d308a0c34c0d87831f650a6614d807d015246bc7228e551ca2004c6d986711cb20af448682551c860a6417a922720750a660098db30ce2396472a82bd121a0954721867b199a0cbc3708299044d0cbe0098db3057a243412a8e430582391c3a58e571c96124420b83bd00665a0c72783a9259221f49a842c18582503a14dce510066004c6d98ccd091a0a6c36f83990fce19c433e8e591caa24cc7228e952ffe1d8430d86291972394c2568e570e96391c1e0832f0d3d32e60098db3082e0ef48cc90ed100a5cb425e8e4f08b216441f3493384ea12340098db3057a243412a8e430522391c0fc8476921b004c6d983bd2cad1f9e17a83988ec35d0c84982a68bab1e147204399806619c472c80131b6619f472a8417077a59dc246806b019601f41cc8e45044e390c72583951c8239343b081c72e8660c47239771221e606a1ccc0131b66105c24682bd1c960e547208e4d038e1c9472984ad1cae4344372919d10110a6e6668399053659da1ccc2750066123466686711cb219ec37082930532391c72181f708ed0a6e1cc8e4a8487105cbf64033b05200cc3388e59048639143048e510c0a0a6c2358e530936028403c82bd002636cc03580cb00fa0ef43f382c1237a0bec25882911cae390c12a81f5008645a487790cb0f06175411f48d5b0623902440c4210b8e4a34bf647e78ce239641218e450c123944302829b08d618f23a3c49b083a339214dc40d048639143388e59057a01f403c8429084a39547278747237a0a6c7238e57013e0cb214dc07d00f246f40098db3008a39541de82431c8a125414d80a901f6148c1629351308e020a14dc29b1ca900ce1218e450c0a01f4338867d05e2396472a82bd0c12394403c8033081a1094727874701f602a414dc8d505351d1e25884ab1cae394c050832c80670ef403e87cb002636cc035803308d612c47298e570142601c72686e503aa1d443e68652865b1094727840d002636cca5a9874864b472c042403380f203ec019840a848760a430293811c8e)))) (q (q (ReplayFast.packedGroup 6 0x4d601980191c82047472a80fd002636cc2108185010d00660098db31c9204d472282570032394428f85270a46395c0e6872f1002075472a84930842171c2cf41d5806603f407080df002636cc0658ccd1c820614043975901020db4721803d080e41a20e6ce49026a391415780131b66095c01980fd03aa108472a81cd1c820db43bb81850c0a550a0eac0191ca2148c72b80131b66392409a8e45006603f43098775100a073472a84930b8e13020e6c825003239442918e571c9204d472282af002636cc01980fd00d639040c281c90b9204e40f78e531c960e241c58e4d063e578c371859d094210a472c866708d5006672481351c8a0abc0098db304ae073439790bd218207540f682c1048200641fd41ed8026047c01941d580264a0a0e6c0131b66392409a8e4504ae00cc07e80cb00fa07340b78171258e021a0e6c0131b66392409a8e4504ae00cc07e80e101be032c66686c5039a395c28e84190dde02140438e43008a0c8c0ff93311c9d073615780131b66095c24e9169006603f40098db300d607341608e55082e075209ac0cb00fa04d4beb816e83ab48e40018242826b00cc0728ccd02ce04d4728851f0a4e4f6209ac16702e2392401980fd01ca004c6d981350e5e5d649e3413582ce05c4724803301fa03940098db3217a392c95392b31c860964bac871f0c0a0ff424f86171cb100ce019917f0532394409a822f03aa12c41778e5683ab07b472a82991ca201e40098db3006608a4722825722fe01f40ea8e4d267e391c16486051e364304397865724750b260f68e55053239440098db3006608a4722825722fe0b249a88421010e4a6426842c983da395409a82991ca208a47228033002636cc2918e570842171c30988050b3d0756117829903aa3942117c1ed1caa04d414c8e5100f200cc1148e45055e004c6d9825722fe032c03e82e51c8e029c1648e4f008a1074117918d0e5e1cdc0508011218220943d38e53047e12ac185933f01f63934166830d1cb238f4a18816f06ca4772164c2e51c8e029c0f68e55026a0a647288079006608a472282af002636cc8bf806b00fa0ecc16490ef0142394c255933f01f63934166884f053239440508e5309564a62164c2e51c8e029c0f68e550532394403c803300fa0b24195840b267e03ec72682cd109d0cae0098db300d600cc8bf82291c8a0abc14c8e510956394c12b84b11cae4d9c3cf82eb07120b94723807d0656393419686e326010cb601982291c8a0abc8bf80131b6601ac09a82991ca212ac72980a10ea220bc0f68e5509624d8472b432b806608a472282af22fe004c6d9806b053239442558e5304ae12c472b9367077d0b960f68e55026a0a6472880330452391415780131b66095c8bf806b00fa027c853937321de1814416910f045e393c1d982c927d6102c72c80f92136194c1c4836324463932164c0131b6600cc1148e45081a184a117c045083a5fb20f6c66f053239440f682c90a46511a0f6c2e51ca6028414c8e51094a04d403c80330452391415780131b66095c8bf807d045e429c0f6861e845f00cc1148e45055e45fc1728e530142004c6d981350532394425282570c4618141b641ed826a00cc1148e45055e004c6d9825722fe01ac065807d045e436c003830b061a432c0f68e3c83ab07440ea956a85cb0a6472882e9053239443028405045201f414c8e5100f2437c01982d71cb20b9416a8e4d077602a425281351c8a0abc8bf80cb199a408cc1d8e3d0a3e148c9ba8701007600f41728e4d0532394409a803322fe08a472282af307638f42918e570dca075428f83bb094a004c6d9825700d6333480d832311ea432a191c0cb00fa05c40b7831b1c950b9614c8e51094a01e403e933f08525aa42354135853239441728e55026a0c8c72c849b1ca60ba6214846a85cb0ba472b803304523914157917f002636cc12b82e5098e393414c8e5100f212542478e591ca602a4935432380fa0a647288079091a00cc1148e45055e45fc0098db304ae0b942638c051c9904d61748e57006608a472282af22fe004c6d9825705ca131c72682991ca201e409a926a85d300cc1148e45055e45fc0098db304ae0b942638e4d0532394403c807d0926128424c8e551cb2394c16990de85cb0a6472885231cae124c25098711ca90b268b48e5685831824c384299802636cc20c82991caa00cc1148e45055e004c6d9825722fe1c64c38429987e600cc1148e45055e004c6d9825722fe01f4b89887f082e124472c82991c8e029c16680fb00ea38f4431888d05810a661148e45002636cc0198491082e5c4c72c83f310fe0a6472682d30592218c71e9295014a02a471f8e53075a184c3fb819d08890b261148e45013e12440098db3082e00cc157825722fe0b060359238853308a472281f9013e12440098db3082e00cc157825722fe01ac91c8491002636cc20b8033045239141578257053208fc3c490c10e5e60f400492aa8533074471e803304523914157917f06164eaa114c03322fe004c6d9829905560b441648e591c8e0b0472a84950452394420b82e91c86213417286050ca10b960098db3006645fc14c82c91c8e0b3c72682c11caa08a4728841705d2390c191916a845308a41608e5505320b4472c80f9006645fc0098db32e221874727846b0e8e394a114c29905a2) (q (ReplayFast.packedGroup 6 0x392472a878503a904ce00880db0399004600882291c92004c6d98257026a3912008c011002608a4019811f0266394c72081391ca2006471e8db3045e39140ab872f21a64304270846b0c0a481c0ac4133803238f4009849b093204ca0abce41045e391400c8e3d002636cc0bc82290066047c724815d002204e472880fd0102055c0028e4f1ffe1814c39976c845f057401980e5278e006471e80131b6605e41148e4902ba00cc07e80e500fa5d6439b87a7045e391c7dc91c71c9908be39b87a70e5e1fcc1148e4902ba004409c8e51006603f43998fd30c0a396480290cf07123934af186e30c9d04d61148e490022004c6d98135261d08a6008803301ca01f43e5981082bb004409c8e5101b2006471e803301fa004c6d9830b02ba39141148495091e396472983bb1c8205e479e8e4f306a5ba2114c0191c7a00cc0098db31caa0474720885d1c91057618580d9003238f401980fd002636cc09a8e4302ba395408e8e411c9205e49fd975882bb04e472880131b66124c24a8e571cb218840ae4139803238f40098491093e127472a81339cb204cc72b413583f600cc072824b27d2185cbbb8e508023004409a8e45027207362ae80191c7a00cc07e80e5002636cc12790951c860964724811d0c3a395472093531ca104e600c8e3d002636ccc2f80191c7a218c00881351c8a04e400c8e3d006603f40098db300d6432c002804321b2390c1858236827300cc065807d013e028404e8e471ca638fc1018fdf211a157c7824135803238f40098db330be04d401980fd027239240e68389240604d401980fd002636cc040822f000608a20e6c1350022006471e81cd10c608a2117c019288d08a609c8e49003238f4009940b1b65073600c8e3d006603f40098db3013e02740688e471c7e265c3c34139826a004400c8e3d006603f40098db31c8207143c38e4b06160e5409c809f013a5ee209cc0191c7a00cc72081c501fa004c6d9806b274504d600880191c7a00cc07e80131b6601ac12b82551c92390c725811d072a39547208179038a04e4419872f026a00148564139803238f472081c5002636cc0bc809f013a5f1409c4135806603f400998651b65004600c8e3d006603f407380131b6601ac72681d10022392408e8e551c8205e409a8e45061a3f2c0e68e42826b004472481351c9a07560098db32126390c0218033003238f47208179023a39540e880fd00d65d0c723981b221e61a2008c135002636cc008825904ae08a472181fb1c89004601980fd002636cc03580191c7a39340e8801121de1e0c3af81d51c8a0c341178015279d075609a80131b6607540218e43046f07ec019823581ca09220eac135003238f472681d1002636cc035803301fa0044065807d11aa432a0abc0131b6601140ea4011826a393400c8e3d0066039404f80030022391c0ab8e4303fa08a40ea872f218208bc9598e44845f0c3411f4229806603940098db304ae092472241d5806603f40098db3019601f446a808082af04d400c8e3d1c9a004c6d9825902ae391418688c882af615409ac0191c7a39340e8803301fa03840098db301960c2c09a8e450452027c050800f1c8e394c101822f1c9e5c5472181d51caa04747208e4902f2055c8549758845f08a400780030616006471e81d1006603f40098db3045e392408e8e551c8210740bc937f010508be114800f0616006471e80131b6639041c5914e8453006471e81d1006603f40098db300d620cc3b881d5003238f40e88033002636cc72a811d1c8239241c58d2283ab004c01984b7023e004c2ea8db2826b0c2c00c8e3d1c9a074401980fd01ce004c6d9806b026a513c7e582571c86392408e8e55039b04e441990ef21b21cbc3c18005002a5ba404182451c9e105c30292991ca104e6019811d1caa006471e80fd002636cc04f800f1c8e055c7aa901f1c9e1cd4b7441358026616200cc0131b6639040c281cd1c8a04e400c81350066390407e80131b6601ac725831f1c9a071c15d8833013e07547234019806651a400c41d5839a39140098db303aa095472180330032390408e8e5501fa039403e8f551c9e5ba433887391cb2202c3e58f5a83ab07541c481cd1c8a04d4860813906164274723882500660064720811d1caa03f40098db326b6390c7e58f5728d2035c15e8e4d1cb258f437b86e31cae07b62e5859c83ab07347228135218204e4185909d1c8e059c01980191c82047472a80131b6627ec179967d03e608fc06b90e4839b5f5c09cc0190066004c6d981391c8a1fac36081cc827300cc00c8e4103aa39442918e570392047472a84930b9e004c6d984211f2604d407e806b027208a42028abd16fe25ac0f6422995da2eb414581ed846a20ca09cc0330032390408e8e5503aa39442e785231f26395c09a80fd002636cc035860530f2394c09c8237047a2a6a0eac135217a00cc00c811d1caa004c6d9841726d260420e6c135217a00cc00c811d1caa03940098db3199a1fac30293d90a3e3944a349192826b00cc0098db3003204d472287eb0d821cbc720811d1caa03f407080df0196333421081850dde5ba47218e4f212607ec1949330826b204439780330032390408e8e5501fa004c6d9813504aa390c7258421030a173c9fe96e90a9200f472785031eaa391c90482b51ca212448da88853089) (ReplayFast.packedGroup 6 0xa1e03982869a87048c8d24d2389f25822688c70b2699340e2c696bc9a031b64b554ce58c8a4afa146c645051933361ac96649973162c9e04c058b8256922f9c2fd0be507f6113822b03fa5e1a5e5c42324852e96030906893e704040f549bf84f243a2081c10328e926ee0ec933e935705ec91a49978d2a40924b8c971083210542088e3092e325c420f841b1c6d25c67e484211c5d25aea088fc092931c342eb493382a205242f84917859e093a486c3b3218d241e8ba82a8920315f447ec643109523b61dc8fe891ab1ee418848c98d62413a44dc35f2b9d16e62dc93e6911b0bd48ba9664910b1e74147487f811a21f605c811e90f70d6c389978890c70d744c544d186b6134242ec64928e10fc61ae83f090af1c542c6835b13e60732427c13b2ae521362f295988fff179432190170ffd20ae2f287fe9027066cb5a42418d4609023fbc71125ed080610092d68fe7223c1e394ef10ce25a443247f184a640aa3f7c6c10a5d1faeb0484531a4e03ea3c8c66725991e1e80086e109020aa2306c6a10d6e5e4434f45d1813e1e422cec59d1a2239721b4d1b325590d9e297812b2bd10c1e53f836715fe04ec47d88ff20da1ebc3d4913b108e1ed43138b2b165a086c2f282390d620c1c12d95990c1e0c5418882b10212192424f81d106be435c825960316610d9e1b3906b16210d9e1b48b3106ce189c53f8b2b165a086c35696072cbe52921c8c6b906821c2c367436986ce04ec1b48a110e061ae447e8a7f0c4e2cb41c88b290b5e2cac10d85e5046e0c241e387af107627843218b2325ca3b4426b837b20ee4cfa1c8ca7f0e061ae4595821b061241c43e884c725ca4bbc58843698e06195a1b3c5e30d7204ec47d88ff120223f43858a7f0d9e189c8358341165a2c4450888f31656086c11b8309078e1ebc3d487b120e220ec4238fd910621f442fe86d10c8617d42fb8b230c1a1dfc09592e500762cc402d86ad08da2c9c1b3900d16510d9e0f290630b2e17441c8836706d21b9c24a94948c1b17dc3e88b2d14fe1a6c2f18dd90f0e0e3c16b835f25ca0cec59882312c561ab430686810dca12dc26b85d116510cd619a8337059e063a3f4cf4d1e1605e4706434f9f1a0d3c7ca47e7859e0942114c5e504510ee627893190a22018c1f5803707720ecc294852f03be06240b78edd1d111f2e1e393048f3f417418847898d5645023c3c78b0fa2096c1c6823128411e163c5825c8f07086c7b847618b6a50d23a5c5b50e8f13e49844725909643ec3e885c9071d1c7e02583d72e9202ca38cc21f0f551bbe2f18683120e18ea09ac1350d325ce2352d041110e222c83887c10fae0c14b2a93cb2d29195e1a0938a8c4740ec38980ca8c3f481431f461b896a0b4c37b861f03c2188c32b835b037e1a9430d86ef014a571c81d86a3025a0e1c19e97410cde047a380c3d51b7d1bbe30f94190cad1a9616981e10dee187c32b835b037e0e1ca0c80770d223d7419e90788caf0b4c37b96c48ca712449a9464f838a07aa311d7670705187e2c3858d1f6d186e37b81e105a649ac05283832ece24f42c391248c2f06049234613830248c2308c17f2e1d1756b6f8ce325e5169e24d84408abb398478e45278a4e1574566459f80c652f41f6459d8156344478182811e2115c60558279135515769bc8527079e2afa293cf6d26f1134619e839e898f196c8ff40cf8a92204440990bd0eea0fdc06c80cf03d512f624e85c907ee5fbc2a444b3a42e1bf2246c53107fa10da221c1890efe5e5c0b744078dbe1b642ed43ff86c20dac5e543fd8946115a1fdc42924850fe624c85c90b350f0620f83bfadfe44449fe43bd8302491c852923087330494893436d8486124476543398376016c0dc432f894a14aa196d04f1a865662195c70b1fd10ca61ac97888647196c186c6bd2b650bce323864316990a9e31f82a7095e4f92177c5a719e10b9601c8273059a3bfa11bc21b046e0c22164c6bb0d6618ba160c44f24f50a6614c82c11bde09547a542c184b2094c6f642999e8237ac12b8f3e8523015c04a424983c2420a122c7111fc109063888970847f197c932422987aa226a112c229044a461a11ec35d037108a635486a70d0632246498c8f15d2086c18187af107617fc1148629184908de9db85fe845f086c574422987a608a42788c6c844b089435386a90cb2324a114c3c707a6245c63642258cc21aa464286a90d562e942d5929306f626ec4df86a509b1080e0ed908c83ab58ac31d41cd8e2a25220aecddf1ab5056e094917682af0d94ab04135889e18fa099d5632ab231ca06dc8a51bf9032e1ad83a080fb1b5cb4d403383b206d200cc10f252d004e02f966e802301f418581351c8a006471e80110066004c8498e4324526122009c0130022032c019407d80260044019807d0197392408f82b330e101f609a8e450022006471e803301b6393403e8e472452390c0fd815a80fb036c72681351c8a04cc00c8e3d002636cc7208179006603f4065807d0406055c71f918b007a010c72182910449036e019811d1caa04d47228133003238f40098db31c8205e400880db01ae03f415f984f1cb20204397986f2885055e7ef908d0b0e3c1209cc191068904d609a8010826700440998e45026b0abc15e85708267390400880db0066037c0098db300fa04cc72682b1309a))) (q (ReplayFast.packedGroup 6 0x22940b8829906921a2400e80292836054c46d80f301de14e44c9885d135a16fc2cb892890bb131c01546898b0e057214cc8a1114a00a400e829902e2506c6e542999142229446d941b13da22bc29b88c0832b094c65b415d80560d6c4509429113e036a070c17902e632b203bc581261900b62c193268057217403a8073005600b496b8f1d116d00b6016885d0d1201dc03a807300f30a646ee818502f637641298dda805b01e4070867d2266431c2c5802c80f3038442e8689032a233403c807700e6236c0f285450a7222dc7ae892d05325a1c33e862d06ba10dc4d3850f2511038607088db10ba0654a0f85450d6e5312078c0b51de90386070819502ba5d1c1a640e190ba1a2446680f101c201d403982fb2bce0b746ee8def02fa3be22cecdb902fa1672496c19502ba00a49a2941d0699217642e8195124b18b4454491983365a5a474d0c10e5e60f2470c49107ed23162a581a0917b0a0c8cf485d832a0d340ae46898d12217447748b780ea01cc6948dd702ee371242ec62d2c591c8e1b096ad1fa91a260ae86c7032a0d321c2c1b926de06d20cac8b702ba0e141a0868911de238447494ef0d521794432872309ce0652344c68911420e140ae834110ba1b1403b8075032a1a7419d835f00f25e344d384f9138215dca1489e3119a036c3828783125e190c48c8ff31319217642e838500f201dc03a94ef10ce206c462852b2f1a1b140ca84f928ae16544ce84e70d3a26d419d85770aa610e445e88d19f6e18e2462c85d0d52231242ec8b702ba0e141a089df13d65bd442e48c5870a1a240ae834100f201cc2f2821b118a40842fe83c70c8610dc26996f71319231641f87b3285922f6a9b86889143431c450485d80f201d484389f10a565e342d5885d134122de314868890bb14dc46d468980d22344496815d070a0d0403c80770d121b0c32c8f808d1301a4a62910112dd0e16034885d124a0e144b9806911a22334034934b0b2a1a242d58977125a568a450c71119722282456c7072b09228626e802c90bb47ac0ae43859ca20572198c6430bca53a20cac07900ea58020aec957070a05740ca89ed118222bc19887bd28d6513445683c7116e22f2198c15d032a27b472588ae832b05741c288cd00ea01cc42e813b0662065438d4331827601dc03a90bf11824d2c2d58595118a220c1af83650662228242ec38502ba01d4039885d032e230242ed34b0b2a01e403a94570a0601cc29b88db0b56065c03c8077005200740a988c51dc23b5c42e88bd0c1251c24f6c07500e6065a4abc07500e605740cb88a882bb01d4039815c870b0e1480495f8927724ec7be4385919a03c4077862d20120e144ab862713da0d94a6349ed80d201dc4b789ed11a13e062f7862492af18b4a7249518d6a1b3a4a6cf7d1ec624ee3048f80919b24ec31489512192255c466894d2201435e03c80770bde199ca5450cfa8761a64984485d80f201dc42e94aaa19318b449d50c78b1244ca861c0632af542fe039807503290b3631c863f059a5d9285dc37b19c517562ea96df06193eb61b0904f1f5a53ba85cc055012542be1ae82a0a1531b5436e83a4a14f1c542ed50a5a02e58ca84fcc8d0b2e326284dc4ab2f2136ae36e8daa9fa31254250849b1fa142561ae82a8a1270df4a568386a11304b4a2a4e758136028473a45618ac212b4b304655a0fa562424a82b30ca93c96abf949c89ff140427f4e618e9a13eca5344ff89fe00ea2aece610aba39942348f24a0fb1254260507b80ae08aa836c05d045541a632192e8a0bb07e415a826aa0935c14b638fd2a05f17dc137863a82c710b4c11861d0072058c072824aa057029c9605025813a466a810c5e5043617fa80cc6a324dd394e7299010a02f14ec29b8b28846b08d4049501389f214b2806c1dd253642c27e5cfcb036940160da81bf0b0e59c27f0d021241d3f4e020810702fe02027e5d3f7034d3f2604f82ad21dd38de71b8fc1a37e5c1a7dcd13d04c13e4e7c98c5b0c8e2d7a7c9c6450c862cea7b6c21b2a7a50b27acc6ad0b2e1baa3cfc79f071d2746b4b920b13a11efe1b087bf2d2d144627885109eaf1af41d98e4308151446288978d2f0a0eccb2c414789e24c64bc6814707661442744d631007617dc7444f55803e5da27a5c3631cb13d06898838e9e7f0d1c0c94f3d895e115a795c6df0db2221cb2e90749e3f572c1824f1d9a5206046e1c17b1b853c6e1c182c529b13c5e16983829e230abc08897d904ae508a781c6df0db212948444e9587065b3a72cc38f2292421a72bc6430f053956136863c9ca75964a2b4c07980e1dd2728c6c7068d393e29896610a5d39360329208980f1d7c9074a4d81fe4e9219ac69b06691a963528c070a7228ea352c5350a7a293215dc3610d4a4fe215bc2bb056e3e32725c8a52835392682c90749c8f083c8a34d8f894211da6bccd791b1d391632d91449c8716ec9a4414f86d641920a3c147029e00ea4f9c1c313e518460e18610888704ac22143c1808a0f02720c1c522f5333e0878cce9c7f1a8ca6b4e3d86b6522a680c58d1a0138de24b94329c2f116cc2149bd8e2a26f2194c713065108962e082249bfb1c149724ded823253ea240c5d3090137a607f97548cdb0bd43364ddf80ee5c226dec6bd2f9d36ce04d97509ae713c4bc14d5b81465ed20d3c1d7034d) (q (ReplayFast.packedGroup 6 0x1a8c19584f11b7a37f418b831f299a263480d9456a09b1e1c593832b09e24bc41a248af8e0a196c4578dfca0770b2c344502b85f241327ebc2191fcd3c063828ecc964f2c9c38287871d9b1a8cb7d4b27964e30c438287871d9a3c043228643165e40ec6064f0198563be46818f011ee11fce2f286a90fe53be638297a4964f3be459387050f0e29047eb8a112056190c51d903b86ba4062815d79b13f93f5ebf18a409def1af49734b279d9a3f5c3c38ef70e0a5e945938c2b1e0315d42be8c2305823032593c7052f4a2c9c36897a0964f1af45888b2903ca15d47808b269def05c47668ef69e0316d4b9a8f010df93f5e76687870e0a5e940b88fd71dee1914597854516513f5e3c385912b864c627e0d593165d22be45786889f63086c5614ef7986253446134df98b7603ea6f5c591037d37666ec8deb02fa3bda6f5cdd91bd537d60be817b1bf237d422d8dfa9f470dcc9258dc89bab032c6ea83a49f03340c8834f7d860a3d7609d92e29e4b0f1c6e74f23843e29fa78ec44f0f213c060cd835f1e813be682d87869dc30d7485541dd83ba14ca766d6e30f0d340e10f8b2e870b164468192f1029a4c7c2f085db00be11fc2b183849d830be42eacdbd0ba93afe9db9020803b007481544ff803a13fa744c01d1e49398600e8e60828f00740a34e51803a3a225d2c01d174924ce00e89328fd700743f549bb803a26ea42bc01d10ad187e00e861e8be300742f84623803a188a11fc01d047d175600e85d49c97007486f4013803a004a722c01d266138be00e8f009bdf0074b274ddd803a5fc26edc01d2399372e00e96c085db00741764dc9803a5b7a6e3c01d25e5348e00e8d229b730074b374c1d803a58724f8c01d2c6127b600e95c693d70074a6a49e3803a46f24efc01d267d275e00e91b8938300748db49b5803a49aa4d6c01d24d9269e00e91f09343007481d40fb803a03ea265c01d099500ee00e803a933b00747eb499386be0c324c6c5f52b0125f61ea8a3a92e72afc4978b2a8f0f1e1c2da9623276211ac7d842c18cb6113c160943b04161a4c4b2c2cb1bf916e600e835b0b0e1c1432d938f0dc21a2c34685b91bfa52b431c96df0aca0be4bbc95f72ece5df434049258c8a5f5226cc01d0d7e3e8c1bd84d88b4b00744be85a509f21af417784d8919b0e3413182d704591e1e3c3892511ae2332496c21b0bca53e4a4f48cd924a1e1c4668c150c4e305c35087051fe62c944b08ab8919b249435087870e0a3fcc4b28973119a24b4274870516222ca43138539165a28444bb865715fd25de2f283610d6253e442887a90f9e1f0ca168303071a0e3c0b0835092e71acc5e28b2b157e25be497896d86be37f24b2c59309ae5d124b0d42d12af4edc8eb492d843e19142bb8f70916f00748b182f50cb624b4791902709b6132423996df116e18e2492c925182a30644ab97e3164924964ab892512c2307c466cb27183a1914466496192ae24942bb90a52b26517c613495792521e1a496c01d271e196c382868b0d1a02d46fe86f91da2197434081e105964642494c01d06ba1c147f980b5277208b4346868b0cb637f432e826d0d02445437c49258f0e23be2c58ea691b717bcb6a48d786b6164c4d148cd843e56747b848c78cae29023c3c8c7119a1acc35087050cb637f4a788689115e532c1ac82f5205e51943c3848125ae471480248cd918e233460189610d661a84382865b1bfa53c40f0868905960df445785af0cae1a922d7c01d0e0a16bc97094ae915f0b2c10588af2eb9233646388cd182230542bc86430cb653c434482630d6637f41af9254919b231c46686b30cb623046fe94f106be1a2413188d707aa190ca28860304362b0246bd3771069233635987050cb637f4a7881e10d120b2c1be8657230e290429c8c268d1349ec3448ed0918f18bc460c01d2762420c0f086610d761c142f7977b2d525e4c29888af08ae4cfca5496d52f3a009417b91e30dba463c34048b78d2637f2457c6952cc2158494244459f821112454c7051c89229660c92f51861228600e84ff2e3600ea44fc71b0d3d21762c18ea68e37007490246898bea5c9a06dc5b5299101d67f7930880e70dcc76640698b6a14b2015c35f06a100a61ee96ee803b036c034942701b601a438d8ec10e36227c42e801d0056036c9698029283a054c34493c9067e500403a80730c56444c4ef813f0436371c0be8ebe8e37227c06d868927921814316871a913f217400e802b01b64b4c014941d02a6372242ec0db00564b4c492471b80d200ac06d833f28111a2646380da853338443048e2e81b7036c344829901b6236c725853711ad1a26450962c88c3190cb72429981b623ba077c71506b60e9206dc0db01de53120aec7132f4903be07780db02ba00ac14c87090d465bec015429980d2036c4bb97ab12d9057629f896481e716544de40ef805603bc38a942906b6163437040ef81de036cb5d40ef9c96036c01580ef13da03cc19e86ab29c903ce9d7813b20e503be45480db9142036c4eb88a1114a506c077815d00ea01cc07989c105321ea43d8903f103220348a989a709d215cc285934b0b2a154c2c9885908c2263214cc30501de01d4039915281e703bc45080db11b601d4039819102760c1429b87b310de435ca7789a081df03bc45088a528361c6c45740ef9142) (ReplayFast.packedGroup 6 0x14dc51951dda7da23cc0df51d3a3aa5cdc340499385ae19c44c9838ca39b093cb9b82cf061945a612b9168a397501c6dc961ea38f0d74a7151c1aa8a2c6a6fcc5bd1bf146febf18b02a37b1e1c60d51bb821e24628dcc3592bed41f6088907c9f5b1aa47d649bf81fe26fa0f6c49303d9468608791a0a33b043c8ce4653820e194a8dbc715156946d62c697449c871af47214c338f0e30ca37ec7070df939d604e8e748fe30abc3f842a7854e18ea196c6b10659432e03590ca99ab123c66a4eed806e3bb2476c6b711d922060858880a35f073cb8f47eb89f21faa1b6c41706d915c616b857087f307241fc439983060e628d3c10d303900660e4801883db07240f651a5855a47f28d1d6c325e146862489266a33b0724bc750f184ae43c28cdd0172c65466632295a681e71b1c0795017ac6e405c2a08b40a32754e4a96519187a60f445244afd9af2191457e4a5f8a76151c52f40678182019a081c09b0205463e63d857b193546365cc857b1755462e5aa857b168522d62a0854711694616a8c857b2b91460eacf8c6ea2ff215c86f8348a2f705342c8823ca2f315ec575501381c6404a565cacb15ae15f456351778db20a82254c4a70952424a8b4c2af2e5d45862de92149aef1f5ca714bbb9aee2eea8a9c34906b636f42ea80e313d9453e38297971b8e0c328a4d509187e15e4633505597de15ec5ee4b85970a4154628514598f614fc53a50c998fe14dc64f4df19be2432289ec59120b61b0420284f106ce4c6289acb930afe2e7a898cc5d0afe31ea5cbd131171a15fc5cb51318afa15ec5c4512797ea15ec5f15125806e13ecaf4511f86b658fc1d0511581ca038c07383870c4519560888654a22715e460f511190ea3f649fc83650b92467a885c117054943fe86f844b8d8e112a87dc7a90f6a40c25cacb950af22e222e6c5c30b9a504a602cc052a2e15dc5a550e9a70243a287cc0bd090d439627e90e48ccb0de433295b0a1d7163438a9036a1af435c629857f18e143a612582c305410e5e576857b15b50e4e1c98396a1cf07842df41d5a7020752872c6c52da13c5e0ec8f16a1c3136c26480fa8dfb1afc1bd85b10df9437e3888384a1b715d42bd8c68a1af15ec2be8c40a19329a429b8a58a1570f6c60e506d89ba4aba82ac57f18dd404e1ad858703463f0619c80c52ecd349e27c8d269f63082c31e41978326065c0a580929f030d6c9fb4acb8af615fc5654f1f81c6039c2df488d86b22232724c37b06f21332681c3db1bdd30b6bc0803a899b133427080fa90ff03ec4eb887e9267164434c89330a253046150906d05492f0e05a90b0970f008405f900487d735cc1f5946a8997132c2f0483d907a12d48ff4073867a01ca2d1c5a308a615a25c2c57d0af630fa5bec37101f524d6202978c923305ccaa640ef92321c4c0798b8506b603bc61589350d46415249acc31183215ec49a8fc092ef19147b8493585ea1e1c61c836b126a08b41f88263041e494a49acc31102730343218fb11ee103be48c871301e61e1c61880ef102624d41c28348902730e45c2836b12ee204c7c04977ab9e3bd434782ef070e0b2cb5c493581e630646118935101e1efc452493581e61e1c61c8c31123216341ad8b8506d604ec0dc819b1f02573cb38912b238a19b2407c57709d2203c182491981e62df4615878718722f245c28c311232306449a8c232156079482d8a44926b0dacb6d8597110e504ca0b95a30f82079c10d90e11fa924661b5857b1232190c3228c0d165e164c1ae80c3126a308c227977b186a25dc27390c9261124d6a5d893492330dac35790bf10ea423c61191050b2a161c48c92fa96fb03cc388878718722f245c28c3106d61abc2c68b8716fa2f0c60c8385148a5e9468190da970f190c5c34bc38afe2e1e3df8c0c96fb59748474a238b125aaa4c3c5a12025224625090fc8f7f1c4426b83ff8b161782077c35b0b1a03bc0e6938721f207840ec88910fee5d9c19c88ea81e70ffc9da80f28e031a8c37040f381e61c04be490df2f561cb629b8ab88e031e1cab340f387fe1c4c079838508970d2442b40f387fe112c380836b01e51c063c38c33183616343898ac50bc2135c607821b0c861c02225c787170e2df45c043ff8f0e0ffc511844b0f7e1cb44c38bc320b615145154987a0b6164498c813b130e28fc72485c92db9261e4c3817b2db91cb6511878707fe112c3df85910d561c449d7813b0bb60c142ca872d0f511efe3c387bf185a1514aa547bfa75e04ec78f444b94461e1c1ff844b21ae5f245e090e51826220c2ca85c90b2e1efc608819b0b0e4bea872c53721bf5eac55e50d78f0e0ffc51190d70895436e8b8817b0f59435e2c687112cd543262ca82ba88971e1c6198c1b0896559a5b4c19b164f0d743c4c0c30b2606ea225c7110b1a1e24321844b181d1e262c687892d5630923c4c5770f11288e3c38b8717022c9c5b48b7f0a8a416c5114b69970e2c9c2c88b690e224ebc09d85db0b2a3922593d6510e221634593864308962de2593c7112d562c9ca3050bf8b2e4862855d4130f7e16540cd8ec6a14b1c54065504d8e2a0e925bed7ab15252dee2bf946090af24f442b89bc81e703cc4414b2796f615dc5be43ff964e0ffc5b44b2786c20d8c5c347878f0e1644382904d164e235c35988eca09b2c9c3c3904d0d66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26463518990870357b41ac90a505420b2c1c08386846708cc4d08e5f2fc65e6c54749a1a76a421c43382332b7a5eac23b8a80846708cc72f8af716c2085c4d095251ee126861198e5f18ba2d8457b8217247a5abc63d42338466421c43390711bea268497a9351235e421c433907110d21c549808acd2dca288c57152f5aa8a11da4d0c9a1276a2d0a4d0c9150d8614fc3898a1b2672268497a4df59bea46bc843886720e248f49a8d54526c14c0610b8dd19ba20c228d7d08710ce41c4aa293009beb4ed487f8ebd1be943fe363862e9a5b164497f4233a76a08ca225c4a1235d08ce9a88233089643fcbf18d2c889708cc843886720e250b4843886720e255146fa42338466112c86f9351a6c62b7c5478af715a60f549a89367a76e50aa9b1c477210e219c98095bd15032a04541857f10954c065668ad90afe4c02119c233247b1c5476650ff976e48f45b04233846643fc2c697e3169214ec8998b30a1ff31ec29d91b709ba30ca119d0ff2d6e421c4339071285a08ca584c3d50c0508ce5848b43167215fc1199460a6c32bac566857d26014d5e9ab8b5c9c0338041fb5357af2a2c22977d35727b6086c29b92ef2b7a2a0a9abc60313c2432484388672b7a02b42848b44a6a71b1cade919aa6a32a3ca758af6a64f57048684207840e18ea97bd15f1709404e9ed830293430be438990132442268411f868d264d3bbe26f808d023d11de23b92f68adb0294054856c9d7b13748db4e5b9dde3af472d4df59bea2d523d5c86727b61eaa910c35b28191c1e26e858124410e163838384a69b1924b80534b8ac218e29a4c6bf1bf9421607c9084a67f3b0c9708e08a6730d6c19e83a4866b1a6419a4a6f8a82151c53753318b225a827e0c58d06b63f02826c33d20994cbe0b38192a6530cf4b99532788a618e2759c3731d654c8627185d8a61f04641544a4d8e2a178242ac85514991b7e36f82a8a47b085c88d522b8e2248f252fca5f183614fc5234d999b322aa262cd3811c391d8e915876288ef190c3228a8084670dac84388650f6a219c3e08fdb1106128435397952c8e0c4413182332d5211dc3238c58a6031a9c843914110ce4bdca86864315014bde544864715994bbe63f8c7b25de2b7a97ad21d25e714c4bbd52efa3ae2d22153c26f054d4b9e543857b150549ee33789709beb14dc5a1455d9bea157278ac5f50cb63c5493d509da13a43d687a905ca5cb11ac9f5863ca5c33b0c70982531c414b7632d87050d0213343174191b03e064237ac6f50dee16ba96ac57d0af62cca813c65b0e0a1af48138322a0772ab429b8aa8a04f1f9c81d86f88f231aac9cb455b8d76199c3c8855b204d4b4610c94da86630f5419852cd8646196c964c37506ee4af626694649eff0474272455b8ab652b2456c7070cce5eb47bf88ad04da4b2226ac4d51f7d25964b287e6914b49a4452520397fe329a8a7c2cf229d1f9e382865b257a37f2128c2510fce480a964c5b106f900b61f1802ca58f0b2c960c63b0c7a17d422b4a2986c228a295fc4510cd618e295ed2710df1090e0218242a56b1bc4b938638a50b08fc31d4e5f9cbe4a12172c71b05ca00ea959c03b08aa187a78ac7052e4e115c1d180f71e294aae16982cb0c7549beb4b92891fa904d61318134915f1c1432d86bd115222ba86dc7050cb622be45786f8990b436c642857718e134fe93783631a7d4a9e2f2884b0da61f443e4872329b546be09491aea52f190c3228b36a51b164c22796cb0fd54a26131819b02694a1662e864716c14a0e1798c48a503190c3228b129dfb134c1ef971c9be719248674de19be606140bd8de09be737cc0be8efc85df0bbc07d4a3d88d6499c01c926c92fb28f44be8a40a4ff03e4a67527d89f65172931c5f505cb0b94931526f97ea0d845d8526d8bea499246ac6af0dd22354444526baf925f1cbe54c3f987e190c3228b32924b24946048647165549a6934926b18f130fe5a18647187d2626bf583632c25240e4c493bd120549ae1e783d318b549a61e883d318853af63228ebca4cf102c9f5846b01f23ec2932d6390c71498e226863ea4ab29dc63e85391939177e22985dea477555c3645239a8d60ecc1f5523583c20e1a209c4131f11486633f85e09dcf043c8ec487190e24864209841d1f8d21c67e28e29082e3f0a3adc75b10e23b9a916d5eb168e14f450f5229a452282c2a08a04a453151c2a18aeea44f064c9f6407d80fa40141d052238b22164c1f3521d8cb2236a90cce2b081e38b24a8c70f12a126462c48990a42f05f478552159c261044708520bad5218ba8c0c63b0c7a02a438d50b3a20612c49f34fbf80c60fb27dec3e712e138961578e2488e711ccab24e27820242ca712c10904ae020617591810101382e7048e0b081e381a0f7c10703dd388e20f8419258a09647c2496b92d6388c7df8e26912b225471384151c49225620c88949c473ef42078e22a20703e488152098f1609824c3c6c502ce261a26cc5ab09b117c699785f11bdd481e35f95b4a40b09648654a2f945e151429f8bda9103124c4404b95abbe2e52901c2d10df547f66e890528d0f0624034c4f90d7a01a2285c6870a1547c69c98e0ca3df219c7bed0711ef947ae1af91f6a3cf08e4645487f899a21fa8cbd26313ae465c07d5183a306567c2bb8c82a3c715fc59b4a2f945e) (q (ReplayFast.packedGroup 6 0x3a562298fb09b97438424548db83f6372a076c21b15f103a6ad080ed01d603a405480a50cae402436b91fb1d29199e33388daa187430c56b857715c1430e2ba95bea1570d74abc4eb386b23aca556caa90af62ab27f2c21f04364b9a2f9c4f10be6051a33cd7810cf1328610f821b13f10f8e1f186788a2b16440a890c30a290f8e0a883e30a290f86650857b190103061f080c108d90dc61ad8371073d307664e857d18bd00b60a8802c8a3315fc19843e5805230741f285189f772f842bd8bf29f4719147d140bd86ba02f491a4fa3843e536a7c5c5f51ca53e0696a91e31681105e7c28f87082e382a77dcefb1f15019e1f280669cc311247d8499782ce1d347308247132d3deeb4c8af09cc72d6c2bd8b488d0f55743434e558cfe121a1ecc26f07b1390e0b397332172064a6fcc7bd0b1e1442153c591029a0d74a9f96b325e20f8c34c899d25ba0a9a6edc0bf2661372eb15937d0d0134e611f92bc95fb4bdc5654669af5a18fc334966094df1a44afd4a238e0a196c9c28dfd0df2078487049658afe2f6a378c69d1d1119e68558dca85930b244b280c306ba164c337867d0cf240bc1f897a5238a08ac0df814b0de12596164844d889a030c1ae83f109ab2f648ba444d816a19ec7f942c989aa134c4b286c70382135c164844c92cb135426986c70382135c164905b14450b2616489652415286634a869925b1135636384d50e22164c50c862f0cb248ac3404a19aa6e13560e084d5143229bc226c44d01e529be26a87bd05c9135626a80f3038228641bf86c7068e089c2a093db1a7e3de226ad595038228641bf86c7068e089c31484d50c8a2bf469c8d0f1ef23eec72a93da94331c149c290b1266e0c8a226c5470a8229bcade8a1887bb0f742268cd09b5f01641f64da7a0e21f044274bd98b260304a4349c18b260304a4246f186ba4d140df468797b215d45ed456d8d4613cc22792fd2e724c240d2871b28761bc416643d98b0e57d42b643c5889a0f642fa83c4851b3c04013828c85df164c1ad8e632ece0514b38428d8b260d6c38486e1073e0e947f68fef058a0ddc14682ef1b4e00d40a292650892376a177c7091fda40e496889c0838307047bd82ee83830bbc0e088b70d0d369eb38943b0dee4c22343c1c10e120bbc2c9835b0dc21b1c7c083a5069236bc925837706ea37e46d38fa30176398c0a286869b4f16ec9e68e43034e369a6fcc35b0e120e942c990391382565c6fc8e431b4d3e060e08daf05f236f47d1428d86ee0a3405d92d11f450a362c9835b051a398a6d7c1c10e120bbc2c9835b0742523c33886fa8d0f1a1c8464da3a2f62e920e0c2ef0382030c2c9976705ea573c895822c8c471c4c7f644d5aaae3f949774339889e02ec7c0846d09aa0a7a172c6c72fc6342a146d767025a5854236908c83830bbc98086c70e263fb40e092ab01965fd49009115044e164c1ad92ff0d220e7c311834903b606e419c81bb0276051405582e5041a098c14691391a7107060e082ef0e263fb490091151d820d6c2c99103252a4bfc3458fef0a59070617787131fda4d3436393010196368c9009115044e164c1ad92ff073e0d240b886230382288c6d7840d27b6355c6978d55264e491a6d1c67708ea18e2311c7131fda480411f8da30c454d3617787131fde4c242c9835b25fe1a2c17785932ece069c29652ab83c24aac1c353018f7e0bba96ec1bf052e18fcb31863aa2f700e4a49484f860a213c1a94a238d8e4d4cab342ef8d8e1c4c177802b25ea4e6417a80cb06ea0ddc2dc88c125b90bbe38986c705de00ac97a91c505ea0ca40659671270e45ec1a442efa5ea0bd4389802b01960d7c17793010c923f6c5115301a38a0d6c17a902f045602fc030807c85df47141ad93bb05ea1c4c2c68ef522ae1a3c346822b111a197401c902f04de02e432f861f05de115a97ac22700554b664b28ed0a5a3371c6d152bf8c8a4b4293ec71306b248d2103c24d2702081a8fcd4910f253956843886f0fae220c2e5838e817b113c2c2952709f24f348fc930903b649f424380bd1bba08fc72a527d8ce63954870429389ae1c4432c96a90d0202d41498244a47b1794a7c52358b0a113c828868f0d1a15a496c943b03b6197c11f90e121f146be45b84d728ca197cae792350fed464632d8b870ba94516a1e934d04d11bf638293848b5f1c4435f86fd0cb64e3c2d750e58f0e303a6f7c5ef1bdd16be33285af0df11a0e32183d50d05422613196189e2b3c5476850279152409a341d1410d064e72815c6990ad53b0607a82cb25093146628864716a937d61e88dbe9483293c52c83cf148125f68c8897c9a5b1a8493e4cd5806e4392383c7110e0d31762fa92be970f1c4c8154a818d3218ea014c4f500512186087886091430eac66a46638cc6188a2d1c35d170d15b62b688a08703076c844402b80561b1c9c785b906460ddc1ba88c11d824b72119c8a9118100ae015823306b2168c1c08a230d4634b2511d62514462a043c18ad29503268456f853715e1288e3218c570a6e31124d0c6432f350e0611995ed0d1a1c541ac82f50cda573c1c0865d04da0dc48cb45a38056168c64d87131d9a24f629b8c7a8b4700ac119835905ea09044d0914485df24f42c685a305dd23f62bf88fc805708cc3368263210e219c3e0802b2b9d26861ac904d0701) (ReplayFast.packedGroup 6 0x27be33280fa853b0a7460282c11f010a7644289ed180a3e04b488e6306c60a742ca8df31fb50a7644289ed053a5a424f6cb470af62d62280c1a50a025ce24d3cb6d0af62dc24b2ca970af62a6a466cb9f0af62ec244dd68b12ca2f421ecc35d05520a8405f83d8910b1a843858885113615cc431489ba81a3012442c6d106ba189c97388851eda462a442cb570af62d12406c6af06d61ba444387c12c8e4a2489444cb980a460c34391852a26540a1bbc3772f2d0a362c9961f134e15a213dcff50da60b5c3d992e328a60fc2076c0ed17fa09ec65484cb051a2ee41b08647204d1e6e36b8f048b031b4c3e48f71041e3fd41a8837185ae098c857428d84f632a435f84cb01da2ff44f7858106be0de41bd835d06e20a344948c1d1ee23fd410782d7232e039c7174647a5c604ec18287a920e244143e888cd06a10dc6265827b195224a41b8458184f64d24654450b8fa241ba1c0c3810375132e57c827b1952328caf083030f5e1e7441d8b630c8a03b45fe919904c63b442f185fc84f703b45fe836309960c0cb0387af0f5241c4131883b1fb21f4413d86ef0bfa328a265c58101da2ff41b1850b06a21f243e087d109960a3464e450b841e142c16b826304ee42bc5b1450b81da2ff41b1838d0fae03b45fe8363071a49243e8820f20e21f0418283510276098c28586d304fe2d8c77083708a17098c107850b1dc21606af08ca28a17317c60e857f1971132e0768bfd06c645548318a7720b631f42bd86d304f6581c1418b6306ba132c1b8c50b18bd09ee0768bfd22aa0b5c131827b16c60d7426582a12d1e317c0768bfd06c61ea43d99071207e44143e8835106a645540cd8371183a1b4c285c64319450dc628596e506e1142e13d828d16c513461b180c309961f4483887c1060a52c41a944cba2aa0b5c3c483f10336391a1b8d6b519210a3614687110cde2ad2146c71101e21a0426e862e81db132c64e80ed19220a3438997a518fa0bd46518371177227bc57c80cb285a0d7c3d48fd92db614d465492cd1869132e14687132f4a328c1b891af15f2317c7b3821b0c8636fa076c28d01da0ca463e40ed851a328c4f7927d18be190c2bf80ec887b2034285428d851a163438a835b16c627bc2658ca311361ebc3ce879b25963fb405580bb19ca10f413191232509132e5b18ca32b5e317c5b18647099631f42bf885889970a341b8917e851b2d8c1468c5f0c8e307480a889a851b32742658b6306e22ee44f78ca30c8a0a3465486af06d642fc8478c910b2a1d1a146c35b0b261c4ca478623051a37f476882cb072a288a265cc9d0aea15ec7f18c9086e31c4c265807319520cf41ad89ef09a20dc41d2835f06de0bd44f682f916c62be410b9545220e1ea40cd8819047e3b347308e951f6231f47e08f6b192210e464e85972539132e38993b524aa132c2c08c908997163485283050f5220649da8c7d14ee27bc2bb84e90a7a26f42d68c350b2a132c2aa836f03362212852c13b2f66520463e4fe390f631f265cd3af18f903b60768f709137551457c479b8b1a328c3cd80c32ece066c57c821b1136441a3cdc71519720d6c38a8ca32bc2498c80c8c7d0b1a1b8461a8fbf07a6089c6a7443da14a0b5c2c6835b037e4b8c0558b6319461914af0828f087a1e6a442d0a50b1a0d6c0dc813b037602ac16b82f515f22d8c10b830919461ebc32288849f7b041c85a4f619f7a1e1a233c6b10d5a2ef2232c041251d09962b2972684271d04232846709320284080920d23b607a410982652aee3f8a6fdc09f24e937de6fb8419082a37ea6fbcf61084237da9bccf5f0c354ddea999372a6eb56e453c537395ea085c5af537183c2277a9b6d6a50e51486690c90a4a6d7164447653698d5e0c44b069064a6c70d94acd536185ba085ca8853538472551416e97a8a6a3083c015534d86d62322448c3632dee3d2c82197e31fb6220c394810d03920ae44485341af3e108420a8e089c075dbc701530f8d92421c987533198720d8c5e4530f8d5230da980c71324414bf61b58b0ca5ef303c1b58b78a5df2acc1b18afaa5c30abc1299466a5bb04ac1db8ba48fe307d43f882532fbd4b660df81bb025a5d0296ad50b2fce085c58d52d18a5e14ac27c8f1ea57b1c3c06552ab88665b626e6c181030a37326edd4ff16851b0605180a9090d0c06180977b0d8227ae01c802513d51b062f792010b221a8c27897811bdd145e1ae8dda86035aa435184f106024ffc0a881490cb25aa4ba185ef24025dec01d83bb29550c0631482c90d4617bc27885910a2e5d3c91f86c106021a7a878c60921e14a5628d901a98a34a5c6285089a1121bba5eccbd904553afe75f942ca1c710143608366a14f429c2a2853f15ad429e5008537140916062d08581214d3d4e28e852503fd375e290851b03fd3716433886510363f648a2449d891e116c87143cba1a642f424e97f70795370e02280832fb2041c7a94d299a52370c0bb81811bad370e6948dc31b892a8e5488aa29eeb388c7ba84111c3d49ce88b9744a4cb4f5422b4097a06a4c3c04b524b81ca49ca7bad2e11ee948ae48b973720951e0607f93410f01019e0a88066a4175ef450f42b580de07e60fc82b50ba1478e40d8552a25730642bf8c0ca22b1a843818ff287bb0f7472845118be61442881c0650075307e6198597183d))) (q (ReplayFast.packedGroup 6 0x108e24e88030fea385a121cf9b075a3d340e481151f2201c40588f9d09260a7c07e82431f1a36d47e4424380be3e6c08a811301623e74211916d1c1a38741218f6288470eb40588f9d09260a7c76542e181623e74249829f01fa13047a6807101623e74249829f100a2004876846d2286006206bcf9f05c2108c7cd80d71d2211b608a846c81af3e7c17084231f36035c706811908db3e4415982ad1f42111e31a8f8c81af108c7cd80d701623e74249829f01fa111c3978739104a202ca2c44479e9a00fc14f93fc884702c47ce8493053e108c4028803221e1fd42238f91022a04647488f4d1c1a00fc9fe444785663e840588f9d02d2385c7cb4423853e02c47ce80fd0976117c74881152fca3e42170c0b11f3a3e7c24982e11d22044c1f08e0d1e9a02c47ce829f01fa061403588051002443c00c800301050f8614f80b11f3a03f426042e185c23d321cbc1691f2d0b867cf81c9013602c47ce8493053e03f41cb883301ba20042a584bb08b2117c1704397853e02c40358e0d085a17644b3429f81623e740738d5f081a108420d84151c1a3e5c7cc811902260ecc0b48f911d223d347d085cf05660f847cf829f0392406c1cb851f00da3c2a1f0c0b11f3a108470681191f2210547cc841b1f2e05a47d082b3092a3d342e781131d22026c07e85231e1601b40bd81c521690a7e0588f9d08363e5c2108e0d00b210547cc83b301be27c47a685cf01ce4a6430c81690232176414f839d1f2a0e8c69f439781623e74249809b01fa51cc06e845908be152c170c5311f350a7e07180e501be27c4849428f883e10647cb812f82d23e62058c0b10cde3e82058c0fd023a046c08b8e911e9a04bc7cb8e0d007e107c9fe828f0e621cf47c880e5137e02c47c6827526b10a762b281a6851f0a7c398412f823a3e44159811b1c1a01ac08b8e91007e026c7a680fd1abe0a3c7cc849f08324ff43978731217a469c419873d1f2a07240e181c51f3e3cbc785829d025e046c06f82e125721b141938f531c890b8609780df0a4a14741fb83a717490a7e39e8f91053b42dc7b1428f88460ecc08e8f910566046c70681171d2200fc04d8f4d1abe061414785231e160a7424d8f9b08e23fdc132854b1e5e4f2ca948ed6853b07141d980fd01be432c3be8e1d0242375c881428f823638347a68185023a3e44159806b022e3a4404d80fd1f3e172425081c9216909c67a68e0d0fd205fc9088ed682af1c0c35994f124e21bea060c8011eb501d61f080750e96055a03ac0c100ea0a74343836104e1055e1f080c102ae111c147918e84e324bc861415780ea0304185829d04ea09c4343950306c21abc0ab96472d2e027c133905f0996087c3d682e12b4645c4a5085c50942153403680dc82af01d434380c1053a1f043e88157218509c606083e100ea0a74227977b051e449c138926f0f8620e48eb8f7a851f113c1b5880d0c92433c31e859504c641948a89646818303041f0829d04ea461416080c1053a23341478363125e2592147c0c100ea269a138cc9f0af631fa060c28f01821d82099c21f1e59030609985732a4e0f8414e827524c6113c280977b0c5e134c060829f0c3e13fc05d82711a4504ce350870b0c4e18b4099846d0f120e5c7bd86ad07c201d455683630da2278427c88352ba64c22236c3e100ea0a74368878120aa11b4aa247818da21e048c78f6d1b7e31fc1e98c368f035a7414e4761851e111ea8180750d0e0a748618339842e5a72147c28f088e0ce2311c21f2a01111e36881332a020f8414e82750582460a19cc3e1053a1b4419c821f088e321407686a10e060c0c236cdbf0f5e0f1c3ce8135a0a211b405581ad026a3392223c29d043e0c0c3d7879d07c201d478e97a70d0e430c131919886730f848c18f1d06710a3e14790c3088e0e5c2da93b0888f1aa436488670f8241c414e828f218601d4556830326da0d7c2da9206851f0f8422c8075053a0a3c3438761145d0a3e10b86d105ba59fca7795450f5e44ec3ce964304c20a241478fb3007e1e021f0c3e1053a2b2c10b829d00ea226c56582dd088e2e5c35c9249125e25b4b124447853a01d444d8acb05ba57ca03ac07515fa111a099c29d04ea3f949ed857b1bb501d6099829d04ea01d43114339992e15ec63b40758e12498c227833900ea3fb47f786390c7e584400e462382660a7413a85732a4e1c4c3118fef24c6113c19c943b2c2208fa3c4d17915b1111e2b9835b0266268c7b587130c463fbcb69943b0cbe19bc9464133988e111c46b8132853b221414e8133088f29dc8c1429d853a111c3c48573116e549c93e428d818611b4280844f287640bc31e86990d361a34349826d2e720a3472282a88f1322144f692e722be462a223c29d1f0215cc4318f6b0f12111c433907126a20c0a3c4c1c117090a76442829d07c1111e6238f6b0d92421c354962521ae1d84a468a56837b06f413194be87c32bf47b5429d910a111c14e83e11f75111e442829d0f12030c1ae857327762be410783f1016a111c53bc6d114ed111e72a84471a4e275a57cc6d12e612a6e16b912e94ef5e6c8614789a0aa1e2453b918306ba15cc268918f0ec237c253bd05514ee46323c4cc790af632621f0c35d0ae6134449483e086af0c143d4910506ba3b84131835703361e2253bc3610c8d13fe27f96290075) (q (ReplayFast.packedGroup 6 0x3e742818019000613c40908f9925e24c144598e0d1d4620542a482878b9e3d32121d20f1e1504862129304822b000c08a81211f2e090c7cd83ab050e490cb178f9f1f32140c00c8411097a3d32143c12104863e6c2068f970756140c00c929f03663a44025846307ae1f743f290bd0e725c1c6f48f9908563832121c115094604843fd89eb08ad0486217811500062f2c7cc850f00c600646af95872496392c7cd922526de3a440f680931c1904560018d5f08b2048401481151f321294772847f07be018c2868e91204640641ae921f01263d8c00c8e0d0cfa3e4470e828110a90456772801908fe11c47488f9b022a090c0c3c1871ff104562388f9b07be3d3422c850300063c2c143814d08320452143c3ad00321e1c25e97071c6e3e7c3f6854b094e16fc80f81db04e3483c79742439c1a07b620c83ad092e3b2c6f441218b1e1b64090401980323d32098c6771f2104be13a8281044e3d8a090cd5f244904564598e0c81af4e646d140b7820a1e54059401982e2000c0c28e0d00323c2c0b991651dad02c6234871e8033061470680030302023c76b400380323a4408a8f9100063e7c7a680b11f3a172c249829f016e61ec3bc40b780323a4409081151f22044c0018f9f1e9a07240588f9d0b96035c07e80e3233a07ac1c581711f2a0c9c138401980063e7c7a681c901623e742e58493053e03f404d812f0976200c40088070e7a1ddc8ce81eb016605c40008049007e00647b18e0d23ea3e4416c80b6825f02c47ce84691f2e04bc0588f9d01ce116422f93e31f3504be2a58f4d01623e740018f9f0926035c07e80e30b9607240988f95025e3c2c2cd882f0ef205ec0f5415988d256dc927413180063e7c0588f9d026246741c58f9102325bfc706413180063e7c0588f9d053e4c9a097c13103920c9c0b7859b02e220bc3bc81ea824302c47ce80031f3e3d342e581151f22044c706829f01fa039c78587e90c9e1dd43b88779221e0f2c4058dc31f3241f47cb92990c2a3e82001c0b11f3a04bc7cb800302b23834bec872f0e6a42f486987772e163e642918f0b02423e540e88f4d0b9e470a0acc003025e3e5c0588f9d01fa044c0ac8e911e9a3e642918f0b0b9e132c3a087770c9d000e0018f4d02b214047cc4159825e108c7cb400382e204bc7cb80d701623e7470681591f3212443f4813125160c9c6f18f9500063a420acc523242d04be0588f9d02b21254248812f1f4105660f682431c1a05640c28f4c8487035c34b869d053e02c47ce80df023201647c88f4d0b9e090c29783b3084e27c4b2c90970c0a1b8c37b86551f41090e0898e9102323e4402c80d70d2e1a7414f80b11f3a037c6af83270262148caf48f99011a061c76b80471c723e6c1da8db9050e08242b882a3212e4abc594415983da035c0588f9d01c638347a681591e160c9c2918f991d461ddc92381c31e5e4f8499a415981623e747a681212ce61d92090cf4d038a035c14f80b11f3a03f47208159241e0c2c0028f2f26760e2409041ed9e9a3e540f68e0d023201641ce81ed1c1a04647c8838b0562071c0018e910136035c14f80b11f3a038c06f85cf048605c40c0817b1dae3c2c29192111f3227c403883a71c01090e04d8e27128a24e477788a283db071c0018e91053e02c47ce803f0b9e03069fe87350eee470a001c29f01623e7407e8113022a38347c88f4d0716071c0908003018104862e7818523524ff206bc0b11f3a035c0908d5f092a12442478fa11f323e6c28d8521278904860908e0d1e9a06140588f9d0b9e4a3c0f68f971e9a048470680d701623e7406f8d5f0082010c76b8f6304863e841cb8f990ca63c2c292851d25b90e5e0f68396848700140048003024238341218e911e9a06140588f9d0b9e04547c880d7053e0acc83e877d100a3c2c876852307ee3e62060c06b234e03020f6c1211c1a090c7488f4d030a02c47ce85cf022a3e4406b829f03da370c39a87390eee202c83e8fa107c203640f7838907163e5437b8f8f2bc5090e7a681211c1a00fc06b829f01623e742e793fd030a1cc439a873d0eee27cc797851f1f2e11b422c845f0485147e0908e0d007e0a7c9fe87310e7a132e058924f1f3904860898e9101623e742658f9708d204847cc8f4d0b9e035c14f80fd249e1d043a28777101612ec06c92470a0305ec27fc5231e15132e0908f9901ae039c6af83b3084e4a52090c1131d223d3406b80b11f3a037c6af84231f2e0164265845908be3e6c1da85612ec209942a58f2f038613fc0d081210252227c2928f0a89ff1dbc4058cce899702c47ce84911e9a0a7c8d08805100643b439e923702263a44236c0fd0165108e7a681131d2202c47ce846930824682170cf2f04875d8c7cd41ed822638347cc829f01fa0114041872f01623e7485e970a81af035c0588f9d1f3e172c7a640d79f3e035c7cc82431d223d3404d807101623e7414f886103da02c47ce8493053e0b8470681191f220ab47c683e1100a43b431a97071f350b860e480b11f3a124c14f80fd01ce0b8440288290976116422f84691f363e5cb8193e285c300fc14f910f27f907b67d08f4d00e20a7c0588f9d05c2434440288010846209432681ec88470a7c87687a085c33d3404d80b11f3a0a7c430424381ae3e647cf82e11f36044c70680b11f3a3e7c21182431f2d) (ReplayFast.packedGroup 6 0x3a4413a937a873710bc004800300ca133c26b815b07ce3d5491f899d0a250a1e7b182811f2219f400b415b88fa1394082c58907cd02de1da839b0a6102c620a815b1f31005e7ce810500123b5c0238019016e3e5c20d8509249e02c439f8017267902de7ce810500123b5c023800307960ecc1438f9b08be123c05980b70e8a1034210880b1c1a12fc02c886b0b8e59647cf428787960ecc7ce80091dae011c00c815b050e3e7c2e38493016e4a3c22c8e0d0a620164213839a850f0f2c0ad8f9d0012000c7a685cf050e383402c842701220f7e291819287973e740048ed7008e3e6420a8491016e117c7cd83b51e9a12440048ed7008e105405b845f1f36116408280190b9e333c403877703d627cc0e48f2f04ca3e7a1e4c0092902017cbee415b881a000c0ad97b70791056e20683b50956002400183cb0a62157c0ad8f9d09ca4ebc1f3415b896e1034004815b263201641f443cb881a000c23897b702b50f2670683c9081a0f2c238815a879714c476383e68793103400184211f3a3fdc23885652d6a58ba109cf0b038a002476b812300da040402380a10032000c2ee8d150eba1d7c80f85c10e7a428c3ba94830286116423185031f2e016421883e92c5e0e9c7cf82130e410efe2ee8f0a85b3002476b812500320efc9188e0d07823e5a0cbc0031c96128c16c8f9113c6065a16cc0091dae04940e1876b0342152c0018e4b058e3e8400c810d03d63fdc7cb80091dae049400c83a9246217243a98f9f217a148c16c8f98858f006416382d31f22473c7ca43c1876a016421883c8877f002476b81c30c2e3e741d481072dfe0e647cf8f970a463fdc7cc854b083218421d4c1c300123b5c0928f0b075238340838d4307321dac7cb81a10a963fda1d4c00903263c2c76b812500323fe47cb9231249a1d4a1ced70d2afa48c21cbc45908be0fa402f8e9085c300640ef83971e150a8ebec91890939061e050848f08b6400a06cc04527f900266af800901b23a44001805b030e036474880090362357c12241879dea0312090cffd1c19036600485c101b23e5c0908e0d1e9a061c7ce8421050f03fc00c8de905c21cd42778f9e830f061c79781ab1e9a048470680d91f2e018c00480a501fe170400c8003050e24347cc84191bd21cc439a873d0eee07acb7f81c71f3e3e5425389bb135a3e344df8f90850f00fc07f8d5f08b202cc80087411f3e1ddcb7f41879e9a0484706803f01fe03647cb8063015600242c685c10032066c4f981bb0eea1dcc36c910f0e7a37a40598459156a10644868f9882b73e742108e0c82433d340c38f9d001203647cb815b000602ac2c685c1003217642f086d9037604847cc8415092209c40478f0a84e3071432782a30ee1048603184270a4604840a68090830f002406c8f9702b6000c2e080190862061c7fc8f0b029a3d3432787750ebe048413841ed9f420acc7c840d981b2056e0808f4c81b3000c0ad8f0b01b207b479780090b82006420f8de90e6a1ddc4f98f4c81b3056c78580090006357c0d58f4d01b23e64208828708d23e740478e0d078240047cf428780960064001812f03db023c70640d99e9a056c785804b0012170400c80d908b202cc3a0877703d6072414340d99e9a012c00485c1003207b4059873b0e821f643bb81eb01b207247cf93d308823e6a0f6c46307523e6a0adc009009600641ce87ed0e8207b40598f9908b2118c7cd85310a960ea479781cb02b50ea629880091abe06ac03b439d8012170400c8777072f193c7a641ed8752104402585c100325c2c1fb97071f3a036424f8f9b1f423d3492e86771f2209e4223412f9bd203fc948400983da00242068019072e3a4421a867d1c1a3e440978878872f07b46af924085b3127c9fa42878a463e7a121c2ab01f507b67ce828703da3e5c7ce8009081a00640018f4d0486109c0478f991e1612440e282a31002333a151d0bd21a60fdc00b910c848738347ce8f4d05463e7c0f68f970012103400c82e11d2206a479781c3248e1dd43af82d904850b860878019007e37a439887350e7a1ddc059934713e6116417042d99c1a0a8c7cf8f9d003206a479781c3248e1ddc2918ea31f310a8e7ce800900060a8c785808f1c1a3d3420693272dfd0a8e7ce8009081a00640e982a31c1a0b64869910d1e9a00141df42a382aa16540f68f970546002216cc40d0216124c2e391b08547109c29541ed9f3a0024206800303da3e7c7a682a31e16023c1e08e0c8547043c24985c705463cbc09489aa854706a40ac8e9083db3d341e38009000607b4785808f0a0d07b60e28f9d0032491c3b9873d249e3a440d48c071e5d04567f0970a801304549d080091f2e0a8c706841f0f0e559c09d81ed17820b64aaf834fa1f60c1216cc1152742295c0018e4283db00247cb82a31c1a107c08a93a114ae4ca4077400985b23e641a78e0d072e11640f68f9d1e9a124420c91a1100a43b488783f700124ff20f6c01908fe11c474881ed1f350e5e16c8f990832045400c80032dc20ed47cd81ed2e0e3a443f681a90eee3d3479796ff03863e7c923962f1f390d3e031800301250b6608a829f80c646aa0cbc2c5069d0486031812d032e054a08ac019022a3e74090829f05b2053451f42d9822a0a1c7ce42a3800642e214fc003083610847cb8e0d00c6024a090c40d022a)))) (q (q (ReplayFast.packedGroup 6 0x3e8400a828f1c1a011c7fe8f96808f002c7d08015051e38347cf80b11f3610447cc80531d22148c109401580163e840678f95038e3e7c0588f9b0142002476b8003002a3834020810727fa099439a82b1056e1ddc7c8801d008e0b840ed8e910b9e3cbc14a8f9d073246b47cb401580163e840678f95026207cc0d082b11f2219f40048ed71f3e002c7d08003019e3e5409881f303420adc00e81db1e5e04940ef8f0b038e00647ce80170b9e0ef474882711f2e00547cc41f39f3e01c47cc806d09fd04c6087810d026106860058fa1019e3e540e380b11f36028441987710032473c92381319f2219dc7ce4047838e006400b91cf0261002e0678f95038e02c47cd80a100123b5c15f800b1f2e068474880470202005c0f9812104cb01ac13241f380123b5c0d08e910202033c7ca82bf038e3e7c0588f9b014207cc706806b083243bc7cc8d4309fd07ce20681a11d22005c0048ed70202002c7cb80cf1f2a0afc0e38f9f01623e6c050800300b202440c985231f3201c43a4873d0eaa0a1c90641a180163e5c7cf80031abe0684206829d1c1a03fc7ce84a7235a11fc0f9429d80be108420c8f9d1f3211fc48641a1819e3e5415f81c701623e6c05080091dae0684706806b0082041c132d09927f906860058f97019e3e5415f8f9f0012000c6af80151f3201c40d08f9d094e46b423f843103e70d7480084e48343071c0588f9b014200649174015884e148c913400b819e3e5415f81c701623e6c05080091dae00641e3850901b2383400a800b00e23e640978e9100a6068422d8f9d263e10ac4b141a181623e6c1d580091dae013c00c83d70fc61d640a1412f88c6495a00ac0b11f3602840678f95038e0afc06c8e0d00123b5c00a80531d22040423194370e91014e2069392802b02c47cd80a1019e3e540e382bf01b2383400a810f02020e6c7ce401581623e6c05081c7057e036470683ab00123b5c284804f003243bc3a492db0eae1f84879877107ae11642318e9100a65b2413a91cf24623e4400a935f27be3e3206cc06b083e041c84c80d8819f3e7c0588f9b00123b5c00181e1019e129c4ef8f8d025e3e5c027850907560684706806b083e041c06c872f0e62443c3ec87df07ae118c74880a3136a3e846fd942f038607142a58f2f034e3c2a0d0c0091dae04bc7cb85091f3e02c47cd8019000606847d08f5f136a3a44052846324ae049479741a1801204bc7cf81e10006033c25389df03424e344d641a181623e6c7c68f9700123b5c0018d5f1f2210d43aa8f6303ee4cac3a187971d221fe42d38459016e1392097c0cf02423e7c0f08003019e129c4ef8f8d01623e6c05080091dae0064083812f08320a3c7cc8fa10a460ae4b258f0a825f002476b80411f3e078400180cf094e277c7c693fd0e621cf40978e91137e065e33e8f90825f1cbc88e910f020e01ac0f08003094e277c7c6835f014626d44d68fa11f2237ec99581c3220d033e0048ed700323e742e780cf08ca3832067c0171d223e742e7810f1f3e02c47cd80091dae03fc0978f99019e3e5c22d81f3032d033e21980ce832f116ca9040cf802e033a097c003014626d47d081e101623e6c25880fb05560b147c8907d101222844168f970ca20ecc213926081ff0024206841527da0f7c7cc40cfa7263a4205bcef52d9102c600480ff1d2204bc029819701623e5c23c8427016d02c60cb83bb095602c479780cf1f3e073c0048ed7024a03fc748801924621d4c88481a10a96115c23a8f9d077a3d320cbc0cf1f3e3e640048ed701623cbc09280ff1d2200641ce83c91f2d04be0678f9f0872383409781071e99033e0678f971e9a002476b80b11e5e049400c92310eae070c1de8f9d032e077c1d440cf81fe0f2474840b1819e3e7407f8e9101623e7c256856527ca3e5c0048ed70a12013c1328f0b1e9a173c8dd426581620a747cf41f38fc220148d040b1819e3e7400c85c71e9a072408781eb0ef2202c0f98f97016243420f9c10f0b8e00640e481eb0ef2202c20d90d0819f0b642b380ff1d22099467880031c960b6407f8e9104ca3e7c23a80a9087257d47a681c9019e07cc7068107025d07ce15580532d9200ec13a826d03e640bc7c6826b2be20b1a067c5c900123b5c00c83a7076a0eec7cb8f990a12104406742d981fe3a441328f9f08ea128c0048ed700324f9429884571f2e3e641d38f4d0a12104425e426588ea15940ed8265006e423207fc0091dae00640238f4d020203fc00b8f9f09460b6479785651fee3e5c284829d1e16048c48c92570b82116478986bd1c9d0b667a680ff1f3e002476b8017024a070c1d481df032e1d5c30982d91f2e1dcc7fb87691189065e3ba819681ff10e407f80091dae011c00c80031abe04040e485c924be005c0f5845907821dd47cb90ed2e1a3e6421583e081ff383407f812e87c312ac29884e51a0201da1cdd2331d2104be7cd80091dae38340208019025e34747ce412f80123b5c70680410032000c251839b025e139420680830e5e42f421780031f2e5c341fd8f98825f002476b80410032116423a84711d223e5c20f812e873738341cd85c100123b5c02080191f2e107c284947e8797002476b80410032128c2528f9b26aa3e621cdce0d07363d8c00c80030cfa135c3378f911c3a3e8408482b30e9e1cdc3d3872705ce) (q (ReplayFast.packedGroup 6 0x91e0a38ac30056083c18187b310de456c88d86c9158a2a4c35497991581051e1cb8247028e2af4149862e848f2b0c53f95bd01b1051e2e08ac30732163c55e88d30f0e036456282c90a8a27f436284f1260e37e40a381670b2a0bf4123949906750e66561872d15790e5e3c38ac486732844515833913f90cfe02188e925c103661cb839f01b22e041cc8bc506b60cfc1d48303207e4e1caba892510b10e661cf80d917022afc3858c3306c624bc59597472f4a309c60a8539118d0366619836b01b22f141df87a90606083c1cc87b70f820d44131866d07550e661cc8c32877f0c2c3da83c087330efc1cf40d9873e03646198887111641c43e087d706063f548aa820f0e460e6206ccc3327f21654b758c2701b2307a1e0c39f18662e041dfcabf269a189c61743a9841e0cfc55f8627042e2cac17a8ccd0cda4e4c62c439f986630c48ad820f073e2f141d483abab222caa1d4c2f507e200aa1cfcc3318621a9c364886f0fae219c3e0915b041e0d8c821915526da0e6613182d7073d0e5e6198397178a0d8c1cc8c310d4e456c8218729041e098c16b8277073f42bc595439998660e5c5e2836312e630cc1cb8bc506c6191c1ae8c092af2444a1cbc573072e0d644c58397073230c21cbcc3316560e5c1cec7130ae61a8481b439ba9664fe47b890310942072471a439998661a9c364915b2272219c107813b0f8203040154397986256448ad4393975a327c1b28bf085c357f45d742db86be232216cc33f1d650b1e1bd89d6857f37f4a7b8a22856f4c1402742b180ea5182155c4f107c50a8e78291b90276066c862429da3662632148cfb906050a3e10b8fb92a890a1e10d82dd0e3248220e6c70b1fe500b614381cd06b624441cf870920b600b40ef93b2805b24cc2c886a30b7e4c14278931921c600b4681428792221644351930509e24c6482d874d21c6018c0a4816d1dba17c2138c6a30b060e4a132c57d2b25090e10d8ae6847b29cc109c21b141507ce480886683db14acb928615229907a6356941483af59dc32e41bd96ce0d8c58f41a18d8a0cca0cbd77514f6087c54e4193a9fa2bdc10b8b6082874ddc6a5400b9942002a098c029185904beb6492d8824b4fb496c412189d23712087c6652176438207fc2390005036631384f90d6e18b4a7940cd8f8203062c9835d018606f4770404f98de03340608c130c4e31c4385804f16821a8403a87ff1fe630f204bc291012d033e39991d50541033631680c195ae31bc63980b10592268461e40b198e602c45ed80c10c9258d432d8c74818b1aa444840c198e602c45ed80c118ea31bc06282632f4e31c435496f715ad031663980b117b6030463a8c6f0d7e266c0628643187a1994ad88a2306be2a6a062cc7318de5e6c56b40c198de3d2c1b1888303923f6c843886f0fae0e344ca804f09422664159810d2dea43f2058cc73009e2d0405b8c75210e02c443340b786e6573a058d0710e26013c5a08303041e5c5c7f9802a809f09d40278ad72a8a1ebc41d86272a3a31c2027cc732fc631ba023c6272455006655e80178a722ae200ac41f08423dcc7ff8f768017286c10b8a0680131aa423340039e9a006400581c9008e3e7408785cb03d61dd405b800b008e3e742e5810f002e3a440278f970006030422c805f018a00542ca80b11f36002476b83b3072e140c2c89645047a069c7858919008247c2060c04700163e742e5810f01623e6c24c81c9003212fcae081ea816f011c7ce8f99082a02c47cd83ad21da011c4708f9c809f005402380171d22002c7ce85cb01623e6c00c82a323e1005600580471f3a172c08780b11f3612640048ed7081a00547cb804f0756116c25d88050fc23d4200ac0b71f321034023800b1f3a172c0e480091dae109c00a8e0c816f1034023800b1f3a07240588f9b00320eb447087ed0eee491a029c0cd0285011e06080b11f36011c7cb800b0932072405080091dae036470680cf1e5e02dc2a580ff034e014a07fc0b11f3602840238f97001612640e480c101b238340048ed70a120eac00c840d085612f47cc40b7808e3e5c00580091dae14242e4801901fe204405b840d0a9102de07f881100123b5c0588f9b0016011c7cb80a10932072406080d91c1a14242e483ab0032000c6af83f90a92209c20887f51f3210fc22c8463016d03fe0588f9b001620941fc40b7a48602dc74840cf824a154430980cda8fa5c12060c67d0cde07b2023c00b0392002476b8019019e3c2c2ee875f203e1dd439a8047019a07a47fe8e0d01823f4a023c00b019e3c2c0048ed70246011c20680b11f3612640e480a1003242b43be81071f225eec70640cf9ffa38340678f2f014a075c083806b01623e6c00584990392028400c80030b920f2c1218fbc819f383408380091dae01ac0588f9b001612640e480a10032154482497050eda44248ed877103d2030616d8196808f002c0e480091dae1724090801580820302005c0b11f36002476b8f9f0016125c24d8f991f42011c00a8e0d00824ff439790d30a460efa00acf9f01623e6c00584971f32123c7ce8009085600547cb852300a7002476b850901623e6c00c8f0b0326048c9f6812f1d21011e0048003081a0a3c7068f210a4600940c98090802b0f7c7fc400b9f3e002c7d08015051e38340238f9d002e03fc74840478016) (ReplayFast.packedGroup 6 0x5bc17a867d12e20364492878282df41ac9c1858d0b0e1adc1ad83430e1e447c908816f09fa14a495e81b31f9501e623e93830042161c236870f26d60f9c35b83430a565c64b93829108b64d1403c445b8b1a161c38792bd00fa06ce7db84810d0101e63029383068641ac0d992bd122e186c99f8079000e116c304846285234e0c1a1906b05ae0e5417a86710cfa0a4482589711a52378497b81b30ab911f6302847988da11e451e4291844e001c0058291083e10847c344799e424a94a32446d8d6e4e0c1a1906b0d420da489240218c5a1c3c1ad9383068640d41cf88f323ba025401985870042582a233c6b708cd11a6154805703f9119e98284f12ba210941b3432d86d60cb2232d1c52689118e90a841f08323e9222dc45b1f9a1064719445b8822107c71d44579b8e03ec37d82c50d010d9e278836682af412c9638156888f094c70344418ce2412c1628156887f568c1b2941704a64da221ec13f20a5073621f8b8d039a36fc21e83d1175a18ac5bf443f839a10f45d686b50d9e18ac5bf8dbf078e0f4c02788d72a7e0d1221ed501039b1a843218645171a07345834431a58a51da215c61d22d5109e8be8304884717947d144078276373a1cecdbd217627ba19cc0072e8e16343868627143a00a41138ca11d4e288493986ad13160ce49a0867d09ae284c47683e707a2388c7034339943a11ac78192bb2532285c954946b1cb6285427489d283f3086c1848237087a1ec2003c0d9067207e45088645000e28ac10f839d1ee10fa61ad898a867307e45088787148e56f452241f98f0e291c0fc97e9148907e60038a2b06b2268c2b9802904363dc432195751475001e1c48787148e0ce41f48787148e09d445588a706c649241819607228e1eb43d787a904c60ab40e1810d22763f64b548a430d5a4d74375864b204a43f42e881f90e5e001c041825c87f33fd47b886d305ae083c3e4969f05410fa610d80288663190c2be8782818b150c29e804e805303140148a0d06620fa44ff857d0af2281442e8a0287d300a450688ef0052283419880cd018a22645028575140644542b64029819a00a409ac0cd018a01d43868a010afe27fc350857714063fcc00589f9140e1b4418187af0f5220ec3ce8fd9220a235c09a89fb078e09ee1b190890c01033650580c50da2281c13d8a090bca1aa4a77888f10ce21941e383e9019a28021f4c0c50da225a2198c0c5140201d42bb83e884f703345008a0b0602281a066c0c50a0615fc2bb807513fe4c5450140c5940e03144ff8643019a09ec50590a70b1a3a9ca308a0c84f7031450380cd140227fc31383311411033650380c513fe190c0148a0b28c2283477c800b124d031606689fb04f6282c50397e313f2030c1ae83f9018a429a1fccefd048248a400b40c5940e0b24bf189f9112e224c14985af1412031450643f786c6191a13dc3f70d42281c2c9827b0c8a27e41ae895284f7283406689fb06c63dc413d800a87ef281c88a89f9001625da066ca0711ae282c06697e313f1033646b8a0b116e2834843915b2272219c107813b01990cae16582be80531c2c44c832b09e20fdc4ff858f00525124bc08ecd029239441a243f7940e189c504862d002e1c2c22c8643105623b441c85832dca280a1f4c5a5140505d60ba893e87cb4e3c8c843e38bde3e2a1f0c59107c903a61a080e887bf458c93e43358d260cd21ebc2ff23c103ae0758ec087974804942432f81ee0cba1e4c57725390f060ec9334877f010c90243ab8b621bd21d4c693256901f61ad807c866b1a3419a439b86ba465a197c0f9095109c6206922c803304341cd401780322a9400b878706c62b1200cc01920d6051a100c35b0e1e1a842c692188033051c00c8aa50e1e2a4c00b835f11a60804562904b048f5e5c331420186d6005a00cca9306c2005e00c8a930402051c00b89fd25a62a9482d80751572189c06c8ac10a322adc3238a7f0c8a4a9a00cc147002e0e444fe401784022af40a3801704e22ae42c884f10a2641ac09d959b1549005e0b88201157a051c00c832f29922b1400b8201157a2a4c0a386b70b2213c429681552cea410497d8246865f00640b881470d6e09c455c859109e2144c909852c84e3080429c8abc8033080400c83a9065e05c41008abd028e1adc2c8929f09e2144c09d83672b360eccb2c8aa512a21e1c13890e687530cbc0f080f90b760e1a1cfd75701950cbe0b88201065e5b64479931f00310cbe6f081710402051c35b851d0a460d9cae880188403051c1008aa5063746dc2c6835b0d424892100c1472bb22b142e0820113fa568482d96eb15262ae42ca85a12826505c9fc8abb2082043444384e90aee193c40d8c070aa908061c48147279257642c6817124e60d141cf835d14fe080418f963d2cf20cbc18d81b1080e16b44ef82270b390c6e0a3858d02e249cc6944201873e0d7453f8389028e4f240b883450b1a49ccaec8ac507524f2435b86a1027606c418284071bc21ea4838851d063644143e8869f06a2455410082d71d150ea69d78dcd157204fcb6e439fabaa051a197c5a9065e25221cbc6d70a21091e2cb8aba828f0e5c06c8f23028e2adc5618397041e03643218787158a091c552908710ca21bc4348fd90fae41d48aa96e50b2a0b5c1ec8aba87330d8c84443979586051c55b892701b1))) (q (ReplayFast.packedGroup 6 0x1b944ae83610ec6057a063c383215613dc0ab8e75034e00dc050809b1e2e3ab429580a1013639d40d38e65013e3a7c063862d0c66102cb928d2c818f031c06a80a10136181431091d91d2d0e0e85584f702ae00dc04d80a1013e3a7c73a80f7211a04dc99a86a1070618cca2e43839cea069c808863882af00dc855815701f203dcaaa84af070613d422483de89eb00dca7890ab09ee0274050809b1cf239ec73886e5097a14020abc157053b0d74aba4157a156598429894a3006f42ac27b86b7006e03dc0ed81df1cea2c9c7274037a1561adc27b86a1013a026c04f851502ae12b4b9385bf006e4f5414e82031cda39bc31a83172095055e35b86a10142026c04f8e9f1cea423499a8563006a1a7c28385bf1df21c0c27a863302ae27344cf86570a7222e2283c09b014203e425a84b10bde141c1454515a22a16fc25684a72541144604d809f06823a6a283ceb104963a5a27bd0ab09ee1c0c06185072f4a13d603a809d013e144427a9069130113d604e80a109e9144604e809f20d225ea283c4f70e06027405089b725f21f1cbd2882125be267a27bc35d2af21c2cbd2809d014213dc280c9c709ea26ba27bc35d2af21c2cbd280750186140498584f7130221d432189b68a030274050809f128e26cc0279045264913fe0f08ddc87bf069c29886a10d6e512c299926501ee3c62151d74705450ca674c8ebb0c123ad2151c0eb2baa0a8cb7585952b42027404f95d9056e23e448f88f70d5e0d5215bc09d013e0ada151c2a307be027404f8329056e2412194cd010b1a1c3498c946b036206ac2f08ff71ce90ade82b821f042e238a151c09b013e227497c87c50f3a339445c40eb804213fc15b95ed0d1a0ca41af858d06b61c5404c82f50cba4c44151813b01d6448c07d44ff91e2246c4f28219013a027c82b4329a5f21f0c81f95cf1236551447842b78142027415b802113860ca44d484f590464b7a194c02109ea0adc1948021138613de04e80a11046155a27acf0113ed0f7e09f9310865300844ec42b7856e0d6c38786a128190ade4f280a10136027c97c87c50f3a1ff4672891b07be0ca44c789a900ea207a155c0f301220adc32197e301e600641558b2907a2223c1c9c30116ad0adebf1801905920adc5918541166d0ade04880f2856313dc27984f50952145c01d40f38556013c00c853b01e50aae2a080f3003313fc1558501056e0ac431480188563190cbf194ef29ba3f9c433886f07aa083c3e087d705622d248e38b9e80330adc28082ab09fe432414580750c8607042838bad07263fd43698875233e1cac7ec80188a0f141c29b8b9a8a0f190c1b28724856f1404155864309fe5f8c82d80910b224c1489e82b726320f1c09d888f16ca2c2c9b18a1c8a030aac32181c12fc614040489305227a0f1c4478b1c8a0313fc0e0850117ea14dc5f145018382140435382ab0c8618a45ef85e5038247b481d45018556190c0e083d5111e14dc3148bf08557070416497e30a022f4458982ab0a6e2f32280c4ff05925f8c280850720b602442c88a13167a2c04287d31902764d8a283c50109fe0b24314850718c253bc43390710a1b50b45694507859214dc6208b8929de0d9443388830f8216542cb8c3b0b0e5bf497d450189fe0b24bf18c57166e0aac027862905922e341b28983130a314ca7788831fb621bc250864d0fae0e3472c810d039214fc85a44ff83820b2481342b785925f8c59b8b57252e223c1e383d5056d13f62e1907489df1a8c52b436f86de2df2267c4a9045505761d995288123133c2c8835d037213c4981835d0556164482d84cf0a2a02440a484bd01ae0574bd2834b06ba4eec38d80ef09de2c9ca9444ef876a0ecc31c8673112906ee1b4840a8123024408981ba899f133c33d97a4899f52040d4835d055205440a480a5099645ec01d44a586ba36f425244cba2e60aa2155c35d27761ef43518591055609bc817865f09524a1caf787ea895300e42fb826f09511076a91822a882f02fc1544413882e382c20e8412897b0d742c8898a89570c04317449d84564e9a0dbc1e50f59035e27884ab01ae0bfc24e82fd036e36e4054803b07765e349f741b781ae1a6c31c859106ba1a8c0db44bb8c861602255c151093b145c24e44a98c763cf431f44a593ae0aa224ec0d705fe0bf434d835d09e212749d3803b263e36e41d9863f04da1644bd2879b1a4606e417f82032646423224ec0d705fa08aa06bd4810d8a05241ae84f10d46035c9d38151113d0db6021836c893309547c34481ac4659c223ec66f0c7111e685d846d93ae1bf2233c53718d1116e33e910a87d3179495f439f81c6039406f82f90687133437e431b99ea1b8218ac5c91df50a4681a92d884034d9ca7540218e1e4e0c1a18021005241ac46b82010c5a0c6c06280168403119c9b5416f87da017c15440218c4e00849c183430e1e18b446b936b07ce05bc1cf8201062a0a444b8867d25790a461488006862b18b43138478852303146148539182d05be313862d08da1adc835816f2166102a0b7d383072a18b4148816f07d10a4635b846d0a5e5c6429584f90366189c316846d1ca64e0c387936b06b60d0cb38958d0b1a23420d9c4f9213659b203cc6b10f6a2104a7c83150c1e139c0aa908a804318b446b86a106b64bfc387936b07ce15cc010847d00f2) (q (ReplayFast.packedGroup 6 0x674647813720b631b20cecae9081a299ca8d807f0a8e150c6368c951912008464793c917da2ba41a280d7050e2d4a09bc137192a0674a9b85371911067629d8c24826f18b461283d315d250b43d7883b0c4e4084649412d825a09f41408d6e825b351c13c8d4881eb0eec1e1862481d70c846b640db899641ea06acc9715d608e45d54069a01201a418f80da81a7329c2d28c9881a332b40be8ce8819b098cb4790ae816301d47b8409d94e608f40588a6d013a29442be80c78c863dc204ec23d013a287c06683030f5e1ecc41d80c7089e5dec07691d714e5031e50f8a65016229b42ba86d30c8a29ca04ec0b114da027451c871311860d6417a9235116e4064532937514ba0c0c3d488192ade066c11683f10b264484a2040b1813a28e405880c18b16135c52640b194e6294432180cd04360c0c3d7883b29be03b43148df5000d028604b896a813b027405095e514a202c453940a1814229e432d80c11252287c4978a0a81830d7cad88a288143003c1b18a73013a299445f8647143e482c32291470606581c3d692491ee215340ce87a904c6099c08685751fb25aa485a86ed0c9603b204eca73013a29e42d28a6d014229442be80b18c86084c7b840a1813a1d2c53c409f8276030204eca0b06c624bc50f809d0c8e294204ec09d0c8629ca04ec363125e287c04f857f013a1a8c52e409f86c6160204ec57d14da0d7403b409b9eb203b204ccfab1791003e15b800f262e219c04c86c90d520a2c843809b123e576c48785370a8a1504482889d126a23fa04dc09d001e4c5c43386c90d520a2caed809b0c521e1a04ec00f262e219c04c86c90d520a2c84380d7135e14ec31489788137003c04c931710ce150429d86c90d520a2c36388b520b602c204cc099262e219c0079061262e219c00789370d921aa414595db055624c204cd31710ce003c35386c9001d00de8339154801f003c9858798801f003c01b891b01d6256404d89e5033e23c201bc00f06ba00dc07589590132028404d92f90f8e208404e89c30b4a27dc1b1809f131e030c227828d1d5a3c5c73a409f801e4be48828091135215fc0638874813b003c04e80a125be02444d44037801e00dc48d89d9013a027c988813b25c6263c2be92e9018f190c4f24037801e027404f9057042e23c2007c0eb0546034406980c7001e00dc04e809f01ea0d0406a932506c61f043e8838d2caa04b416e890f03ca2272096c8dd20c6225a07ac09d0142026c754812d1e71034e00780c701a60dfc350809d0142026c07a893706c23cec75681ad035e254a07ac00f018e034c1bf809d0142026c1b18f3b025a3ab2069c09d014225744a3892306d644a43e387c91042222c2ab90652d0a250a063c0c701a300dc47c809d013e034a063c0f5018e165404e809f01a20d52069d057042e233a063c0c701a604b60d781ad1315034e06380d301ea1adc007809b013e04b474e837f03b2144478c8e9b1e1e14b2096c037025a0d8c47c412d825a0d8c467412d813a027c7b740f5801e00dc06ac91f013a027c7b788f481a700dc31a863701a603543c7809b0e16189cb408137051609cc31683290072499a06ac0d3006e18d43c7809b02ae189c14582e90651034e06380d301aa04b431b800f298600dc31a86a10136189c145867d0c5a131407a8f190356492c35b976483571a84a1d933528b903d631682270f1e03d4ac382732aea008c0d5900b002206c43048eab1d4a3a0c99f8fcf1b8106c67438e8f1cfe3a4c1c592d4825b18dc06380370c6a1c2cb40868104e600d410481d721624234867860c81ab18dc01b86350259034e31b80370c6a04b404d800f01a618d42e48e84818f031c31a80c7006e027404d863701aa39e4096c157026d035606a809d0136055c73485c90259055e2518475022e18b427240d5818e18dc01b809d0136035473b81378e161a04b409166825b003c01b812c81ab031c31b8037001e1c2c096809d0136172c340968122ce39a2063c09d013e36cc79b80d5026e3cd40078037018e04b209bc47509464b0431d85872055031e04e809f018d04b604e809b013e251c4ee890f139a4c943e2879d19c9035604e809f1e6e1924007809d013e3ca406985cb0cde3cd2069c09d013e251c4ee943f01a31ab4313828a818f172c794400f801e196ca78400f82be031c01b80d30dee03546d995550e061a8400780d1013a027c2da93e51e624b0479485930dc211d40d88f35077a3b2206ad5550d661a8404e809b0f1e18dc31a904b03c25d744ef8561017639ac73d851b29564f4473940d3818e1acc01b86a101a618d4a78904b0ac65d72069c0c702ae1b8c35080d501a6026c04f81370aca076c2b181a704064cd4a668e5d025a18c40088ea11d021d8c2ee41378d661a8404d809f299253c4a2281d906fa3c6474d83172789031e38180370d42031c09b815f006e0274050809f1e660b2c32d8fb082bf1acc6fe41578e061a8409bc1ad035e1b82063c6b30d42028404d809f1d3e39d406394c92096158c31982cc818f026c050809f1d3e39d47ef8035090100de35080a10136027c27b90ab006e055c74f8e75018e5324a789671078204dcc3f40c7870613dc0ab8e750136028404f8e9f018e3ab4b1e89ba818f02840ab809b09ee031c75c90ab1cea069c73280371d6e003c06a80d101a6) (ReplayFast.packedGroup 6 0xbb62f685eb0e2e006a05bc58d1fe1022616b820f07b101ce09182e8804f1c241bb808925ea16e404480b700e6009a05bc35b207202ecb49408986b616e4384808905de0dd405b868b0d26523c3798ff30c724eec1fe8e4b09460bb401280b903fa38f205bc2ef06ea0224039835b0b720cbc45b84a9016e0bb407d802b048e4b5c05c807c81130224ae742ef8b721c248b180cb116e0bb43358c5d0df60ea437f4089a2c602240738dc728c9091e8e2802a816f007c24e408985da372405c811f06b61c241d285b90d8e0f7c177818d011200ac0fe81be80e702dc780807323fe0dcc1ad870925ea164c9df824688af1b1c8c3926a82df541c0b744498e121bec5c38dc887bf0d6c3848dd4878706cc91d42c78e0a4f74163868087834e4c66643aba1ea3eca18bd4b327f212841b287d70f661cac1c6838f060640c408681c9062d0a766dd825c833b2aa45ee821b033a2f7c1d5829d16da0aac5f083c106061ea43da8aa90d62262482743c1833a2f7c1cf8aa8853b06745ef8aa9053a258458a429d833a2f7c2f2829d179a190c796429d877e0a745f043bfa2b206ca1d5caa907562f845ee819d2df22f7a1d5d74717ba2c540ce8bdf12c22aa21bccbdd162a19140ce8bdf1fae2aa20cec62717c20efc5ee894115520f0458a819d2f562f8a0ced08327620eac1bc819c8783189c5f083bf17ba56f4aed8be2877f2f741e0862717c206cc4339071077e0c0a1e0cbdd0556189c5f043bf84362aa21cfc5e50d625bcc3db8843209e560cacc41dd8b7a0774bcb439d8cca1afc07d8e2f107a59da1c9d13f03650d0e2a0804e83670e4c1a186c90d52421c1ce83930686421c314977b015e0e7c52f8167077a0efc3df81b2877f261cbbd978b0f7e14c21dec4fb07765e2a1cfc6a309e216249d78d731bde17cc776439d994a54dc36486a9210e30dc29d97e318fe035c5b24393adce0d0e1a184c707250d0e1a183938726035c36486a9210e0e742a0839f0c522d94bf18ca4873f0364bf18b30873b326cbf18b5a87271b2435490870d8e559c31490c886871b24354866521760e4c1a1804f0a761e1c3148c9713aa5f8c1ce84cd16ae0bdc37e4343a17636f433286c90d52421c29b8541237a18a44d2839f13ae0d0a1cfc6c72e7e5f8c5a243938d46035c1c985410f0e1ef4457439381ae1b241cf86a907262d5464b908306be24bc5754393afc60e4a1cfc6c90d520e7c06b83bd17de5f8c58c43bd8a8a416c51b830114690e7e85d8dbd0cca1b1c5e08a2f1b625f8c687835d277621fa007c00f24ed0e0e007924486ab003c4484329801e0efa191c00f2169037600780dc862f003c71a42e9801e1df216dc00f28150ade00793d68547003c86c428d801e4372145c00f232909f600787508037003c00d4279801e1c72133c00f21f9092600790cc847b08f410d8016847b0924180823c8493456c0b8878714bd08f63c39159261d07665988b2316f62c92067d16b019d06ae0ec952b035600840ec86e301e2103438186b30c4e19c433e82272d1259dc858845702324d04205846b098506ae0ec952b047a06ac3229500835706ac0ec86e301e240241a08a170a865b9c5a541ab8dc60764542823d0bca03c458296f30d6206ac11c88430832183a11ec6270042076437180f117d22d3c10f822715ca0a1c16e801580f6005470141338c8a04ca117c2492761076688a81d884274e4c23441d98dc60764078840d0e061acc3508dbd06ba4eec4c586270426195c0dd822d88ae275c05c8469023d06ee6de8ce3037658fa109c6e306ba36f411690bb042508b69dd846c83b31b8c07886b31df2037c804821303b237f206fc40d01be561c2d8866f29e1037e20696e7044a045c08e80df0e064b4c32b835d094a19bc22d84cb20964c4ca8a41d9881a0762112c4e52c5e526a0ecc3411b7a0d740ec84e51efe045c15491c508ca4012109c1370d6607b2101d42d15a907b60108d1083b31acc35093c9252616ac8c3831f03da1762078c13701e21e1c3168c8d042618b4112906d00ea4e3c31480ed0cb61c146de832322c2080c37e8e4903b108969c7839f0ba9084e3c3862d191a431c3168c87271e18a4573821b04262fac0ec86bf0cca0c0c1989071189a1f4415f41d9a39a0762109c62d15ce086c9c7862901da4b345a889570605080e4e289d716a20fa457341d981da2b9c1a380ff174d03c60ec80f0804f009c2ea41d98f0e080c9c781d8840701cc0e08ae317464184433886520e21ed4aa28b4d0c52573c16d8c8a83b31c240ec8373048e47fa0ecc6c722a503c6101878720da03c45f38213041e312464195391182322c354865b13721c14364914110ce21bc17987c10fae3be41ae94e317461afc9ee8e4903b1084e18187b310de03c446094ef191503c61098bcf0c8603c4a97862922821aa45f4421381e20aac35f8665271e37f478a835f1c92098c54d86fc81e30894364886720e20c0c26e86fd01e254aa101c7870f7a080c5f3862917d2440410d8aaa840724a4314820305922e8c6458fad15c5080e26986290d7e54dc0d881d99bfa1bf41af82d70e521aa423341b199065f8c5a541ad90de53ba0cec8ad055504de09b8c95033a18b46124137991e04dcbf18b52826f323c1178137223631b406b8ba8835708e4b79821b0f09067e09f92a2833b))))) (q (q (q (ReplayFast.packedGroup 6 0x2d411386a10d46352c9bb81c10a76376a024c049016a2f0c35083470d46089c6a5937725aa065c07995dd03260d946c4404997861a2c34886a100920b14161833280930c2c007868f016a59dca739167044e0becb44981f01fa02640b88167207a1d3400380ef195632d46598caf198e01249ed81c509724b3c05940ef816a5a24b3b981f0132059c347800f0e9a001c11394e712561a3c007874d000e539c81e86a10d4602f617793768133089c3508098811f1a8c1728df0801f003c08c80b50db61a2c36e86a10d461a3c33e92c30c5e10b4297808f3002062c88c848b025d02b636e86a102ca05b41a4900c801f02b400780bc81b3397c42540bd8d4202d4113809999ce5ff41a6800b030a34da007c6a1015a02d4113800f013a4ddc65a81851a5d003e05a80990d42089c16b92f508b202f465a8d45102e352c03586710c5e042c1ca8d59081a34bc6a682bd001d02f605a90a1015a02d429f800a801f071c00740ad8d4218bc05a80bd044e02b404c82d70db61a8489980d926ee351440b939505c1036633e86db226602d411382d70d460704077815301b24f6a0a9cd451a5e173c06a40ef844e1a8c6b4881701aa036629b8dda817b02b404c80b505ae19f435086a3044e0d1cc0280031b22352c9bb81970086095496a80f31102505c0c940ad813202d416b86db0d221b5435086a30d1e41e487b8227067a0b149a196892162459cb3b80fd0c5e19c4206978b253210046e5967901e65ca49bb8d53102e22846a74099816a0264161868b0d1e379c08c80230062024c816824f05f6059c840840306dd02669be82c3016a1a2c351868f049e092c9c0830b004600d401c80ad064214b42979659081a02640a98d292f86002c6978d0702ea33b204cc0ad0d1a0cf404c863e815b1a8cc00973302a5026616191670db61b743478167260e0e040c8401786c6467a003c099004206dc0568bc7000e026405680172e8e2cb200bc01706c602f200bc0ad036e1e1c61b400781de02b404c8007036e41ac5e34007860e03bc05680990e161e1c06c8657002e50b4003907103ca1f44b2a8627186d0c1e05680990c4e30a2120c597060d03be04c862701dd06de313809881df1e1c0568c37170630a406c80ef178e090404883650d5e02b45968645217e308427992f1043e06dc0034241815a2e0c0778bc701b21e1c61b80750482005a1a1c84b0da6221c18b424186ca02b404c86a1043624bc7b88b2d0c861c2c7f98c0a847b164c26840ad802e08f43c380d9015a02643508f6d0c861c2c7f98c0e847b005c04c870b015a1a847f980d9048208f40778e57177d090604c870b015a1a8400b80b701321c2c05686a11fe6026406c823d0f06190c056870b12be085412080d70cae1a94601430789d24e22120c0990d421e0c3218ff316f102b63c3823d01b2090400b83e916621ab447d80990f06086c1138925060e085457f8343015a52921a1c21b24922cc2056c64901321c2c16b912d16520d8c04c86570686001c05687d120c50d0e04c8657000e04fca248b24842b086c356892d04720d9410a91712a220d3c1a1879e842b0d9435685e526ba528444388891116088410a907110b61ee442287d70c160c14093931b071e0ebc0b981c507050dd636987b31096221c3db86ad0bca3faca59830506ca4c6c8cf951f0687049c326864b02e60ba2120c0ef047a2c4406c83e9002d08f606c801703b31b447b641478afe10f2077c021013303bc04c824103b2051c11e834306e747bc0d94343a02e026211ed3b501ae03643c3809911f62cc458886a706a9051e04c81d9048206cc43380d9028e035c59189011651051e04c81d9036621a406c807510b2190c87280992f56051a0ecc2410366219c06c8787047a163400390df0f7e076477a835d016a41341a190e511fa306a1a1c0d90f8241c41658bbf11fa0672165c363109d07663c3892503b10906bf180d881833be4079409981de026461180d9018230ac2ba881304822cbc3c38c3901820d7461589750b26030c2688bc90e260bd499c84cb000e14e41f08c1881831e1c1208b2f01822f2499882cb0c8e3032165c78726622f2406c8241165e02646118579097503061208b2f0132308c1ac82f5209a264460c9571101e030445242418482026461180d90c8a087c7b885770aea15e460c8c2b181a135cba9424197921e1c99880bd925e005a04cc0bd165e036410f86450f0e30e418190710fa23dc4120807510f60262120c0bd165e036410f86451ee20c0c83887d10f0e30e412080998132051a120c7110b0e0d6c3809315225502f605e8c0d06ba090406c864305963dc2120cc0d225615f41208c2a817b1e1c4ba931501790b2e10d8146832342c4b3b968903210b1e0d880f32bb231e20d8c0f318f20b1c0ce81b117322b643138c7726a62d0c88a9026858f03cc0108c78836303cc63c87030cae29640d880c50f0d06c6079862d18f103ceb7381b101e6009c35e87050cb637f437c81e10fce4cdc16586fd11521a242698456836306c435e87050cb61be46fe837b0cca06cc4339071058e129cb47839a858f196c9c78dbd058d06c6b7380750726009cb7386bd0e0a196c37c938f0cca06cc43787d710ce206c0d8819d057e30fa0d8c65b1f6210e42ca83c9115214dc0d8432f8cd63982177c53b0685) (q (ReplayFast.packedGroup 6 0x1b74350865b0c6a0a849bb8085a8e2064a041c00503e2016c21280b300a21b6c6768d0702fa483c68f93d30352122a040c05b081a003c351808302e205f40688d0d08ca042c0774005801e1b54340864900b6109405986db090603ac05e81f1001e016c46c840d0d460204402910f000a020c042817101a2119409640eb80b601442ca86db0d421a8c03a87071d4e313a05ec05b0c521a349c0863e8103003c02d88d9081a02041138275000a011405e805b081a003c6c2972d1b05011602d840d001e03aa002c00f000a01146bf8da11ac6367c689848f055e05f41748d3a81d735fc8b48d62817b45a46b3972d1ad10206007805b11b210343508049025a021439790d30102050c075972d017a35a468c81851c82389418591f31b2103ae02d840d025a021439b87a70e5e43048698d171aa6359c0be920f067e46948ae8e251a560c2c6ba8d9707124c4a040c05b081a003c46c8049025a021439790c11afe36846b18d4f1b3e344c24782af22d245740be8249117a020205ec05b081a003c46c812d010a1ce4405872f21821a840a1972d1ad2355468c82af22d2457419f817d010209d4be893768167148c028405b80a2016c29180b280b7016c00381590832108407584d71b5102ce0038159083e1a8c02d80b309ae0f9c68980511a76071405e866f1b4a0acc0be810909621a2c2d08e4f1b3e126c16d828d0652358c185842b1a9d02ce00786d50165016e003815908320144007868b0daa1a3c0b2852f00b602ce34081692fc1016e34586a30d421a3c028800702b210640b2852f03e249ac20f80b307ce0fec67c81171b9e466c02d816e8167001c0ac868b0d461a3c028841902ca14bc25381f1083e003c0b58cf919e611fc90d8e4d2e221814059887282d7001c0ac841f0d461a840f8926b1b9e05d20b2c1f10d461a8452b852319f606246c6415982b205ac0b28cae82d7003c65d815902aa19bc66582b300da0144253868b02d617042d084d71966393c086817b038a331424d832282d707c4656800702aa05ac66086a10d4601d493582ef24d2564c0bad19b00b6030c0b7c00f0dba241a02dc00f0dba016ca44416b8d161a8c34781f10a5e0a7c6564159800e003c36a8681198e105420d8cc302d23302075c0070d460f9c07540518d161a3c028852881d7107c20c8d9c80a31b6c36a85db02d603ac0288159000e1a2c35086a30d1e14b420f8a5703e2062467c405181d6003c36e86a307663efca83816f00a221ca075c68b0d1e14a421480ea82b303ac0ba842902b105d6003816b0db61b5435086a30bb6107c20c84ef1b16363414f819881030424040416b8d161a3c29680eb02cb05940078cbb0dba1a8435181f1195a04acac5934519560aa465a82811a1609c426e800682cb32f40c497c282b31a2c347852882a7003c6b082571af9050e0078d8519760a6c6c1412f8c2a18ba075c68b0d1e03ac0aa852c8223003c08840eb801e04bc075811191b2044465d412f9a3204bc0f88cfc825f04ac35181432c2a04ba0a1c1891b2104be00786db0dba1a8435193452b1636446aa848b05520d34015937681d71b5436d85d70d421a8c0758cc9195e124c2e3812f100e1ddc0a181f1195a04ac0a9961514ae562c660840d02b232aa0a9c00f031242a2075c153084203ac2e3812f100a201c887877702ca05c4bec97711bd259340b5817519d606246824175839207ba0b5c6a31b16352c66d822722f6059e061939a82cb1084003800f0d161a8c347852d0a5205946bd98012fb604ac9a280450216352a0b2c00f0daa1b74350834d06920c7c1d040eb801e108436a86810d161a84351868f1b0e346c0b28d930a520d240f880eb061605ac67f8d6b268a0cfc6ab41658842001c31481651b2605c40078d870daa062419e8cff23a601047128d6a82cb1a443508d93068e0c7c19090f682a7003c350838902a6361c68d8d93068e0c7c6a0838b1b35054e1c486d50db6175c35085c7025e2014403910f0eee050c21080070c52054c0b881852ab5054e21086a3009e01d435080872ee25f64b26830903f21ecc64c81ad2e7d050e6578cbd2ffa06246598cad0392185a097c5c709261a8c26084bf081a108420d84592f6104b6096812f196a095c6a2412f84b20652096c00f1976352412a8d5c8133003c36e81fb01310466007812d19b2334c13b8cd6821709644ed40ef801e352408486a1307a020c6a2817102fa352c1a483211a0d02f60078cbb083e35fa059ccef0fe20042028c0070d460bbcbe64049809233040288cb4813330441134049808a010c6a7400f813201240b3800f0db61b5435086a30166101429185db14ad02ce059800f0d1a19c4a55404981660264024800f0d161a4419b83952f5d02ce007868f0c3a02cc3f740b582e21a8c0bf817919d2119468340b381320c84059817100921a8405a885709dd02d6314800e81670264118804905ae1a8405e8167016602d205ec00f0c3a1a3c3f740b5813a00a43c681b281670bd400540ad8d42089c0a140998092003c30282d70d1a1a8435180b505e20be411389f50baa18a4338867d000e02641ca903d016652ac20480fb015a02f469788171a0e35346ac8d45092a3b9a059c049072a001c113800f0d46401c6f6861d004600e41f6841310e2065c1b581928133003c31480070092) (ReplayFast.packedGroup 6 0x3bd429b8be48103421c43787d710ca3f6443387c12d2a410c7a5907522aa58d40e782b9021a12842e8403d800a0d6c01e802d004e04dcb5f802a807b164c97f402d991a090c01e8c4d191a190c7b8803d005a0244635402d807a31ac626857d2a6a15cc64689c516a2087c040800701e20c0c3d490711fb21ed488287d101062e9c57381d91f5603b45f58715137a46dcbe9802d09be0dba041c6af06d6053c89486e908960c4a040cc8d16a2087c01e8c4d0c8637d201ec0050b26506401e8beb06c602043238b50810300f45f58363010500f604081371df202146468b511e021b4410f8beb06061ebc838883b0fa2278401e80ec810f3d741ab4081810201d4042c13712522d44ac98c8c810724bc5734081adce04da035c7a91fb259749fc4065969e0854542405f87a6001a02dc86f0fae219c3e0965522aa0584b0c405180fe0a1a024c62d000d01161ba834280875eac5424041843259ea01fd28305e6191459a403daf4e1aec057832b210500763e6882d04fa0adc037830e801f04340e48266800b0014007811b086a00149c9809300aa36aa007c01d001e1b54340401d807a00149c98005003a00fc0c68daa807f001436d86dd0d46049201ec03d096a0074002800f0db61a2c34886dd0daa1a849bc83a1007e062c0c6808d1e7e06e4aa9833b03b60b4407d403f800a1b6c36e86a3052100f600e86a3000a1b6c36e8291000a1a2c347818b0a59007601e801d000a1a2c351868f085a00fc297980102565d0201fc0050866362c21684351b221b6c34586dd0daa1a8c3478d370b9e013c28491e5063500763378d91007e00746c6403f9b22001c01f840f1b1500fe00286db0d4601641f383ed076a4e4c243403d8cde40f200ec00502d210b46c580198836001a002c00f0daa016c0028019003a1374340843705a6356cbdf401d8032007400286db0d161b74350868f007a14bc01f831f2b2e0d2201fc00f197a35ec34580050d1e016c297801900d610340408d950106000a01ec0510032078400e806b001e1b6c32484b5008a1bdc169866f23f618d41c3963d06160e2401e8cbd1af6000c8148d70807b0e2434780052f160c2c00c801d001e0c7c08f8cdd008200f46c28d811afe349469a803f1a19010600e80050d46330c6578cc7198232c40428cb3022a47149a280e0807b00740358005007a35946b18d691a623424690803f82f2045201ec05b081a095c19f9029005202d46994019803201ac34886a1007e068401e403f801e00646be806b1ac20abc65f810902a6016c20686a307120bac3d1910f307a4adc04380411a9a05c42328cf680330064186866f007d006602d86dd000a003c351801909ba10dc032801900d604b4021869100d61a840d08aa280873af402d40198d1601ac34886a100320ccc00786dd0daa0e8200cc05b0dba003c36a83a1003100fe00786fc803b014400e85650d16001434781a70a5d007601f805b003a001421b403f8d1a11f200ec05b011e10bc36d86a30132003c36a805b085e1a0432480ad00d604b4002840d00a2165400e8d811aca354415780432e5e09d4024401d801e016c217805103b6023c36a8681003a02b446c803f0176017a01fc06b025a016c20680b3064a00fc0218cd2816701ac096805b081a003c6c18d671aa63384157804305025cba02fc00f00b610bc37e805103b6023c36a8681003a01ac09680ad081a1b6c351805f07de17841d38f1f0a9602cc6d6836d1aa502ce24b8444815b01440ed80a5000a016c206868d1986331424b83ad0c7208fc07e84e1198e337c22f8cab03525f0a04cd17b22de121c9cd408f8d1a18fa042c0510b2a003c36e8cb505420122032c06522f6089c0b391748107127c8784081800a600c3bf8d8c80d7016c03584e100a2129c34680811bbe0f2a040c083010a003c02d806b09ba014436e86d503c232fc1d080810031020e04180858102016c03584e1000a1a2c36a868f03ba18a41288031229e1332041c08100b601ac26984dd09c201442538005081a003c36d868b0dba1b54350868f0a5e077c6ef8ddd059e18a41268099019e008c01a88eb2bd204640b880cb10f20d1c66d40198d422ddc00c8d788103003c36e805b0c524e0404c82a100d61374002868b0d1e14bcbc58321011e02b2035c00500b610340288595001e1b7436a86a30d0218a48f486492c56474c9c082a1004600e40248cb51aaa35246a893651a8e352c0358491055a0c8418e8d071a9a07447e4828b21da11641f7970b1a9d012635086a30101001602d80510b2a003c36e86d50d421a8c002862908521a04324804923d24e0465a82a101034ddc07980848093001400786910dba1b54350804907420684c024049800a016c2148cc71966173c36d86d50bc2003c65d8cb7055e01bc08886810092330420680510dee0b4c0f080b31f6e32bc819817b038a061c66293d319620e1c094830b1e360e248e44049884a016a002c05b08520012022c6f705a613fa01ec3471b11001602d800f084a1b5434080510dba0014022803d009245d40688226808b00140f8805b001e109431488d90daa1a0405980510dba020439790d30106089c46d8275008a02f4068806122e903460548401018602e424685b7047d02f600780d119e633f47888cee81070014041800f0daa1a0432480510b2a))) (q (ReplayFast.packedGroup 6 0xaaa05ac0b50a7646fa05ac0f30d561b24164886710ca21bc41b87c10f6a1f5c05a80cd07a25374301853b13120e3418888531fa9033635586c910de21947ec886701e603341e9888f0e320c5c59e40cd8e322cca05ac53b187d006e6db801a811f001c01e808f01330234155809902a20524164809128d60fac91f8db924d9026604693af0555023601e8099011a001c82d854714690266046905b011a164404c86bd016a4c641b392130a4647da05ec65b1a7902d600286bd09e2164498c930306ce0f8c296814907660574900869f2cb204c410497a68133023400380990a8e56aa04cc09929a6416c0464099816a0264046800721be02f41b2892f0a8e00a205ec547143502d6003808d0a8e416c51340998122023601e8007011a023e29d819c811b001404680f31af214ec1778b9918f62d0c2c6808f1e564c32047c58d20e21f046d383031faa1b6413b972b0bb502360028ef505dd0216086826680cb001497f4047800a4c0201ec005007a164ca0c403f976e064c88d403da5ea00b40e094d3000e00b482d82ee805b0014af6400380ca00b45f380031462021401f800700ca00b40234003807e001c01680651556000c01e8b6f011a06741e986b70c4e2fa42f28239204201e441a408d807a00b40328b6f00064bc431384e7125a2fa2042c065005a000c2c884bd260a4c6458b83c7080d01960108002807b000c010802d007e001c01e8a3100ca150c5f2406580ca00b49828091275e0f1c58b813b1b9e2f9a032c02d007e001c01e8a31008f14f40ce403d8722000a016c003007a06ac09b8047010a00b402286451212189c032402d810a011c001803d035604dc01681712a5602dca5095112b4645c408685c503921284159806d0645021604685730109023601e8003035604dc0238045011a190c042859312fe0854564408d807a190c00188630b26189c625408590c6000a023c003005a0e440234067a0b601d2023c02d007a416c54c821b008e2e2c5ca80c6808f000c01e81ab026e2a641b18647125e2c1201ec02d20b600f46418c67000618b4021c535000d00f6047803d00065bac2ca843f15c500f60018137007a04dc0168ae301e2023c0218b4d26a624bc9e18c8a8087000c6338ae3081a0c2c88a8c4901be0f9c0238627079e12e48f38fa6805b023404c85c100ce00b4042804317450216033802d1746164404280990a1e0232033c08501320794033808d043e5b3204cc0b5005a2e8c04c8591016a02340018c830e1a01acb584099816a00b405e8ba30132319a05ec0b5005a02340218ba08133000c386858d010a026404640b5816a000c313808500ce087c00180bd284a033429e8048819b31a48eb8ad4817b019c10f95a9107e1ecc6e840b580ce02341b1892f15c1019e042800300ce02d4048862d0177031400340b786ca1eb205ac0671696021400180b38c5a02b62a1800680cf0e24001934f015a0214059800312161c342c6862d000e089c66a92730a7a2cfc9b5806709ae0f72059c627000502b600280030e1a02da04cc06b296d023e0168ba2811b000c09b81ab005a0e24aa74085800602340428a1706c624bc014408584ea0d740478085047a292a042ca1701221164001974714c255440478043144a0214016408f8006023609b81ab14c50216063821b0269014e1b183f8808701d41b2804300a6295404287d1110e0e3c2e493f8810b0d9483887c110960c0c1828085041e04f4046838d0506471c50b408d83ce1f4c3e787b91fb24c6c4d593f8810b0c1409e8303009a22c41b286af28261e7c1c7859910ee1f4c3dc931b070613ac89b85f914c5014e1b2936320c604fc3e890710406319a021c3651362013c53094b7027e1ea4838834f1fb21f44a5993f9071a0e3c15e81c90942043406e402d8006010c01697471699010e641804300061c2c32b854314c5010e0248002807f18b4001403dabb2320a016cae3042e0b740169249026d00b60018ae30d7225ba001c02d008604dc0798ef90006014c5d181b310d200f401f88592dc6464a01ec02d0006010c09b8053174606cc43787d70d7e199401e8be713720afa029c043005a000c09b80f31df200f40298b1716de1c6443381b280a7014c02180f1005a1aa43648867106e20ac43787d7000604dc0798ef92fc6242c5828b350107199435f82be80a7010c09b802d01e63be402983012fc62d3a029c003008604dc01680f31df200f45f38ba3169a322c0d9908310ce21bc1af90710f821f5cb53838c8007014c0018043026e00b40798ef9060254ec88d4003800a010c09b802d01e600f4185865b1df203c42068605147a014c16482ab21b60e14349834b1da2098c3998227000624ec04187c31faa010c09b802d01e63be401e958e810754c40164053808604dc01680f3007a1aac77c850317ce2d3488d83610f2241cc10e907f25da05cc0918052808700b4021808304ea02148434083811a020c021803d17cd02360218b4c81070d8c01686a722b6410c394820f06e1010e002802d01060aac77a80432fc600b2041c08d010600f4016808f2b7a2c5a047c02d011a020c353808f12120d52047c02d2b7a0236041802d036602164339071007a2d345f3954500b60c0a041c091005a06cc43787d710ce1f04838808322aa0b5c066961881070014016803d033a) (q (ReplayFast.packedGroup 6 0x3ea041c5690005019e0a680d32fc6020c04480d50366019c0a1414d82ce020ebf1816f01064e3c490408382de5f8c3638083164203cc3de84aa810703540b781b310de1f5c0a180832fc605320b7c0d50366050c838816e81a703540d9814320e2034c0b7c3032f56016c96a40d381a603549d484d92fc6050c0a6d071285a2a3a069c0d50366050c0a6871901a6019e8388303285a016c72f80670fe60c045b2414d8b4a1afc0b540679cbe019c42540d38286034c589414390ce06cc06ac03d2a6e0aaa069d2812fc623f41bc83010fe62c72044c2ab2fc62c640d981f31625021e3218b0880d31ef4001808700d2437c5278e5b2dc901a604387bd2326216462880691cb5021e2c887bd056212a433c406980061ef4444881d25e20a9c27386950d3245140b58e5e80cf2cf42bf8b488083000c0d988692dca0e4c8a4857722be2b1a00ac7032bb203140108627002a010464b8b5517de29a49a986571755010631380152bb2013c80480c507a601041a08ebf14d50106aec804f07a65bcc3c58067044e103438180872456096c12e8f6505ae01ec20c8f57267d00560108535033a0b1c31395d900ce031403a82270e0601a432b8015168a0e7c58140158c8a0b74425878b0fa201044c9801480d3008416386270d66344450a8a5b00d2475c3228003107249e2043c04f01aa0f4c0e682390402021a033d3db0a6a019a043cb570a6a2d12033c21b058d011e6de840d0e063be41ae93bb01f6275c88a821301be3d8201bd80924a5005e01b8017037500de01b809d1932005c5fc93b5035900de01b905b24d500de00b8bf913ce011c19e8037132e022c9944037806e329c076801717f2011c19e8c9900ce000c1ad932f02760c143d48fd91eb20d7c94d4047806e329c5da836b0d5e326400b8bf9008e416c0018c7904825b6c27485e3110e1f0440d835104d2098c21c863e802f00dc04483892406329c00b808681131634044835d0285022601b83892406021e0ec8b5e806f00dc3718088806f021c04e8c990a7231e406980370f7a02b2069c087013a326429c81b6810f416cb738c99010e00dc03386bd18f2034cb738c99010e2fe44f38dfd017a0d7c0f086890a6a098c136800706a213343e0850b0df9021e47780670006034c64c8bf902de0d740a68c7916d2021a0a6c0c306ba05346f5416f96be034c5fc86bd1bfa0d7c0ec40d381a61af445483e502d5034e4f3865b116e573c964862f02de2302033c587008e2fe40dc81db18b6034c653920300ce071c048857f18f1034e0ed8c5b0372349c27c804717f2161c4f386e30b4a16d47d480d3033615f401b81dd20a60d7c09d8ef707461e6c6e341db837213e40238bf90b0e076c2d285b51f52066c8f581dd838e4314ae6807483b7011c5fc8ca72406191c5af804717f20d8c0ecc92f15e906e627c804703b63e4c3a581d92e72480c0cd81b883b7011c5fc835d02ca1c14653815d002d076606980370582329a0e8c16506ba0b047c941c79fea3dc443a86d3220a1ecc1a8884f04ee0d745af41c18e2606a20ddc16117f106de0488c7881135b9c653406797f200dc64c8b5f18b63e4c5ff806723fa31e492c8ff50f925a947b8406798b615e42bf8003036e31e201bcf9318b615f49b98f70802f00dc1b18c9913ce024463c83f7002e0794539835d0d8a019c1c682d70112161c27c8d2702ca177c04d820f01fa455c8a396070336098c1eb92b2813745dc136839a81130d7400184a90a6a001c3148c1101da098cb0d8f5880cf1f443e787c11b4e3f641a8858704c6000cb54809a802f0fdc62d809100ea31e41b18c992caa005c3e887d5103620c40338003213e13a42a9845d201d019e3e0835d13ce161c69385df13ae1eb4b788350806f2ed43578363193200dc2cb90bf2db6505cad188871116083c14187c116be0d746bb403786c60e2400182bb0b0e13e42ca856b033606ec0338037220e02247c941bb8336019c0dccbf9006e191c883828316bd019e64c8bf903365a547a087c903ca1b4c0338a72836f3264069932d027606dc3d48304836f4414b5a85a1033626f4b4a8bf8835b14e463c41ab86b601920d4c35d02c900de01b9694810f030c043820f0606415c3d4907104c620643e882a52ade0b5c6324199833206a40d5827708323e120d5c4191f5d06a620f81998352066413b84111c3506a670382771c3106662088e08832b0634479419192e210dc003418f88c64cfc7ba8e230822111a085c10b2a51041638683ff020a5d12024c3d10091027e1818305041e027a002c0050375061e0028368830b00141cb417f800a40720bec0051fe105ee002818e82f300146f74175800a488203bc00500ed05ce002889e82df00142ad416b800a436a0b3c005115d0596002940c82c30014875415d800a3bd20acc0050599054e0028e88829f00141224143800a4c3209bc005250d04d6002961682630014bae412d800a5d92095c0051fe504a6002925a824b0014b10411f800a55fa08cc0051ccd045600292ac8223001433f410b800a0eda07ec00503fd03ee00286e081e3001434f40efaae63f72075cf491e4e15447a240e1a30218ec095834d0669037600286990de10346a7a8dda816b0014362963b0d3d02662c28002811f4e4c4b5403d8132023c003808d007a02d4066c0051dea) (ReplayFast.packedGroup 6 0xc0d7821b062a03aa0b2c62901da005c2f2811302ea09b40d081a501ee458c17a871301960dbc1ac80650b261a04324816f00c302440b2803c8067044c0ba826d03420bd4389829702f2018401941a5a2c64b32019c033019506868b18d3882f305d414b888c82eb0d64032916305ea0a94150805d02ea0704267417580ba11ec8e2861e82270bd41ac80650226138443e4113822611a20b7c0ef00fa0cb40464167802e00f410d83030f5e20ec00b8713012200f409580f10c86537c31480ec82cb005c0b2883b0c5208a40764165802e190c42f4037834a000a009c013006d005e009801682a7004c0e8409d802602720a6c0130379052e00992fc81db004c076414380264dda090c01325dd047e0098f928233004c5bb411180265dca07dc0132b5903d6009960e81e7004c5f940f18026310a077c013172103860098b3a81bb004c5eb40db8026315206cc013173903560098aee8187004c57d40c180262d1a05fc01316b102e60098b1e815f004c5b340a18026247204fc013175d023e0098c00811b004c631408b80262ef2044c013190102060098b0c80fb004c568407780262a32033c0131565016e0098aa0807b004c56e402b816e1724ad14013807a004c17a8713011205d40158247099e02fc03e4013807a0d7400985930186113408882a92d1a45d2013c0c30256164c1ae86750ce604dc26a4013807a0d7403b800300b6022c04080670952009c00986c70786525c1af8d79011a456c10790e9012206840ce869b024102361b194968117057401e4081807a09d403389c917de410c8ad81f70101016e01e80770952019c013801300b627a46528bfb0d5253bc7d6815d10ce2edc64d9073103604ec0468595012231ec29f853b14ea001cb13930701160372046c02700ce02342c8893c811b009c0338003011a4c6463d408d807a0d7427480ee80ef019c013803d06ba004c9dd808d194a53bc43390710606083c1ae81650b0e01da046c03d06ba161c9dd816522b6083c03bc5df1a4e00fe4eb809a807b00f40138067007e01dc009805b00ce0234047836b125e03545fb408f811a5e5402d408d807a065c8ad4077807a009c009805b00ce4d5c5b0403d807a164c0d581b310ce41c4013805b00ce05bc03b81b6807b009c0d98867007a4bd4046907100b601dc0b7408d80ce44c406c4077836621bc3eb886720e2016c0338fab122601da034c7bd0c5d00f62c881ab007a1ef4046403d8366219c8388869007a000c04690c7202649e448180690a8a396a034c06702e201a201ec08d004e06cc43787d710ca3f64433907100b65acc86390130286212c72d814d02dd009e00986c7004e03cc060803d011e1afc2c8865b0cca02f43178fb10f7a05ac2b096b30a2604b4070408f807a030407985910046054432d86650a2609cc540403d81e600f40608166811b004c87f4077860608440404041a7261d9c06d40138026019c314808c8027004c02086c300ee023c90e92f31a0229ba047c15d002501de009804105fa0a4cb5486590e2259f489640138366219c83887c10026027c0d9886720e2404c3148541000d004e02082fd0d3a06cc43387c120e21b0c2f7805b00ee004c97a96a90cb24874098827325e618a4ad8924b0b0e5a0442586d9035a397a009c04106ba5dec32c80af05fa1a7436180a10dae023c009831901ea19ec20b81788027028433d8012811f455c115401386ba5dec057804105fe0bf415480b9017e004c4f883bb08a218a4272808f000d0286020835d2ef606cc436913b0d86016c07d80a104620c6407882d705ee097c03d85870c5214c40038473244625aa078c1b310ce41c41ae977b0cb21a04a70862909ca045cb4782a881430d7407d86590bde18942c392f280ef010417e869d036621947ec88670f8215cc03a80770142019c03a96a91df2098ca9281432c322fba050c04105fa15cc34e807500ee06cc4328fd910ce41c48098233028501060208373008217bc71f81190d8603c427380a10f7e1eac0d940a18bde000c07981b310ce41c46e28193060501062f781191c7e1b0c07884e7037202840798003036617bc0208c511b8a397a050c5ef023238fc08f86c301e202bc25481530bde19a409280bf014200ac9ad807d80c201f2050c0bf06ba019c8a4800309ce06cc433881b2ef618a421c909b07fa0f9c2ac819b0142052c0da40a1800e1b1c1a680a0837305742f781190d8603c42f792f52ef61c440eb9660807b1ef401e41b7aa8a2d820d6c2cb02df019c8e0414380ce050a0a6c0670a8a326c7d58b54828715f4a9284fd17a5016e02d8067028614dc56c414380b6019c2a2905b140d03363a3800280b703340338143029a2abc03388e50366219c838830300b6136457b414d82861c54016808925e9050e0338aea819b019c046953715d501de20e802a80cf01dc048806680ef019c06681ad000e0bbc0a681b310ce06b40038077000614ec0ce80f300ce050c1ae87c120e221a42c684610596311203bc06706ba01dc0b741adaa6e05be0798075028605bca30979b15be1a0c569416f828606cc433907101e605bc321850c82df05340d9886720e20c0cbd5805b207505360a1802b041e0efa0a2c59306ba3b84971811104de05140a591ca8287019c1b982c880cf019c06ad2f501a71c4c044c35b0b26)))) (q (q (ReplayFast.packedGroup 6 0x27645d8021129e028c4e781e50aea0a149d68e7c80a34c64028929e80cb0194085406380c64c6403e84f10bc64a7c04e8fe900a202d405380a902d2190204ec70b00f9018e04e807d253e0f1c01093190276035c002905b046e373c0148a7d150e5f0454740518292018c36280d709e2394438d805102b1042e32b978d084a061204ec07d0d8a4f243df862d077101f698c813b002e05240a8807d01ae498c72884891e4a028203ed31902a2052406b811f00fa4c141ed83c70222394203ed3b520b6027498c86c501ae13c40a18227069a23cc0028e0500fa01fca3592390242042c29783271ef101f604e80170286089c479815700ee01f413280d48223005c0888dbe82df087c6df416b8d5a1794120416781be03a46ee416580be005a0afc97d1481055e03f8e0482a7086c00b414582663b0a003c3f5000d04e620a8006826710640034131883e001a03fc07f000d04be1e68006825b14f400341138822001a087c421000d000e2b58002821315bc00140ff889e000a07bc453000503d60d1800281d316cc00140df8b6e000a065c5a1000503162c38002817b13e400140ab828a0fc2034c7112259019696980e880c30b1c63d405b8b9a444202ac109065101461de8eec809316543a380f4802b001438586270cde3fec21a801509ae046c35b938b30ee14bc055852a802b3fec8058055086a4e4c08d86b7271661dc297852b09f2129c8a585be800b016c00a866500a20014337900b209653c400f91d0800b01241c48005002a199402894ed0df90146002801500b6089c316800700920194b738705147a01449a093db1bee07940344051800a014432d80150cca3ec402d862d00ca28f435980bd271e089c00396e70cfa043c0ab847702d602ac22a856502f606d4a94818e800b016c316800706ba1c14095806101be4eec43186b300ca36f432b8005045901861ae80611b7a4eec23c801480c33be402d88630e0a04ac1ae862d2dce19bc33e8225022e412c36f8907238a4d142d14051802a016c316800700920194b73870500c2031402797a50cae4f6c80987af107601445aa8a6915d60b7403f828e80a327845ab8aed00a229aa062c06100b618b4b7387050196218c77c85730362195c0038783018a00a2065c05b0c5a001c38286570196016c38286570c5a001c07b8543001503de02d870500c25b9c07b81b10cae18b407f96d900ca3d5c1138049000e3dc49a0857d0aea19bc00193dd27220d7c087892f167103fe03096e701ee4c140d840f7adce03dc10d87831b7e1f2c03a40f780b618b400387050cae032e2a1802880c35b9c024805b00c2140c03a86b312da1602030d6e70a0601d402d8705008e018429c80698cae002a030d6e70a0602c202dc0652dce03b402d80170bca01a4281807500c25b9c034850300ea012400a805b0196199435f870502a6196c9c782bf017a000c7d887d10b2a13a421c91e280d3032c02d801700ca03dc3228069018103de02d814300ca03b4b73801701961794a6d806900e9032e02d801700ca03b408f80cb0c460382065c05b00ca03b4b7380170bca050c4f094db107e15f43d9901280b75b9c382812b1df2005c065804f00b603c2065c705035204ac00b80150d7e019407685191bfa02f4344835f04c60d443e1903f285a01f2024c04901960194076870501ee04ac77c801701ba14640ce40f78092032c03280ed0172005c075c5e50265032e26380148093012406582d90029032e0248ef90e0a18b4003819d2dce005429a853d0cae28ca024c62d0d66019411380150cca41ac96a804902be0d7c32d8a3d06061ea4882835104c63b4454085f502f6253418f8e5280930054359806525aa25545fb8b1d0c8a36fc6fe83c700920dec5ea839d021e41da055c6992695016e198803c808f4f6c7b8401580b61acc0f6805b0c5a001c07b80ab11521acc03287052716032c00284b301d6011c07f852f0316069c00a81352dae0fb200ac227002a5b9c359927b0862412c0988199150614d454340ff81fe016c31686b300ca001405587050966158c08993930369044e02d862d0d66019400280ab0e0a12cc28e80ff02724e2a07fc05b0c5a1acc032800501561c1425980eb2716110c50c852e81ef02ac02d86b309e24bc468840eb830e5962065c0ab0882016a055c02100b702ac494805a81571af49c7865b00b6019405e8dfd03c218bc26986fd058a4cdc197844880b70194076805b00fa03bc05580ff068e00b407095450f5e20ec8eb8016815701948e6405b802e190c06581430156086c016805b00ce0d842c040cb802e190c032950101d90196032823281575b9c38297a500e90196382812b2106019416286bb27625aa4096851b0ccd0196841822f0cc21c1434084c909b6277cb5440618286536a020c21b00cd00ce3218016805b00b4389812b00660104925958705ea018499c80cb038218bc460838680830bd43898033012204ac1f3806506b201041e040658d0204bc0c840618122295c019c35900ca164c019807d00c200ce07584b70c5203b4089817504da068407b916305ea1c4c065836f06b201940198ccd0382000c2c98091015615cc00b8167043613a449680ef07aa10ea075c165002e044c0ba826d034203dc17a871301960d640328033199a1a0431a802d04c60d7c00993710382) (q (ReplayFast.packedGroup 6 0xa4019805108d6119402394b900a603e4c1f80e881df026c0778fc501e3033402180da81df026c07681311c5903b6066805f01a903a671884991f4d002608280088043008484240e1839a002206fc339001103760108aa281b7008469f40d990c6002206bc021152103560108d7881a700845dd40d180424b52066c0211311032e010967681870084b1e40c1a716002205fc341001102e63868008816b1b2c00440b38d720022058c6b7001102be3858008815b00845f840a780422daa052c021155d028e010819c814300844a5409f80422a9a04ec02117a9026e010837e813300845f7409380420df2048c0211459023e0108a34811b00845fb408b80422dd2044c02116e5020e01083448103008455840778d9e0022034c0211635016e0108a7c80b30084507404b80422c72012c02117f500467b491d51eed001e004862d00a2002400f804b1dd604cc6e980252556062c7628ecf038a4e4c008834125863b7c03880591db60abc2378ed504a61fc4003810280b30164b348234809700940258dd30066016c02880f91c9a3b5403482551db659a4c1f40698042002401283b300665964778801f00a21b347ab804b1ba6016c0b48ef300821b940158ee3025a49fc1a0802880970ecc0288dae804b002477481310226374c775816327263b6c0128edf0c4e11ac02884850a4e094c76a805722f63ba40988dd30126039c0898eeb02c63b6c0128edf2726004420586050fe23b5411381fd06ba06fa012c0091dd2007c0988dd32726004402581131dd6058c76d806f2eae4fc40c586711d9e00947628ef3038a040415e862700420044235840b2cb21d6c7e8967704ea435202dc13102663ba494c8eea8057002401591b5009d00ae034801f0042067403b805b005602040108009033a0d943138ad918ee10fc11c85c900c5020632180210436083c1a294f501562b1a03bc0090b8201d454b870b0c4e2e645cd83e906622c0c0958b8880d3002400f8341016600a400485c100ea1c2c52c9593066228540958a4880cb00840324067805e02b2032c171068a007a029ccd102bd011e205805129790106023804115e201260178042808300243df8ad315ee190c386858d02fa064c02096af15bd010657b87bf20b600a45698041008f014456f40418c86051a01fc1ed001100f66cc80218042002201bc05101a100ce3138008802b0054004402f8c5a0022016c02d022604c4715402d9c5204cc7e1401fa742002200bc07f04c100260288017005a00240a180b102c2005e00b802f00ea002400f402f801200dc00b8075000a0d747b883f902a6048200bc037002e00bc01980c0805f001400b8089006e03ec01740278aee032c3fb4017806e009c004803d0f5e1ea43d9907110763f6488287d1002e49640ae803f06c6455416b804101c21fdcb5180688083087c13d403f802e0014a1580ae807b005c002942d018600dc0048017285a17041828303027e087c01f815d007900fe3eb87c92caa4554b4a9619021a070c15682e70f4a07aa01ed2590f7e038201bc027001200dc00b815d02de02e201bc00900ea1b4c3d9801700820c0a013c027007a02e40ce8037007e037201ec027033a0f1c0048165007a1ecc92c86d301ba15dc2698064807b55140334027800a009c0448363006600bc0604033800a02241b180090b02057403a402f925e00f2013c0050012009c1ae802f00ea00dc019803f87aa005a01bc3c72a0a0592019c053011900be00b953700bd009e0048027002e017ca9b800900ea011a013c57b003f050c7b8401384722352004c009023e00b40098009003e009c01980dc803f0d74053801f005e4ee48c080c5026d009e0098027018a00dc0be4027804e0d740098009006602f41078005011a03bc36280fd2c0e492413182d7182100de05e803701d2037c01f4037818a020c00180f701ea00fa013c36106ba00240028013002e4eec321808d018a05f405e82bb0b2a020c00180f7033603d488389d7041e026a009c02d0012001400980330119004e0098009006603c2009c009002600cc0ae80da8027005c32180dd06c605ac0768629008500263df80050012559c3df80170da2009c01b80ed2d525dec131843901fe004c1a885970f8e1f24410888b0d0a154a013c009004e00b43df80fb06c6010c07940378d5a009c01687bf006e1bac7be8886806f0fdc02440278f7e002400b86452335002601380050c5203b403b802d0012022c061808f16d22742004c07706ba053c0138005005a0dfc08c862901da002426980cf006e026406680df0d82020407489d70cbe09b416a403781da005c2f28091006e027c12080d881230354120803c810303fc06690f902cd01de0028027002e18a407680090bca1914057814b010201dc01bc23911924da43db85952cb60332013c0d30d8a005c1e28645000a134c31480ed0bca009c05080c1029a02bc3568593138227c43df80bf048202f407f8109006e05ca013c091024a134c013961f1382501c8178db88123134c2fb961f17b218dc770407d80a201d2032c09901fe120a031c6af0f3d0146048822700c60144048905b000a4ed41a5811906fe050c7bc406380a21adc82d81ec80a3164406b84f1263204ec03e929f004201940318051014a00c40548915129e0424823809d2dc627a447293ad2d39) (ReplayFast.packedGroup 6 0xbc004800b01361814324819701ba40bc715824d00dd002e05780150d024b0c04d80dd003100260178007000602bc3248009002a1a0496186e30136006410d80d48013001c00180010c0a1b8c32480090112065c817824d01360d8c03840098436001e003802f0006002437182270c0a45ac324902f2666026c016829900a203b2003c00700060192003c0030002192c3268083005e02c4005809501724e4c00a80071da63d0c7838e8d024604040e282a2800f181430481390022001c7a380731e11002e302806d1c12093400f81130046381c0288128800718143248093000600bc0298227147a00dc014800b007200840364039844e04c408781331f0a00ac33e933f270218f42388038806f1814001802f147a089c049812d006e00fc0c1813102663b4c0778f84807f000c017812d006e19243028a3d044e014c03680bf1bb100869c080bf07c618ea007c0af0162131408a86810196102a001c6050c9200bc0078003098a014423586390bea59642ec80ba80071924325800f005e02bc3568021025a00fc1b1812d007e01fc13a807725d6455416b92510006098c10790ae80ef00fc0c096550fa21f3c3e08fd907321bac0be965b01890086324800100a6003c01782750c0a1b8c03c812d010a0084304909d24a2060c0bb8e2b00ee3792010c093015e00840c1813102663b640778fa48043384c7078113027238440108e14810b1b8c028803c80f340bc05f83e303a90086061802102b605f2029c02f012602bc88b97570d01003e049902f001e18ec31e802f0d361a640bf80a901620d741f18529182205b425689d6801f00bc05786052702098c014800f06c6581cb0c92510f8204ec3e8805106ba05f48aa8053012e094c12c922302be3842007c00f011d01c6715806f8c12383a036cdff0c12382202ac6431ed9003e2f2821b06061ebc41d80550bfd000e92496072d9a0a7417181e305690006325864d0d5a00042f28003016201b41b2807100de08e40078085263501b635680010bca01b442d87b72e7624b401791370f8648f43d487db00060c2c326864901ae0c44189964706060c1411d86090246098c13582210c7a1e4c21c8279025e0ec2036c03f0162000c00085e500da182403c87a900c501b62f286ad00da183c424872b06d60c42036c5e5047600bc02f806f09d613b4958822104f21e4c82e8505060a1ea4882964680c71414182405580a200bc02f80a2800703ac000c6e30002000c13a830b01a2029418187a90f6a0354464400d849a0512001c30b0dc6026c1b28001125e09d4325864d0d5a1814041822702e20034818931b0c0e182402a80c10006098c7c180b1005e061c972405586ca1f0c3e0903f10a21f441828127071e0ba41c6400386ca24bc18591290e4603040cd87d104ee09fc42d94171fea139c2a785950ae6000a006c7b70f7241c43e087d30e460c0a000c30b0c96193430286e30c92000411c808302e200341b2843f2c06018c3db87b9039241c43e087d306060e3410882d705c60154036809b015e1a0400a8e0f06ba033a036c9130ba20d42006c0a10616020c0b882390d5a18143718069205e093406a88c9084e1edc83887c106060034b238353042209ac0e591f8801b0c2c04186e30606084404d964701aa41040068f0d017217447a781071c1d00360e791288003029432686ad06ca03340368001001a0324b9d91710f72088c3e9877b2efe0e32066c0b106ca192c32686ad001e40c498d8607010b05540668595010a1f4442d84e70a5902161c7808507190336a099417010b0714042400f8e561ee444587d30dd60e3c007838c80e317941b286ad00c60c449b481c90f6e1eec3dc9071108e1f4ca16860f071a01c404240c1953a3f54052401f840a007a05fc321003d02e60c5801e8167062400f4095831a007a049c0bf003d01de18f801e80af03845d54053a5c6002a023c0c501b100fe02880a2807301441f34035806a5edc00c4009a3be015c004822a806b00d408781391c5500d671681331f8d002601c802301ce002408d8005015e00cc205803f212e01446d78034807f02cc03b80bf012900d600c80cd0086592406d401980323f1c0898fc48033006409c8fc28063014c023400980a2008c01c80e70066102cb348191023a045c004917506ba089a004c03301ce00e4205800900a200fc00280b3015e01dcb348191023a136c08b80350cde00c419092d080631a640118039006227c407380e5041a5e4484a820a806b008c01c803113e202cc01a8172807f4c8401c805101ce00cc20580930ba6162c01f409389c651b201fd56d0321002607380390066102c004800501ca038c049803f0106468cb3480b581e200b2041c0af01060302004c4e30012064201fc0af000a039c01c80330816014405880c12cd200fc0c884e3022e256c9684053822604c471040479c3e04cc7da402b82663e22003c0b9003e00bc05a8007032a03d40c8805108d600142328047297203e4c1f802b0176014c074402b80520104096802a81eb00bc05a800701df01442cf40b9805e02d40038033003e01440ca859f032202e4a5e858d2cb2175a05ad649016a05c407740b580a200bc00f8007016a02fc09a8fbe81df001407740f3800a0102077c051005e007c003819501e602fc07740f3803e001c01781950322))) (q (q (ReplayFast.packedGroup 5 0x76057812a802b00740108005002a04ec09f809300462584510851925c6294a011c02300021ab400a8093004204fc00e821b060652943d7950f00b1008e010813b25c6000435680150126008409f801d04360c0ca5287af012220ec1144015815e001400e80150046009c2c98f6d0c8a05f4587402780a2001400a8023003a086c5c99135018d008e28c802300021ab400e821b002a52940534023815e0004356801d043600542f280b12de6210c443860b0dce0fcc2ca85290f7e02f42cb80568043007401785e500be08da00ec01d003f0064014401d815e00540498519152a0074ac9812b14f50076028802700e90056017805f003a02bc35885e5002a41c4031885a802b000400f82010d62179442188870c1652cc1f9805b004217ec3218014804302c4273931d0a51007eb7988431099007602f85e5000a010410d92b08037000489b95d6803300bc09640158256027a008c0a506ca2a72006c365060a1ea48388fd90f6a1f44a5993f926360e341c7800109420acc0e9800c801f07d400d40098436003ca5040038066000c000801100120364579808d087e03142cb815d192d004600180010022005404080af00322b3c32180450ae605f200cc08106ca191a00ac0110002000c05780150c860064095809c8033003c001401584ea0004371942d04361ebc3d4883b1fb244142fe80d30bd241946c796468023000400180af0dc6002c007804b01a2034c357942d0f521ed418882bd06263f643d7879d1076191400090650942074c2fe86510dde007413182df0511003e1b28001285a086c21f87a9016e544425087b503920acc006c10d003a1942005c0811516191410f94eb008a02dcad185730b8a01ac576400995e602349b08b5c80070004001800780662eca001c0010dc600cc54f808b01a6086ca16892f2c0e1ebc3d4826310763f6401783ab0dde0a7409885fe800300bc02880010006001c004808302e21b8c324800b152e232c54e805f0a322a5477f800f002229ec0cb8423001a135c03a401181562a52007c6050c9211bc11391c5001e09d4817803b0c12215402e8eae8017000c00380090c0a01ec371800b08de003c0c882570cfa00c2005c6490c0a000c00080070012081c03d86e3028a19f40c8800d07ce065c00582f701aa026c01a400f80f645ac04d802d01da04cc7d2400b800e002403d800b032211bc10d800d821e00aa005c0030dc6026c3028007001201ec33e84d7016a59a4237800c80131814017864900060022003c02f0c92181400180070013020c23580af098a18e431e86810d360f8c00780b306ba0a547e540078c921b8c0008003000e) (ReplayFast.packedGroup 4 0x10c04c4001803600640498017002a007c000801300a22e640248baa803f005400f80051935007e02880150092018200cc051002a001400c801b003e018429c8c9a803f014400f8067009d007e000819f110e57fa00dc15d00210066008801502ba00bc0288a690086296200bc011002a008c0798017153a024c00f401791be02940008275296652844439071060a013409e804705da13a400d401180a2005400880f30032024c0028b6114ea01840128193027e0b7418487af227600bc00b4019802203cc00a800516c200949a98bb68023014400a86ad0002008400c80a51512009c54e80112a925284141909100ea15fc3df8acc804f024c014813f004e4164374402786c6029200cc019004e0004356802b2eea5292015c019002a0084049836300021ab40f486e905ba221c0cf8a1a8033005401080270112024c00c808e804f00541b580010472272c46487b720e25514034401386ca004a011c051002a2b62010c02b00a2376c00ac051002a028c01086ad0002008c0288027002a008400086ad0dc62b1c321802b29ea011c2bc803d212100ae02880a300021ab4a52402780a2008400086ad002a028c1fb94f52949008e10d94a4804300540118021003a001402889611691008600a8021004701440028ade8043014400280551889)) (q (ReplayFast.packedGroup 3 0x40018ca501e6017ca16821b0f5e080441d8b65010e0074630400381260044000800300162bcc00395492942094c4e5400b8126000c00880010016086c004800d00fa15fcb2484d7171d00360008977018e2c2c00e8b8e8017024c0008a9f11ce00343579549296652844e5800b028204f41578887008e003c27485e710b5002e057800a80430144620401f80a2296a00dc051173500660288b44802f014463b401580a22b6a009c05118fd001e0008006802300bc009801100a2028c02f800100660574100804a8027000400980330159004e02880430145004600080330119000600a8011000200bc02880a302ba) (ReplayFast.packedGroup 2 0x2f006600440008003002e00140098007003e024c00a80090035001e0088001000600140098017002a086c03f82870032001c7b88643003a0082003c047000215e41fb8020800700140008003000e017c096820101be010c5354007800600040968a708007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41469 : (runProg 6 (evenMask 217) (s41469,get4 s41469 0) p41469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h44 h64 h78 h80 h84 h90 h93 h107 h108 h114 h116 h117 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z4758 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1793 107),Z5652,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2585 u58 58),Z6794,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z162,Z3879,Z162,Z162⟩,⟨Z1088,(R Z5062 u84 84),Z1088,Z1088⟩,⟨Z1965,Z5788,Z1965,Z1965⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6934 u80 80),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4208,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5211,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 Z2128 121),Z6166,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3263 u125 125),(R Z7199 u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u44 Z559 44),Z4523,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1602 u93 93),(R Z5448 u114 114),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2377 126),Z6506,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,(R Z7530 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z884 26),Z4783,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u44 Z1836 44),Z5682,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2658,Z6832,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3990,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5100 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1997 7),Z5852,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6981,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,Z4252,Z387,Z387⟩,⟨Z1375,Z5246,Z1375,Z1375⟩,⟨(R u107 Z2232 107),Z6242,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3323,Z7273,Z3323,Z3323⟩⟩,⟨⟨(R Z621 u14 14),Z4570,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1656 u80 80),Z5481,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u107 Z2428 107),Z6610,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3546,(R Z7596 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z4843 u114 114),Z940,Z940⟩,⟨(R Z1894 u53 53),Z5712,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6886 u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u78 Z291 78),Z4042,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1158 71),(R Z5133 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u56 56),Z5998,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7040,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u26 Z460 26),Z4432,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1430,Z5270,Z1430,Z1430⟩,⟨(R u44 Z2259 44),(R Z6338 u80 80),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3376,(R Z7400 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z705,Z4642,Z705,Z705⟩,⟨(R u65 Z1703 65),Z5588,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6724,Z2454,Z2454⟩,⟨Z3591,(R Z7749 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4876,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1930,Z5746,Z1930,Z1930⟩,⟨(R u120 Z2856 120),Z6909,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4166 u84 84) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1196,(R Z5165 u84 84),Z1196,Z1196⟩,⟨(R u120 Z2075 120),Z6078,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7130 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z522,Z4472,Z522,Z522⟩,⟨(R u29 Z1554 29),(R Z5302 u114 114),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2332,Z6414,Z2332,Z2332⟩,⟨Z3427,(R Z7469 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R Z4675 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,Z5615,Z1751,Z1751⟩,⟨(R (R Z2506 u80 80) u108 108),Z6755,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4763 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1808 107),(R Z5657 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2632,Z6799,Z2632,Z2632⟩⟩,⟨⟨Z178,Z3883,Z178,Z178⟩,⟨(R Z1098 u30 30),(R (R Z5067 u84 84) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1975 u118 118),Z5822,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6949 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4221,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5216 u114 114),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2151 44),Z6182,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3294 126),Z7210,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z575,(R Z4532 u114 114),Z575,Z575⟩,⟨Z1606,Z5454,Z1606,Z1606⟩,⟨(R u126 Z2386 126),(R Z6534 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,Z7547,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4811,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u116 Z1850 116),Z5688,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6848,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4002,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5117 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2013 71),Z5868,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R Z6995 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4330,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z5251,Z1381,Z1381⟩,⟨(R (R u107 Z2236 107) u108 108),Z6258,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3333,(R Z7295 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z683 78),Z4583,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),Z5487,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2432 107),Z6634,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3563,Z7613,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z4849,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1900 117),(R Z5726 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2825,Z6890,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z303 7),(R Z4131 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1167 71),(R Z5140 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2059 120),Z6018,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7056,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),Z4444,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5276,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u44 (R Z2264 u43 43) 44),Z6358,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3384,(R Z7408 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R Z4649 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1713,Z5596,Z1713,Z1713⟩,⟨(R u44 Z2461 44),Z6735,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3596,Z7798,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R u29 Z1028 29),(R Z4883 u114 114),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1937,Z5763,Z1937,Z1937⟩,⟨(R u117 Z2863 117),(R Z6917 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4170 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),(R Z5171 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2089 57),Z6102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7147,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4486,Z531,Z531⟩,⟨Z1563,Z5431,Z1563,Z1563⟩,⟨(R Z2342 u125 125),Z6430,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3443,Z7496,Z3443,Z3443⟩⟩,⟨⟨(R Z779 u14 14),(R Z4692 u114 114),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1760,Z5627,Z1760,Z1760⟩,⟨(R u57 Z2516 57),Z6761,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z866 26),Z4772,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u44 Z1820 44),Z5664,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u116 Z2642 116),Z6810,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z189,Z3966,Z189,Z189⟩,⟨Z1103,(R Z5089 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z5830,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),(R Z6961 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4228,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5235,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R Z2183 u108 108),Z6198,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7227,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4548,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5462,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6550 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3519,(R Z7578 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z4830,Z917,Z917⟩,⟨Z1857,(R Z5696 u114 114),Z1857,Z1857⟩,⟨(R u117 Z2757 117),Z6858,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z268 u14 14),Z4017,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),(R Z5122 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z5966,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z7016,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4347 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z5257,Z1388,Z1388⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6298 u80 80),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3352,Z7335,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z695 78),Z4621,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1680,Z5493,Z1680,Z1680⟩,⟨Z2437,Z6686,Z2437,Z2437⟩,⟨Z3569,Z7668,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z4857,Z969,Z969⟩,⟨(R u117 Z1909 117),(R Z5732 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6894,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4142 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z5146 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,(R Z6042 u80 80),Z2067,Z2067⟩,⟨(R u62 Z3191 62),(R Z7079 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u78 Z484 78),Z4450,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5290,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2310,Z6374,Z2310,Z2310⟩,⟨Z3390,(R Z7416 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),Z4654,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z5601,Z1724,Z1724⟩,⟨(R Z2478 u64 64),Z6741,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3615,Z7834,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1062 117),(R Z4889 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,Z5769,Z1951,Z1951⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6923,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4183 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1217 120),(R Z5177 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6122,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3254,Z7164,Z3254,Z3254⟩⟩,⟨⟨Z546,Z4495,Z546,Z546⟩,⟨Z1585,Z5436,Z1585,Z1585⟩,⟨(R Z2347 u125 125),(R Z6454 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3469,Z7513,Z3469,Z3469⟩⟩,⟨⟨(R Z784 u14 14),Z4706,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R Z1764 u114 114),Z5633,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u121 Z2547 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,Z4777,Z877,Z877⟩,⟨(R u44 Z1827 44),Z5670,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u116 Z2647 116),Z6821,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z194,(R Z3980 u84 84),Z194,Z194⟩,⟨Z1113,(R Z5094 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R Z5841 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6968,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4246,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,Z5240,Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z6214,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3318,Z7258,Z3318,Z3318⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4563,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1643,(R Z5467 u114 114),Z1643,Z1643⟩,⟨Z2411,Z6582,Z2411,Z2411⟩,⟨Z3527,(R Z7590 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z4836,Z926,Z926⟩,⟨Z1871,Z5707,Z1871,Z1871⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6866,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4027 u114 114),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1145 7),(R Z5128 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z5982,Z2041,Z2041⟩,⟨(R u121 Z3048 121),Z7026,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,Z4421,Z436,Z436⟩,⟨Z1392,(R Z5262 u114 114),Z1392,Z1392⟩,⟨(R u44 Z2255 44),(R Z6314 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3359,(R Z7356 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4628 u114 114),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u65 Z1695 65),Z5501,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2441,Z6717,Z2441,Z2441⟩,⟨Z3575,Z7713,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,(R Z4862 u114 114),Z982,Z982⟩,⟨Z1924,(R Z5738 u114 114),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6900,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4151 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1184,(R (R Z5151 u84 84) u114 114),Z1184,Z1184⟩,⟨Z2071,Z6058,Z2071,Z2071⟩,⟨(R u126 Z3203 126),Z7100,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4463,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1541 126),Z5296,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2320 u61 61),Z6398,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3417,(R (R Z7446 u28 28) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z745 71),Z4667,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,Z5609,Z1739,Z1739⟩,⟨(R (R Z2502 u80 80) u108 108),Z6750,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z4903,Z1079,Z1079⟩,⟨Z1957,(R Z5777 u114 114),Z1957,Z1957⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6929,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4203,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1228 120),(R Z5185 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6138,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3258 u125 125),(R Z7191 u80 80),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z551,Z4511,Z551,Z551⟩,⟨Z1597,Z5443,Z1597,Z1597⟩,⟨(R u62 Z2356 62),Z6490,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3475,(R Z7522 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z823 1),(R Z4751 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z5641 u114 114),Z1788,Z1788⟩,⟨Z2567,(R Z6787 u80 80),Z2567,Z2567⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4760 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1796 107),Z5653,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6795,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩⟩,⟨⟨Z163,Z3880,Z163,Z163⟩,⟨Z1089,(R Z5063 u84 84),Z1089,Z1089⟩,⟨(R Z1971 u118 118),(R Z5817 u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2939 57),(R Z6939 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4212,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5212,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2136,Z6170,Z2136,Z2136⟩,⟨(R u126 Z3291 126),Z7203,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u44 Z561 44),Z4525,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1603 u93 93),Z5449,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2380 126),Z6510,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,Z7532,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,Z4801,Z887,Z887⟩,⟨Z1845,Z5685,Z1845,Z1845⟩,⟨Z2659,(R Z6840 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3997,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5101 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2007 71),(R Z5855 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6983,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4319,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,Z5247,Z1376,Z1376⟩,⟨(R u107 Z2233 107),Z6246,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3325,Z7275,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z629 78),Z4571,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1657 u80 80),(R Z5482 u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2429,Z6618,Z2429,Z2429⟩,⟨Z3547,Z7598,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,Z4844,Z942,Z942⟩,⟨(R Z1895 u53 53),Z5715,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u62 Z2789 62),Z6887,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u78 Z293 78),Z4044,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1161 71),(R Z5136 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2056 u56 56),Z6002,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3059 121),(R Z7043 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4439,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1439,(R Z5271 u114 114),Z1439,Z1439⟩,⟨(R u44 Z2260 44),(R Z6346 u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3378,(R Z7404 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z4643,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5591,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u44 Z2455 44),Z6731,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3593,Z7769,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z4877 u114 114),Z1023,Z1023⟩,⟨Z1931,Z5752,Z1931,Z1931⟩,⟨(R u120 Z2859 120),Z6910,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4167 u84 84) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1199,(R (R Z5166 u84 84) u114 114),Z1199,Z1199⟩,⟨(R u120 Z2076 120),Z6082,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3211,Z7140,Z3211,Z3211⟩⟩,⟨⟨(R u107 Z523 107),Z4473,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u29 Z1557 29),Z5305,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2334,Z6418,Z2334,Z2334⟩,⟨Z3428,(R Z7491 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z764,(R Z4686 u114 114),Z764,Z764⟩,⟨Z1753,Z5616,Z1753,Z1753⟩,⟨Z2507,Z6756,Z2507,Z2507⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R Z4766 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,Z5658,Z1814,Z1814⟩,⟨(R Z2634 u52 52),Z6801,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z182,Z3886,Z182,Z182⟩,⟨(R Z1100 u30 30),(R Z5068 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1976 u118 118),(R Z5823 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2949 121),Z6950,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4224,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,Z5217,Z1341,Z1341⟩,⟨(R Z2161 u58 58),Z6186,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7217 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z580,Z4535,Z580,Z580⟩,⟨Z1614,Z5456,Z1614,Z1614⟩,⟨(R u126 Z2388 126),(R Z6538 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3509,Z7558,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4826,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1851,Z5691,Z1851,Z1851⟩,⟨(R u116 Z2700 116),Z6849,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z247,Z4003,Z247,Z247⟩,⟨Z1129,(R Z5119 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5954,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z7002,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4332,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R Z5252 u114 114),Z1384,Z1384⟩,⟨(R (R u107 Z2237 107) u108 108),Z6270,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3339,(R Z7310 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z684 78),Z4584,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1666 1),(R Z5488 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2433 107),Z6650,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3564,(R Z7633 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z4851,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1902,Z5727,Z1902,Z1902⟩,⟨Z2842,(R Z6891 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z304 7),(R Z4132 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5141 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,Z6026,Z2061,Z2061⟩,⟨(R u116 Z3106 116),(R (R Z7072 u28 28) u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4445 u114 114),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1445 u84 84),Z5285,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2295,(R Z6362 u28 28),Z2295,Z2295⟩,⟨Z3385,(R Z7412 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R Z4650 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1714,Z5597,Z1714,Z1714⟩,⟨Z2463,(R Z6738 u28 28),Z2463,Z2463⟩,⟨Z3609,Z7800,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u53 53),Z4884,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1948,Z5766,Z1948,Z1948⟩,⟨(R u117 Z2865 117),Z6919,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4171 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u56 56),(R (R Z5172 u84 84) u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2091 57),(R Z6110 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7153,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4487,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u29 Z1566 29),Z5432,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2344 u125 125),Z6438,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,(R Z7502 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z780 u14 14),Z4702,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1761 u114 114),Z5630,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 Z2521 57),(R Z6779 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z869 26),Z4773,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1822,Z5665,Z1822,Z1822⟩,⟨(R u116 Z2643 116),Z6811,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3977 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1104,(R Z5090 u84 84),Z1104,Z1104⟩,⟨(R u7 Z1986 7),Z5831,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z6962,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4229 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5236,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R Z2185 u108 108),Z6202,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7231,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4558,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1633,Z5463,Z1633,Z1633⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6558 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3521,Z7581,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z919,Z4831,Z919,Z919⟩,⟨(R u116 Z1860 116),(R Z5697 u114 114),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u117 Z2758 117),Z6862,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z269 u14 14),Z4022,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1139 7),(R Z5125 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z5970 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3045 121),Z7017,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4362,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z5258,Z1389,Z1389⟩,⟨(R u107 Z2241 107),(R Z6302 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,Z7337,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z696 78),Z4623,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1689 65),(R Z5494 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2438 107),Z6713,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3570,(R Z7690 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z4858,Z971,Z971⟩,⟨(R u117 Z1911 117),Z5733,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6895,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4144 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5147 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2068 120),Z6046,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7088,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),Z4451,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5291,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2316 u61 61),Z6378,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3412,(R Z7418 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),Z4655,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R Z5602 u114 114),Z1726,Z1726⟩,⟨Z2482,Z6743,Z2482,Z2482⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u93 93),(R Z4892 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1952,Z5772,Z1952,Z1952⟩,⟨(R u120 Z2912 120),Z6925,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4184 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,(R (R Z5178 u84 84) u114 114),Z1222,Z1222⟩,⟨(R u121 Z2115 121),Z6126,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3255,Z7166,Z3255,Z3255⟩⟩,⟨⟨Z547,Z4506,Z547,Z547⟩,⟨Z1586,(R Z5437 u114 114),Z1586,Z1586⟩,⟨Z2348,Z6462,Z2348,Z2348⟩,⟨Z3470,Z7514,Z3470,Z3470⟩⟩,⟨⟨Z811,Z4707,Z811,Z811⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨(R u121 Z2548 121),(R Z6784 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z879 26),(R Z4778 u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u44 Z1829 44),Z5671,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u116 Z2648 116),Z6822,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3982,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5095 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z5842 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6972 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4247,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1370,(R Z5241 u114 114),Z1370,Z1370⟩,⟨(R u107 Z2226 107),Z6222,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3319,Z7265,Z3319,Z3319⟩⟩,⟨⟨Z599,Z4564,Z599,Z599⟩,⟨Z1650,Z5468,Z1650,Z1650⟩,⟨(R Z2423 u43 43),Z6590,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3530,(R Z7591 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,Z4838,Z932,Z932⟩,⟨Z1873,Z5709,Z1873,Z1873⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6868,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4028 u114 114),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1146 7),(R Z5130 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,Z5986,Z2052,Z2052⟩,⟨(R u121 Z3055 121),Z7035,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z440,Z4422,Z440,Z440⟩,⟨Z1393,Z5266,Z1393,Z1393⟩,⟨(R u44 Z2256 44),(R Z6318 u80 80),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3372,Z7364,Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4630,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u65 Z1698 65),Z5502,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2444 107),Z6719,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3577,(R Z7736 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4863,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1925,(R Z5741 u114 114),Z1925,Z1925⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6903,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1187,(R Z5152 u84 84),Z1187,Z1187⟩,⟨(R u120 Z2072 120),(R Z6062 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3205 126),Z7102,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4464,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5297,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2323,Z6402,Z2323,Z2323⟩,⟨Z3422,(R Z7461 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),Z4670,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,Z5610,Z1740,Z1740⟩,⟨(R (R Z2503 u80 80) u108 108),Z6751,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3627⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨Z1080,(R Z5058 u84 84),Z1080,Z1080⟩,⟨Z1959,(R Z5778 u114 114),Z1959,Z1959⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6931,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4205,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R Z5192 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6142,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3259 u125 125),(R (R Z7192 u28 28) u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u44 Z553 44),Z4515,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1598,Z5444,Z1598,Z1598⟩,⟨(R u62 Z2360 62),(R Z6494 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3491,(R Z7523 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),(R Z4755 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u43 43),(R Z5642 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6788 u80 80),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4761 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1799 107),Z5655,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2613,(R Z6796 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z164,Z3881,Z164,Z164⟩,⟨Z1092,(R Z5065 u84 84),Z1092,Z1092⟩,⟨(R Z1973 u118 118),Z5818,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2940 57),(R Z6945 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4215,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5214,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2140 44),(R Z6174 u80 80),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7204,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u44 Z564 44),Z4527,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1604,Z5452,Z1604,Z1604⟩,⟨(R u126 Z2382 126),Z6514,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,Z7539,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4805,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),Z5686,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2665,(R Z6841 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3998,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5115 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2010 71),(R Z5856 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,Z6985,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),Z4322,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,Z5248,Z1378,Z1378⟩,⟨(R u107 Z2234 107),Z6250,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3326,Z7278,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z632 78),Z4572,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1658 u80 80),Z5483,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2430,Z6626,Z2430,Z2430⟩,⟨Z3548,Z7605,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z4847,Z943,Z943⟩,⟨(R Z1897 u53 53),Z5716,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 Z2790 62),Z6888,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z296,Z4046,Z296,Z296⟩,⟨(R u71 Z1163 71),(R Z5137 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,Z6006,Z2057,Z2057⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7048,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4441,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5272,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u44 Z2261 44),Z6350,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3380,(R Z7405 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),Z4644,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,(R Z5592 u114 114),Z1706,Z1706⟩,⟨Z2458,(R Z6733 u80 80),Z2458,Z2458⟩,⟨Z3594,Z7771,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,Z4881,Z1024,Z1024⟩,⟨Z1933,Z5761,Z1933,Z1933⟩,⟨(R u120 Z2860 120),Z6911,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4168 u84 84) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,(R Z5167 u84 84),Z1203,Z1203⟩,⟨Z2078,Z6090,Z2078,Z2078⟩,⟨Z3231,Z7145,Z3231,Z3231⟩⟩,⟨⟨(R u107 Z526 107),Z4474,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1560,Z5306,Z1560,Z1560⟩,⟨Z2336,Z6422,Z2336,Z2336⟩,⟨Z3430,Z7493,Z3430,Z3430⟩⟩,⟨⟨Z777,(R Z4687 u114 114),Z777,Z777⟩,⟨Z1756,Z5625,Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z6757,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3713,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z859,(R Z4767 u84 84),Z859,Z859⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨(R Z2635 u52 52),(R Z6808 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z185,(R Z3903 u84 84),Z185,Z185⟩,⟨(R Z1101 u30 30),(R Z5071 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,(R Z5826 u114 114),Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z6952,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4226,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z5220,Z1358,Z1358⟩,⟨Z2171,Z6190,Z2171,Z2171⟩,⟨(R u126 Z3302 126),Z7218,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z586,Z4546,Z586,Z586⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5457,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6542 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3512,(R Z7568 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4827,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u116 Z1854 116),Z5692,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6851,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z263,Z4006,Z263,Z263⟩,⟨(R u7 Z1132 7),(R Z5120 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5958,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z7003,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4342,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z5253,Z1385,Z1385⟩,⟨(R (R u107 Z2238 107) u108 108),Z6274,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3341,Z7313,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z686 78),Z4586,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1672 1),Z5489,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2434 107),Z6654,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3566,(R Z7643 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z4852,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1903 117),Z5730,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2843,Z6892,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z305 7),(R Z4138 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R Z5142 u84 84) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2062 120),Z6030,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u116 Z3115 116),(R Z7075 u80 80),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4446 u114 114),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5286 u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2299,Z6366,Z2299,Z2299⟩,⟨Z3386,(R (R Z7413 u28 28) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R Z4651 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1715,Z5598,Z1715,Z1715⟩,⟨(R u44 Z2467 44),Z6739,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3613,Z7802,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),Z4887,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1949,Z5767,Z1949,Z1949⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6920,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4172 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R Z5173 u84 84),Z1210,Z1210⟩,⟨(R u57 Z2093 57),Z6114,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7155,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4490 u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1578,Z5433,Z1578,Z1578⟩,⟨(R Z2345 u125 125),Z6446,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3446,Z7505,Z3446,Z3446⟩⟩,⟨⟨(R Z782 u14 14),Z4703,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1762 u114 114),Z5631,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u57 Z2522 57),(R Z6780 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z873 26),Z4774,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u44 Z1823 44),(R Z5666 u114 114),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u116 Z2645 116),Z6813,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z191 u84 84),(R Z3978 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1105,(R Z5091 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5837,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z6964,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4232 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5237,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R Z2186 u108 108),Z6206,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3306 126),Z7241,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4561,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1637,Z5465,Z1637,Z1637⟩,⟨Z2401,(R Z6566 u28 28),Z2401,Z2401⟩,⟨Z3524,(R Z7588 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R Z4832 u114 114),Z922,Z922⟩,⟨(R u116 Z1863 116),Z5700,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u117 Z2761 117),Z6863,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z270,Z4024,Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5126 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z7019,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4364,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z5260,Z1390,Z1390⟩,⟨(R u44 Z2253 44),(R Z6306 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3355,Z7338,Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4626 u114 114),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u65 Z1692 65),(R Z5497 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2439 107),Z6714,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3572,Z7705,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,Z4860,Z973,Z973⟩,⟨(R u117 Z1914 117),Z5736,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2850 u56 56),Z6896,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4146 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1177,(R Z5149 u84 84),Z1177,Z1177⟩,⟨Z2069,Z6050,Z2069,Z2069⟩,⟨(R u126 Z3200 126),Z7090,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z493,Z4452,Z493,Z493⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5292 u114 114),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R Z2318 u61 61),Z6382,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3413,(R Z7427 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),Z4656,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5603,Z1729,Z1729⟩,⟨Z2488,Z6745,Z2488,Z2488⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z4893 u114 114),Z1076,Z1076⟩,⟨Z1954,Z5773,Z1954,Z1954⟩,⟨(R u120 Z2913 120),Z6926,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4187 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1223 120),(R (R Z5181 u84 84) u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2117 121),(R Z6130 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3256,Z7181,Z3256,Z3256⟩⟩,⟨⟨Z548,Z4508,Z548,Z548⟩,⟨Z1588,Z5438,Z1588,Z1588⟩,⟨(R u62 Z2351 62),Z6470,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3471,Z7515,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z5637,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6785 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z881 26),Z4779,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1831,Z5680,Z1831,Z1831⟩,⟨(R u116 Z2649 116),(R Z6829 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3983,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R (R Z5096 u84 84) u114 114),Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6973,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,Z5242,Z1372,Z1372⟩,⟨(R u107 Z2228 107),(R Z6234 u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3321,Z7266,Z3321,Z3321⟩⟩,⟨⟨(R u29 Z615 29),(R Z4566 u114 114),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R Z1653 u80 80),Z5471,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2426 u43 43),Z6602,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3531,(R Z7592 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z35,Z35⟩,⟨Z935,Z4839,Z935,Z935⟩,⟨Z1876,Z5710,Z1876,Z1876⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6884,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z289,Z4030,Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z5131 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),(R Z5990 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7038 u80 80),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4424,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1426,Z5267,Z1426,Z1426⟩,⟨(R u44 Z2257 44),(R Z6322 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3373,Z7378,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z703 78),Z4631,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1700 65),Z5508,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2446 107),Z6720,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3579,(R Z7741 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4866,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1927,(R Z5742 u114 114),Z1927,Z1927⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6905,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4163 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,(R Z5155 u84 84),Z1193,Z1193⟩,⟨(R u120 Z2073 120),Z6070,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3206 126),Z7121,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4467,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5298 u114 114),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2326,Z6406,Z2326,Z2326⟩,⟨Z3424,(R Z7463 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),Z4671,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z5611 u114 114),Z1743,Z1743⟩,⟨(R Z2504 u80 80),Z6753,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3632⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨Z1082,(R Z5060 u84 84),Z1082,Z1082⟩,⟨Z1961,Z5781,Z1961,Z1961⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6932 u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z334,Z4206,Z334,Z334⟩,⟨(R u121 Z1276 121),Z5209,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6150,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3260 u125 125),(R Z7193 u80 80),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u44 Z555 44),Z4516,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1600 u93 93),Z5446,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2362 62),Z6498,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3495,(R Z7524 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z843 65),(R Z4756 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u43 43),Z5645,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6790 u80 80),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z4762 u84 84) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1805 107),Z5656,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2626,Z6798,Z2626,Z2626⟩⟩,⟨⟨Z166,Z3882,Z166,Z166⟩,⟨Z1095,(R Z5066 u84 84),Z1095,Z1095⟩,⟨(R Z1974 u118 118),Z5821,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2945 57),Z6946,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4216,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5215,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u44 Z2149 44),Z6178,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u126 Z3293 126),Z7208,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z574,Z4528,Z574,Z574⟩,⟨(R Z1605 u93 93),Z5453,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6522,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3505,Z7541,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3752,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4807 u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1848,(R Z5687 u114 114),Z1848,Z1848⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6843 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4001,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5116 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2012 71),(R Z5862 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R Z6992 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4324,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1379,Z5250,Z1379,Z1379⟩,⟨(R u107 Z2235 107),(R Z6254 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3328,(R Z7293 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z651 u93 93),Z4582,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨Z2431,Z6630,Z2431,Z2431⟩,⟨Z3550,Z7607,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,Z4848,Z958,Z958⟩,⟨Z1899,Z5725,Z1899,Z1899⟩,⟨(R u62 Z2792 62),Z6889,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4122 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R Z5138 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z6010,Z2058,Z2058⟩,⟨Z3071,Z7050,Z3071,Z3071⟩⟩,⟨⟨Z470,Z4443,Z470,Z470⟩,⟨(R (R Z1442 u84 84) u90 90),Z5275,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u44 Z2262 44),Z6354,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3382,(R Z7406 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),Z4647,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨(R u44 Z2459 44),Z6734,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3595,Z7777,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,⟨(R u29 Z1025 29),Z4882,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1934,(R Z5762 u114 114),Z1934,Z1934⟩,⟨(R u117 Z2862 117),Z6912,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4169 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),(R Z5170 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2083,Z6098,Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),Z7146,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4485,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1562,Z5312,Z1562,Z1562⟩,⟨Z2339,Z6426,Z2339,Z2339⟩,⟨Z3441,Z7494,Z3441,Z3441⟩⟩,⟨⟨Z778,(R Z4688 u114 114),Z778,Z778⟩,⟨(R Z1759 u114 114),(R Z5626 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u57 Z2515 57),Z6759,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z4771,Z864,Z864⟩,⟨Z1819,Z5662,Z1819,Z1819⟩,⟨(R Z2637 u52 52),Z6809,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z188 u84 84),Z3931,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1102 u30 30),(R Z5072 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5827 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z6960,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4227,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1362 u25 25) u28 28),Z5221,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2180,(R Z6194 u28 28),Z2180,Z2180⟩,⟨(R u126 Z3303 126),Z7220,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z593 u80 80),Z4547,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5459,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),(R Z6546 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z7571,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4828,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u116 Z1856 116),(R Z5693 u114 114),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z6856,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩⟩,⟨⟨Z266,Z4010,Z266,Z266⟩,⟨(R u7 Z1135 7),(R (R Z5121 u84 84) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5962,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),Z7009,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4344,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z5256,Z1386,Z1386⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6294 u80 80),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3351,(R Z7322 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z687 78),Z4587,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u1 Z1674 1),Z5492,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2435,Z6678,Z2435,Z2435⟩,⟨Z3568,Z7660,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3822,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z4853 u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1905 117),Z5731,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6893,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4139 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5143 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2064 120),Z6034,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3120 u108 108),(R Z7077 u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z481,(R Z4448 u114 114),Z481,Z481⟩,⟨(R u29 Z1461 29),Z5287,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2308,Z6370,Z2308,Z2308⟩,⟨Z3388,(R Z7414 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R Z4652 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5600,Z1723,Z1723⟩,⟨(R u44 Z2472 44),Z6740,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3614,Z7824,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),Z4888,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1950,(R Z5768 u114 114),Z1950,Z1950⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6922 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4182 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1212 120),(R Z5176 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2100 57),Z6118,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3246,Z7158,Z3246,Z3246⟩⟩,⟨⟨Z540,Z4494,Z540,Z540⟩,⟨Z1584,Z5435,Z1584,Z1584⟩,⟨(R Z2346 u125 125),Z6450,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3449,(R Z7512 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z783,Z4704,Z783,Z783⟩,⟨(R Z1763 u114 114),(R Z5632 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6782 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z875 26),Z4776,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1825,Z5667,Z1825,Z1825⟩,⟨(R u116 Z2646 116),Z6818,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z192 u84 84),(R Z3979 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1108,(R Z5092 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5838 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6965,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4235,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,Z5239,Z1368,Z1368⟩,⟨Z2187,Z6210,Z2187,Z2187⟩,⟨Z3317,(R Z7250 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4562,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1639,Z5466,Z1639,Z1639⟩,⟨Z2404,Z6578,Z2404,Z2404⟩,⟨Z3525,(R Z7589 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z4833,Z924,Z924⟩,⟨(R Z1866 u108 108),Z5701,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2764 117),Z6864,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4026 u114 114),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1143 7),(R Z5127 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7024,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4367,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5261,Z1391,Z1391⟩,⟨(R u44 Z2254 44),(R (R Z6310 u28 28) u80 80),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3357,Z7340,Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4627 u114 114),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u65 Z1694 65),(R Z5498 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2440 107),(R Z6716 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3574,Z7712,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,Z4861,Z976,Z976⟩,⟨Z1919,Z5737,Z1919,Z1919⟩,⟨(R Z2851 u53 53),Z6898,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4150 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5150 u84 84),Z1182,Z1182⟩,⟨(R u120 Z2070 120),Z6054,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3202 126),(R Z7097 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z514,Z4462,Z514,Z514⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5293,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2319 u61 61),Z6390,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3415,(R Z7437 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),Z4666,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,Z5606,Z1734,Z1734⟩,⟨(R Z2501 u108 108),(R Z6749 u80 80),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z4896,Z1077,Z1077⟩,⟨Z1955,(R Z5774 u114 114),Z1955,Z1955⟩,⟨(R u120 Z2914 120),Z6927,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4195,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),(R (R Z5182 u84 84) u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2119 121),Z6134,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3257,(R Z7188 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u44 Z550 44),Z4510,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1589,Z5441,Z1589,Z1589⟩,⟨(R u62 Z2354 62),Z6474,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3472,Z7517,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),Z4731,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u43 43),(R Z5638 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6786 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z882 26),Z4782,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u44 Z1833 44),(R Z5681 u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2655,Z6831,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3984,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R Z5097 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1996 7),Z5846,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6976,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z386 u80 80),Z4251,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1373,Z5245,Z1373,Z1373⟩,⟨(R u107 Z2230 107),Z6238,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,Z7267,Z3322,Z3322⟩⟩,⟨⟨(R u29 Z618 29),(R Z4567 u114 114),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1655 u80 80),Z5472,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2427 u43 43),Z6606,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3545,(R Z7594 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,Z4842,Z938,Z938⟩,⟨Z1893,(R Z5711 u114 114),Z1893,Z1893⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6885,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z290 78),Z4041,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1149 7),(R (R Z5132 u84 84) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u56 56),Z5994,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3057 121),Z7039,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4430,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1427,Z5269,Z1427,Z1427⟩,⟨(R u44 Z2258 44),(R Z6330 u80 80),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3375,(R Z7398 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4632,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u65 Z1701 65),Z5587,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2451,Z6723,Z2451,Z2451⟩,⟨Z3589,(R Z7743 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z4867,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1928,Z5745,Z1928,Z1928⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6906,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4165 u84 84) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1194,(R Z5156 u84 84),Z1194,Z1194⟩,⟨Z2074,Z6074,Z2074,Z2074⟩,⟨(R u126 Z3209 126),Z7123,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4469,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R Z5301 u114 114),Z1553,Z1553⟩,⟨Z2330,(R Z6410 u28 28),Z2330,Z2330⟩,⟨Z3425,(R Z7468 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R Z4674 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1749,Z5612,Z1749,Z1749⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6754 u28 28),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3633⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨Z1083,(R Z5061 u84 84),Z1083,Z1083⟩,⟨Z1963,Z5782,Z1963,Z1963⟩,⟨(R u120 Z2924 120),(R Z6933 u80 80),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4207,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5210,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z6158,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3261 u125 125),(R Z7195 u80 80),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z557,Z4521,Z557,Z557⟩,⟨(R Z1601 u93 93),Z5447,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u62 Z2365 62),Z6502,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3498,(R Z7525 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R Z4757 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),Z5646,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6793,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41469 ok41469)
