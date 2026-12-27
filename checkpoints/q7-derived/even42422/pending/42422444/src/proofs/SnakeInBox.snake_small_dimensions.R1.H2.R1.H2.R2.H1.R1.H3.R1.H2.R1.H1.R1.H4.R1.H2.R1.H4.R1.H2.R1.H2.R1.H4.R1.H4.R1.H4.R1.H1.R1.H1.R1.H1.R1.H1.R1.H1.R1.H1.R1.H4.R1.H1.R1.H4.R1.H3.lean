import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s36361 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 7674638249566820237332) (lf 90117)) (node (lf 3422904355) (lf 7527046286976412385308) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453641) (lf 1008926169741606970) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016073) (lf 1130500274902138922) (lf 16712016073) (lf 16712016073))) (node (node (lf 1155085) (lf 10469212171) (lf 7010483408616565243930) (lf 1155085)) (node (lf 59926403915789) (lf 126454307012636) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 116561923440716) (lf 16040714439) (lf 16040714439)) (node (lf 17114783975) (lf 1044916484389896200) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 119852807651339) (lf 8560262117887677497380) (lf 10134659219)) (node (lf 3959857203) (lf 126450951569448) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 136354072559706) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 1044931877552914440) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 1008918476045942860) (lf 8560262136579375169606) (lf 18143888187405)) (node (lf 106115691421857) (lf 954873077803057204) (lf 106115691421857) (lf 106115691421857)) (node (lf 17248821457) (lf 1130493676355878932) (lf 17248821457) (lf 17248821457)) (node (lf 3244337) (lf 6272640659568023879692) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597573) (lf 3506553) (lf 8560226080294565445652) (lf 1597573)) (node (lf 29139809902597) (lf 918820090991296540) (lf 29139809902597) (lf 29139809902597)) (node (lf 14564335817) (lf 918839882871832640) (lf 14564335817) (lf 14564335817)) (node (lf 69826438324327) (lf 138001998348358) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 116553870016523) (lf 6494001599448057430048) (lf 253969)) (node (lf 130304007577741) (lf 116553870114856) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 1008918473831350348) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058410315186360) (lf 747682203089190920) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5704687637) (lf 112155286781963) (lf 8781541983078813581350) (lf 5704687637)) (node (lf 16577405095) (lf 8043645201829859950636) (lf 16577405095) (lf 16577405095)) (node (lf 136354006204616) (lf 137998105485324) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260687) (lf 972886377069330440) (lf 3260687) (lf 3260687))) (node (node (lf 720662262378037388) (lf 1117009265149542484) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595480224) (lf 14227767348) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859749) (lf 138001058545686) (lf 1859749) (lf 1859749)) (node (lf 3277119) (lf 8560262104693537964044) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 6272631657866327261206) (lf 2483134469)) (node (lf 1035923583015338118) (lf 8265042150715703230492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 12885770304) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007735) (lf 1130534361910591562) (lf 1007735) (lf 1007735))) (node (node (lf 1302663) (lf 94561892663307) (lf 8560181050895361425440) (lf 1302663)) (node (lf 7449468971) (lf 1008911876090232872) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 119860995244116) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 1044923081459761160) (lf 2056381) (lf 2056381))) (node (node (lf 2214780949) (lf 900825487650652224) (lf 936849889374634032) (lf 2214780949)) (node (lf 11585104751532957909034) (lf 116559775957036) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321755) (lf 138000520839176) (lf 6510321755) (lf 6510321755)) (node (lf 3391773) (lf 6272559594774731063308) (lf 3391773) (lf 3391773))) (node (node (lf 10671579287) (lf 1117012563415990362) (lf 10671579287) (lf 10671579287)) (node (lf 1646787) (lf 16643981364) (lf 1646787) (lf 1646787)) (node (lf 108203214755541699262988326) (lf 1130522264061280282) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162443) (lf 7010456383720266088468) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2751537157) (lf 864776894657298443) (lf 7969786155846221561878) (lf 2751537157)) (node (lf 58827831877675) (lf 8265096193911231774748) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 13422477384) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 936825693675814920) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 11543085067) (lf 828759099465662500) (lf 5436088337)) (node (lf 35737416605737) (lf 14227767336) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426780905495) (lf 1035951066443415638) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249067233) (lf 1044926379994693640) (lf 17249067233) (lf 17249067233))) (node (node (lf 50031738740763) (lf 109960223178824) (lf 1044943977549987910) (lf 50031738740763)) (node (lf 11732696719070832476190) (lf 9150620983040286703660) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 17114554527) (lf 1130493675819008012) (lf 17114554527) (lf 17114554527)) (node (lf 3227943) (lf 6272586616372495335436) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 17046757502) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 112157300195386) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 1130496975964553252) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359067) (lf 6493992585651732906004) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 891813891221798932) (lf 548871)) (node (lf 12013838499) (lf 8264916049926136627228) (lf 12013838499) (lf 12013838499)) (node (lf 57730333810761) (lf 1144034160575987770) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076604459) (lf 1130514568553513002) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 1144000076588236828) (lf 7305658335394219212826) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 136349911810076) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395977) (lf 1008918473160179788) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872496543863466164312) (lf 738672804676943880) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403111059) (lf 425995) (lf 828759099599880230) (lf 10403111059)) (node (lf 1466515) (lf 17046683688) (lf 1466515) (lf 1466515)) (node (lf 8120901717) (lf 1144037459111002208) (lf 8120901717) (lf 8120901717)) (node (lf 3260681) (lf 111063023042568) (lf 3260681) (lf 3260681))) (node (node (lf 10478164982626875817996) (lf 13691347020) (lf 8781695128555888640080) (lf 10478164982626875817996)) (node (lf 106115691323553) (lf 954875276826345524) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345441441) (lf 1130507970007253012) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391797) (lf 7453250294686092181516) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3375485) (lf 7969687076654419230742) (lf 1204363)) (node (lf 11611185315) (lf 1008892084880883740) (lf 11611185315) (lf 11611185315)) (node (lf 1044953874766045382) (lf 954868679890862144) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13503516619794991923246) (lf 138004280049768) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253959) (lf 126450682626059) (lf 7453250305681208459296) (lf 253959)) (node (lf 8707709976289488486564) (lf 136347495333928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322190992) (lf 13691076684) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 891797393312530440) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 116557561364538) (lf 828759099868315690) (lf 85771907383428)) (node (lf 12819161239) (lf 109962706092076) (lf 12819161239) (lf 12819161239)) (node (lf 51133398212635) (lf 138002266234954) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227927) (lf 972888576092618760) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413179532) (lf 123154362794070) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5033746499) (lf 704564) (lf 5033746499) (lf 5033746499)) (node (lf 1941669) (lf 1130522263792844822) (lf 1941669) (lf 1941669)) (node (lf 3408193) (lf 6272568606372032331796) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155205) (lf 9060401163) (lf 7969732112650693017622) (lf 1155205)) (node (lf 26940786663433) (lf 9371846795140289593372) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982089117834) (lf 8043699260418551283784) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007699) (lf 1130534362850115672) (lf 1007699) (lf 1007699))) (node (node (lf 1695903) (lf 918828891043889196) (lf 6494001601647080685604) (lf 1695903)) (node (lf 11879702699) (lf 109956934729768) (lf 11879702699) (lf 11879702699)) (node (lf 51132995624981) (lf 123159530176596) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754267504828) (lf 101166075904008) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 5972959255) (lf 981890277923356683) (lf 7674701315354766327856) (lf 5972959255)) (node (lf 12953559213) (lf 1035922479141011500) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 138002265882632) (lf 6510321749) (lf 6510321749)) (node (lf 3178785) (lf 7305577262904345001996) (lf 3178785) (lf 3178785))) (node (node (lf 1302679) (lf 15033524320) (lf 1302679) (lf 1302679)) (node (lf 1679561) (lf 105558888153146) (lf 1679561) (lf 1679561)) (node (lf 135805726957799) (lf 1130494776672829472) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 6051252713483388846100) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40134926016521) (lf 918820090991050763) (lf 7305766419586253045782) (lf 40134926016521)) (node (lf 90068884532267569981440010) (lf 9150539909450900865052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 119860189937736) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 693635708220506120) (lf 958549) (lf 958549))) (node (node (lf 14026940557) (lf 9060171828) (lf 7674638258362913259556) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 123151745466408) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1144037459110920278) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 855777391849848840) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590957989897410068490) (lf 1008916276754251848) (lf 1044949475108126800) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 1144008871808679980) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465285836958) (lf 138001058463756) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3375401) (lf 6051252709085342334988) (lf 3375401) (lf 3375401))) (node (node (lf 864779649745649808) (lf 918820090991149084) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768226848774) (lf 116554004594746) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266164902) (lf 1130514568150859812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539291) (lf 8560027921910960783380) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 1044936278552674324) (lf 286739)) (node (lf 15235080355) (lf 85765799706652) (lf 15235080355) (lf 15235080355)) (node (lf 12101532535098123534344) (lf 15435874362) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1941613) (lf 138001058758704) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 9060122664) (lf 7453250302382673575962) (lf 112711552868493)) (node (lf 103915460059301) (lf 94563771711528) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502259728) (lf 1144026463994560588) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303956300009) (lf 101165136265224) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161240211) (lf 139646432870411) (lf 8560081975002093977638) (lf 14161240211)) (node (lf 1387172460461588500) (lf 94565113954348) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120901705) (lf 15435907174) (lf 8120901705) (lf 8120901705)) (node (lf 3195149) (lf 130854232637448) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638235) (lf 981901273039798283) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557105825) (lf 112157300195380) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181492323) (lf 972858891627593748) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 7305703363693911605260) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3473789) (lf 828750302432985110) (lf 1597587)) (node (lf 56627600613411) (lf 7527136358968959959068) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829979623499) (lf 12885606464) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773452495) (lf 1130517868430622782) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187979) (lf 327691) (lf 8560081971703559094304) (lf 1187979)) (node (lf 8707709976289488437388) (lf 119852807700520) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 981901273039814740) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 738678302235164680) (lf 1007675) (lf 1007675))) (node (node (lf 954848892909928580) (lf 119856096297018) (lf 7969786166841337839658) (lf 954848892909928580)) (node (lf 1107989974287270038) (lf 8043699245025388494892) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12765696388745191309338) (lf 81372115009544) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3424537) (lf 1044953867785797640) (lf 3424537) (lf 3424537))) (node (node (lf 4228128799) (lf 136348502523990) (lf 4228128799) (lf 4228128799)) (node (lf 1728707) (lf 119853881704500) (lf 1728707) (lf 1728707)) (node (lf 61029942616103) (lf 1130494776270176282) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 7674521155976508391444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 774704906874748956) (lf 7969741119849947774998) (lf 1105927)) (node (lf 57727649128485) (lf 8265060165114212745244) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249052440094493458444) (lf 9371864833728054919240) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2056439) (lf 693631310173929480) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 94563771711499) (lf 7969741127546529169444) (lf 1140957193)) (node (lf 11745452199) (lf 981896874993221672) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879316) (lf 14227947604) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14093884496544902529086) (lf 1044925280483049480) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972860937) (lf 1035933476472012864) (lf 8560262124484747264048) (lf 5972860937)) (node (lf 1564735) (lf 8265123224305089069100) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 138004279394312) (lf 6241820701) (lf 6241820701)) (node (lf 3293473) (lf 8559955859918876213260) (lf 3293473) (lf 3293473))) (node (node (lf 4362346525) (lf 15436177510) (lf 4362346525) (lf 4362346525)) (node (lf 1745101) (lf 954873077803057210) (lf 1745101) (lf 1745101)) (node (lf 135805324288167) (lf 1130507970812559392) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342673) (lf 828750302298767380) (lf 3342673) (lf 3342673)))) (node (node (node (lf 106507) (lf 85767678558219) (lf 7969885235038023893014) (lf 106507)) (node (lf 95669055742090) (lf 10469687324) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027448523) (lf 13422641224) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 765693303332175880) (lf 8121147495) (lf 8121147495))) (node (node (lf 936845490254913676) (lf 105557411659787) (lf 936849888569327652) (lf 936845490254913676)) (node (lf 106114751766673) (lf 139646433148968) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401685) (lf 868438) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 1044928579017981960) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 13422911560) (lf 7674737351848366751806) (lf 8043492070650799079562)) (node (lf 1581121) (lf 5771837492) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 1130517865075179532) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 7305631306099873546252) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079184) (lf 1035913683047612444) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 927851487757353094) (lf 14227767354) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500754985) (lf 1130500274633703462) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490145) (lf 8560036929110215540756) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 7674737328758622568468) (lf 1106053)) (node (lf 1351717) (lf 1035913683047710748) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 17046683706) (lf 15638012103) (lf 15638012103)) (node (lf 1941709) (lf 1130517867491098672) (lf 1941709) (lf 1941709))) (node (node (lf 7526974222789667537028) (lf 109960223064104) (lf 6125057710773940551712) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 11543085096) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573321) (lf 119860458373196) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185273) (lf 936831191234035720) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 29139004465171) (lf 105562444922938) (lf 7453376409769309945894) (lf 29139004465171)) (node (lf 12819308711) (lf 954857684640153644) (lf 12819308711) (lf 12819308711)) (node (lf 136904298930377) (lf 9372063008604333998182) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326221) (lf 972881979022753800) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 14228185172) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 981901273039798324) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 1130493676490096662) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 8560081960708442816524) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3383707) (lf 7969714098252183502870) (lf 872488965)) (node (lf 10847144907794593103878) (lf 105563585773596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 1008911876761583680) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 936857582399258694) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 94567060111404) (lf 1044936279357980704) (lf 1695889)) (node (lf 4228259887) (lf 136347495383080) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 1117009263874195540) (lf 6107586579) (lf 6107586579)) (node (lf 893021) (lf 891800691847462920) (lf 893021) (lf 893021))) (node (node (lf 5838725143) (lf 475147) (lf 8781541985277836836906) (lf 5838725143)) (node (lf 16711688377) (lf 954857684774584364) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 137999446966280) (lf 14698569883) (lf 14698569883)) (node (lf 3244315) (lf 5682263784414951669772) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 1008926172627337306) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 15435874356) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 1130507970409906202) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 6125012668180596998164) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 85765396856843) (lf 7969759134248457289750) (lf 581639)) (node (lf 10920940892388331913224) (lf 9150503880653881835548) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13758980237) (lf 116561655005256) (lf 13758980237) (lf 13758980237)) (node (lf 2056419) (lf 765688905285599240) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 1008900883859898412) (lf 7010528450110397169700) (lf 2214731785)) (node (lf 16040452263) (lf 116554004594728) (lf 16040452263) (lf 16040452263)) (node (lf 14295916693) (lf 139652204838996) (lf 14295916693) (lf 14295916693)) (node (lf 17249067199) (lf 101166210138120) (lf 17249067199) (lf 17249067199))) (node (node (lf 1261056276323008520) (lf 12886040640) (lf 972881985465417790) (lf 1261056276323008520)) (node (lf 69823216705583) (lf 9150566939844758159404) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101288607) (lf 1130484879725854732) (lf 15101288607) (lf 15101288607)) (node (lf 3227941) (lf 6493929530858903093260) (lf 3227941) (lf 3227941))) (node (node (lf 87046201075363972919820304) (lf 136348770959466) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 954875276826345530) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 1130517866417356832) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 7969714097152671875092) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1155211) (lf 1008892087498440732) (lf 8560262110191096102934) (lf 1155211)) (node (lf 26941055131685) (lf 119857237147676) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 8043735291414593568844) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 891794094777597960) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 116553870114827) (lf 7674737337554715590692) (lf 5570207763)) (node (lf 864788446912544912) (lf 14630469672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 123159932829786) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293443) (lf 891809487940616200) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 112159514869836) (lf 8781560015069509140550) (lf 1286173)) (node (lf 1441187619047604256) (lf 105558888153140) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944727638820388896) (lf 1130485979774369812) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440941) (lf 7305649320498383061004) (lf 3440941) (lf 3440941))) (node (node (lf 2885984291) (lf 774704901304713244) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 126450683002938) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196222757367775272) (lf 1130514568285077542) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457383) (lf 7674611227969055965204) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 7969786154746709934100) (lf 155653)) (node (lf 6644129827) (lf 7822194192156302082076) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745223) (lf 1035947767908483130) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093896) (lf 138001058709546) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42334217805837) (lf 10470121500) (lf 7305631313796454940698) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 9371981903129110954012) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1958095) (lf 9150539935839179931724) (lf 1958095) (lf 1958095)) (node (lf 2089207) (lf 1071938082556772360) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 123154362794036) (lf 8781695104366632828964) (lf 10403094675)) (node (lf 3557187619) (lf 15435874344) (lf 3557187619) (lf 3557187619)) (node (lf 6510288981) (lf 139652607492186) (lf 6510288981) (lf 6510288981)) (node (lf 3383707) (lf 1071953475719790600) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521677) (lf 112159515033676) (lf 8781623065464292442182) (lf 51129505521677)) (node (lf 106115691389105) (lf 1008916274136809524) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101206689) (lf 1130494775867523092) (lf 15101206689) (lf 15101206689)) (node (lf 3309873) (lf 7305658327697637818380) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3539321) (lf 8560262109091584475156) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 954848888547131420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638077641) (lf 8486421113790339317824) (lf 15638077641) (lf 15638077641)) (node (lf 61030076833871) (lf 138002266783818) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385041) (lf 9060401192) (lf 7674593220167616217120) (lf 385041)) (node (lf 103915460010125) (lf 5771788328) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322191048) (lf 123158993305676) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315055288) (lf 792718200033984520) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46732801187861) (lf 112159514787898) (lf 8781559997477323096102) (lf 46732801187861)) (node (lf 16577405079) (lf 8265006130714777223212) (lf 16577405079) (lf 16577405079)) (node (lf 136354476007624) (lf 137999716098084) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293455) (lf 1044943972181000200) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413228692) (lf 1144030862041055243) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933327044768) (lf 1117009263874179124) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941737) (lf 1130507970141470742) (lf 1941737) (lf 1941737)) (node (lf 3309887) (lf 5682272796012252938260) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 6493992586751244533782) (lf 2483200005)) (node (lf 26940786663461) (lf 900805694495195164) (lf 26940786663461) (lf 26940786663461)) (node (lf 927853687049044106) (lf 136352327729216) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 972891876976427088) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 94567328596012) (lf 7969930276531855818784) (lf 1433735)) (node (lf 4228243495) (lf 1035933474257109032) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 9150566961834990714964) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 747687700647411720) (lf 2105581) (lf 2105581))) (node (node (lf 1543675913) (lf 918839886428602432) (lf 972878686393663536) (lf 1543675913)) (node (lf 11585104751532957909018) (lf 9150539918246993887276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869909) (lf 16845832200) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 6493920523659648335884) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 1035951068658057312) (lf 12819095707) (lf 12819095707)) (node (lf 1679555) (lf 17046683700) (lf 1679555) (lf 1679555)) (node (lf 131407277777123) (lf 1130531060154433562) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195211) (lf 7305604288900155785236) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4899020805) (lf 864776899690758172) (lf 936849887629803542) (lf 4899020805)) (node (lf 90067113590792198824411146) (lf 8486457122796149047324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1117002666804428872) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 972854491231649800) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 11543863340) (lf 7010555471708161441828) (lf 5436219409)) (node (lf 35737416605713) (lf 1117009263874179112) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104419557713788998) (lf 123152416637014) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17249067201) (lf 1071947978161569800) (lf 17249067201) (lf 17249067201))) (node (node (lf 85231410240267290920763402) (lf 109960491614280) (lf 972888582535184458) (lf 85231410240267290920763402)) (node (lf 12953575599) (lf 9371981911925203976236) (lf 12953575599) (lf 12953575599)) (node (lf 139653010899150) (lf 1130494775330652172) (lf 139653010899150) (lf 139653010899150)) (node (lf 3260711) (lf 7010456379322219577356) (lf 3260711) (lf 3260711))) (node (node (lf 123705863938193) (lf 17046683659) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687883331) (lf 13690830906) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394278) (lf 1130500274499485732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 828752501322055700) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3309935) (lf 909828289731313684) (lf 155659)) (node (lf 15235063971) (lf 8486276978811053899804) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 123152416636986) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609034) (lf 1130517867088445482) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 86321394720901) (lf 94567060045864) (lf 6494019610548032061466) (lf 86321394720901)) (node (lf 97318390292645) (lf 139648446742556) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 1035940071327055948) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583272) (lf 747680004065902600) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013723795) (lf 1138740) (lf 7305703377987562766374) (lf 12013723795)) (node (lf 1387172460461703204) (lf 918828887084269612) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 136354475212896) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 114361557975048) (lf 3293449) (lf 3293449))) (node (node (lf 10478164980977407000588) (lf 1117004866834595916) (lf 8781695132953935151192) (lf 10478164980977407000588)) (node (lf 141300197744817) (lf 981896874993221684) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345375905) (lf 1130512368053829652) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424565) (lf 7969759128750899150860) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3391869) (lf 6051252714582900473878) (lf 1335435)) (node (lf 11611185285) (lf 1035913683047759900) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 116561118134336) (lf 1663051) (lf 1663051)) (node (lf 13503584176538449985582) (lf 138004682702958) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 385055) (lf 126453166161960) (lf 8781415878990712094752) (lf 385055)) (node (lf 8707655931444491223180) (lf 139646432870440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 136353133035596) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040507) (lf 936833390257324040) (lf 1040507) (lf 1040507))) (node (node (lf 954848892909928580) (lf 5771837451) (lf 7010555475006696325162) (lf 954848892909928580)) (node (lf 16577454247) (lf 9150485875051465343020) (lf 16577454247) (lf 16577454247)) (node (lf 50033349713947) (lf 138004682154094) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 1044946171204288520) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 1106006) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 136347495612468) (lf 5570617411) (lf 5570617411)) (node (lf 129757943185572) (lf 1130534358420930582) (lf 129757943185572) (lf 129757943185572)) (node (lf 3440961) (lf 6493929535256949604372) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 1138695) (lf 6494001593950499291158) (lf 11074183301)) (node (lf 57727649128487) (lf 7822338307344378200092) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 8265060189303468556360) (lf 1679437) (lf 1679437)) (node (lf 1007667) (lf 1130534363923857512) (lf 1007667) (lf 1007667))) (node (node (lf 1695919) (lf 954857688062918700) (lf 828753601907441700) (lf 1695919)) (node (lf 11879702695) (lf 109958276907048) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262711230546) (lf 9150593983432754987092) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2089087) (lf 891802890870751240) (lf 2089087) (lf 2089087))) (node (node (lf 5972877321) (lf 981890281211904064) (lf 8560181059691454447664) (lf 5972877321)) (node (lf 12953559197) (lf 11543429164) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 114357464334344) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 7453151215494289850380) (lf 3211553) (lf 3211553))) (node (node (lf 1564831) (lf 1117015861950873696) (lf 1564831) (lf 1564831)) (node (lf 13758963845) (lf 981890277923356730) (lf 13758963845) (lf 13758963845)) (node (lf 131407277777095) (lf 1130496975696117792) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178833) (lf 6125039689778361270292) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4899282953) (lf 954848891969896476) (lf 7969849206241004863510) (lf 4899282953)) (node (lf 96218878664867) (lf 981870486714236956) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 123158724870216) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 720657306387382280) (lf 958517) (lf 958517))) (node (node (lf 11879587985) (lf 3892740107) (lf 7969786163542802956324) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 126450683002920) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348821) (lf 126450951569494) (lf 53332287348821) (lf 53332287348821)) (node (lf 1157564758855778496) (lf 891806189405683720) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 120407194837147) (lf 1035937874518523976) (lf 1044953873154637912) (lf 120407194837147)) (node (lf 17114325167) (lf 136350985551916) (lf 17114325167) (lf 17114325167)) (node (lf 139653010800798) (lf 1130507969470382092) (lf 139653010800798) (lf 139653010800798)) (node (lf 3457321) (lf 6272613637970259607564) (lf 3457321) (lf 3457321))) (node (node (lf 1008894837821505680) (lf 954848888546983964) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768159698950) (lf 981901273039798330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 1130517866685792292) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 6494001592850987663380) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 7674701299961603538964) (lf 548883)) (node (lf 12013887651) (lf 918820090991247388) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098593320968) (lf 868410) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7315742797) (lf 1130507971886301232) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049477) (lf 9328558120) (lf 7674638252865355120666) (lf 95118293049477)) (node (lf 95119232770189) (lf 1008900880973791272) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632368042000) (lf 8265123241897275113548) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905775456473) (lf 855766396733407240) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7748434236364146507923) (lf 139647305891892) (lf 891813892429758502) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 11543150636) (lf 12819308723) (lf 12819308723)) (node (lf 123709622493385) (lf 1144040757645885542) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 891817184522125320) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 1008922873824018516) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 13690830900) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892579) (lf 1130534358286712852) (lf 1892579) (lf 1892579)) (node (lf 3359035) (lf 7453277316283856453644) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3506557) (lf 7010483406417541988374) (lf 1597603)) (node (lf 10846892702916925472774) (lf 7822284264148849655836) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 58829979639883) (lf 1116998268757917760) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203773452463) (lf 1130531062570352702) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187975) (lf 1138728) (lf 891813892027105312) (lf 1187975)) (node (lf 1433647) (lf 126450682773544) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1008922871206690900) (lf 6107603027) (lf 6107603027)) (node (lf 2089211) (lf 747685501624123400) (lf 2089211) (lf 2089211))) (node (node (lf 116558702747780) (lf 7114014727) (lf 8560081977201117233194) (lf 116558702747780)) (node (lf 1107986675349635222) (lf 8265060173910305767468) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 104576584816600607743361050) (lf 137998641561608) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3490073) (lf 1071975465952673800) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 136348770959446) (lf 2080595991) (lf 2080595991)) (node (lf 1859779) (lf 14630469684) (lf 1859779) (lf 1859779)) (node (lf 57731273252903) (lf 1130496975293464602) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 7969669061156398088212) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 6494019608349008805910) (lf 73735)) (node (lf 57727112224777) (lf 8486421093999130017820) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432139) (lf 954873077937373256) (lf 14027432139) (lf 14027432139)) (node (lf 2023651) (lf 720652908340805640) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 94567328825388) (lf 8560036937906308562980) (lf 2214731789)) (node (lf 12819226795) (lf 1008918473160097832) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262711230484) (lf 1117009263874359380) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1720444884832141374) (lf 1071946878649925640) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5972959241) (lf 105562445267008) (lf 8781695110963702595632) (lf 5972959241)) (node (lf 35738356244511) (lf 8486484153190006341676) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241755165) (lf 138004682096648) (lf 6241755165) (lf 6241755165)) (node (lf 3326241) (lf 8781316788803793485836) (lf 3326241) (lf 3326241))) (node (node (lf 6509830173) (lf 1106026) (lf 6509830173) (lf 6509830173)) (node (lf 1679493) (lf 109956934729786) (lf 1679493) (lf 1679493)) (node (lf 128108608413863) (lf 1130512368859136032) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391829) (lf 7010483405318030360596) (lf 3391829) (lf 3391829)))) (node (node (node (lf 221195) (lf 85771235803164) (lf 8560181045397803286550) (lf 221195)) (node (lf 94569476931722) (lf 8265123215508996046876) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448519) (lf 1144024264971468872) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 792714901499052040) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 105562444922932) (lf 972878685588357156) (lf 1204243)) (node (lf 864788446912544912) (lf 1008926169741606952) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348809) (lf 139646433312854) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 1071950177184858120) (lf 3219847) (lf 3219847))) (node (node (lf 981871590655615114) (lf 1117002667811340360) (lf 7969885257028256448574) (lf 981871590655615114)) (node (lf 35738356162593) (lf 7114014772) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401323098192) (lf 1044912087619141644) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244331) (lf 7674566187574735667212) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453062800) (lf 85769020833820) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486430125394151096454) (lf 1117009263874179130) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273269289) (lf 138001058676774) (lf 57731273269289) (lf 57731273269289)) (node (lf 3514795) (lf 6494019607249497178132) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 7969885233938512265236) (lf 1138821)) (node (lf 29139809902627) (lf 85769020932124) (lf 29139809902627) (lf 29139809902627)) (node (lf 119311039013063) (lf 7527172407557188288576) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941677) (lf 1130531061630828592) (lf 1941677) (lf 1941677))) (node (node (lf 7527046280383705464964) (lf 112159246352424) (lf 6493992592248802672672) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 1116987273641295912) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556937) (lf 9150566957436944203852) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956054201) (lf 972859988789870600) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3557007381) (lf 109960223064122) (lf 7674737338654227218470) (lf 3557007381)) (node (lf 12819308695) (lf 94565114003500) (lf 12819308695) (lf 12819308695)) (node (lf 1117015867454554312) (lf 16643981418) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 1044939574134423560) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638229) (lf 14227767307) (lf 103914654638229) (lf 103914654638229)) (node (lf 7121298999747529801888) (lf 1008922871206674484) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1908963) (lf 1130494776001740822) (lf 1908963) (lf 1908963)) (node (lf 3506491) (lf 936849886958714892) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 8560009908611962896406) (lf 1409359877)) (node (lf 11745419427) (lf 7527172387765978988572) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385855918090) (lf 123158187999296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 139654017433774) (lf 1130517868967493702) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1302667) (lf 94561490010123) (lf 8560145022098342395936) (lf 1302667)) (node (lf 7449485359) (lf 139646432919592) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 1144030862041071700) (lf 14698586323) (lf 14698586323)) (node (lf 1711434936395595868) (lf 909815090625380360) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10256777031044682629126) (lf 1138746) (lf 7969903260431649685546) (lf 10256777031044682629126)) (node (lf 16644571321) (lf 8043735273822407524396) (lf 16644571321) (lf 16644571321)) (node (lf 14698504347) (lf 137999715434504) (lf 14698504347) (lf 14698504347)) (node (lf 3277083) (lf 5903624713299868942348) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 119856096428122) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 868404) (lf 14161633475) (lf 14161633475)) (node (lf 65427854647335) (lf 1130512368456482842) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293511) (lf 6272586620770541846548) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 85771235524636) (lf 8781415873493153955862) (lf 1237127)) (node (lf 1400875) (lf 9371864809538799108124) (lf 1400875) (lf 1400875)) (node (lf 15906513101) (lf 9150539933640156676168) (lf 15906513101) (lf 15906513101)) (node (lf 2056403) (lf 792710503452475400) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 94565113888779) (lf 7305676355290286866468) (lf 3288473609)) (node (lf 16040583343) (lf 981901273039798312) (lf 16040583343) (lf 16040583343)) (node (lf 14564368533) (lf 119853881704534) (lf 14564368533) (lf 14564368533)) (node (lf 17114718399) (lf 891803990382395400) (lf 17114718399) (lf 17114718399))) (node (node (lf 1269787) (lf 1116998269764829248) (lf 1044939579503476798) (lf 1269787)) (node (lf 69823216705567) (lf 1008900881645305900) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114603727) (lf 1130485979237498892) (lf 17114603727) (lf 17114603727)) (node (lf 3309861) (lf 7305586270103599759372) (lf 3309861) (lf 3309861))) (node (node (lf 106113677910173) (lf 16644104312) (lf 106113677910173) (lf 106113677910173)) (node (lf 47833655337027) (lf 981896874993221690) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941383) (lf 1130522264463933472) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 8560009907512451268628) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1269899) (lf 1008892084880637963) (lf 6051252716781923729434) (lf 1269899)) (node (lf 26941055131661) (lf 9371927859933582409756) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 8265096220299510841420) (lf 1695947) (lf 1695947)) (node (lf 17114800375) (lf 909808493555515400) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812127763) (lf 116557561364532) (lf 7969885242734605287460) (lf 1812127763)) (node (lf 105564995960976) (lf 1117012562409111592) (lf 105564995960976) (lf 105564995960976)) (node (lf 5973401673) (lf 1035947768177016922) (lf 5973401673) (lf 5973401673)) (node (lf 3318163) (lf 909823886718533640) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 981896874993221643) (lf 7969930297422576746566) (lf 18143888236565)) (node (lf 175926222913568) (lf 981890277923356724) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101272273) (lf 693635714730115092) (lf 15101272273) (lf 15101272273)) (node (lf 3457325) (lf 7453223273088327909388) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 774704901707366428) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 7114244154) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 1130517866820010022) (lf 16712016103) (lf 16712016103)) (node (lf 3506535) (lf 7969759133148945661972) (lf 3506535) (lf 3506535)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 8560081965106489327636) (lf 286725)) (node (lf 11208532131) (lf 774704903586414620) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 119853881704506) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084331) (lf 1130507971483648042) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142599) (lf 7674566195271317061658) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 10469851164) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 9371900864724097204300) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 693636807732150280) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 126452897726516) (lf 7305676356389798494246) (lf 12013707411)) (node (lf 3557187603) (lf 868392) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865737) (lf 126458870415456) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 104465953177608) (lf 3178761) (lf 3178761))) (node (node (lf 10477894764999764770828) (lf 13691314252) (lf 8781695123058330501190) (lf 10477894764999764770828)) (node (lf 106115691389089) (lf 13422362676) (lf 106115691389089) (lf 106115691389089)) (node (lf 17248821409) (lf 1130496974890811412) (lf 17248821409) (lf 17248821409)) (node (lf 3326257) (lf 7010528436916257636364) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335431) (lf 3187075) (lf 8781695095570539806740) (lf 1335431)) (node (lf 10773096719422698307588) (lf 85767678803996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638143177) (lf 918839884214009920) (lf 15638143177) (lf 15638143177)) (node (lf 69826438324303) (lf 138002669437008) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647185) (lf 123154362794024) (lf 7969741125347505913888) (lf 647185)) (node (lf 130303739076749) (lf 126450682724392) (lf 130303739076749) (lf 130303739076749)) (node (lf 8265082710607389065360) (lf 126457528238156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1121531562716496056) (lf 101165404733448) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 117108525670547) (lf 116557292929082) (lf 7969930279830390702118) (lf 117108525670547)) (node (lf 12819259559) (lf 864785693569187884) (lf 12819259559) (lf 12819259559)) (node (lf 1117015867454554312) (lf 137999850315814) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326223) (lf 1071965570347876360) (lf 3326223) (lf 3326223))) (node (node (lf 846764701413228684) (lf 119852807929867) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602263833815416992) (lf 119852807929908) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906709669) (lf 1130512368188047382) (lf 15906709669) (lf 15906709669)) (node (lf 3350935) (lf 5903633724897170210836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 9060024331) (lf 7305649325995941199894) (lf 10000375941)) (node (lf 22542605918217) (lf 109961632350236) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300426) (lf 139650862661696) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974931) (lf 1130534362313244752) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 864785695783780396) (lf 8560226086891635212320) (lf 1695879)) (node (lf 7449468967) (lf 12885426216) (lf 7449468967) (lf 7449468967)) (node (lf 981901281160872082) (lf 9371927890719907987540) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2105533) (lf 765702099425329160) (lf 2105533) (lf 2105533))) (node (node (lf 5972877333) (lf 954868683179196480) (lf 1044936280431722544) (lf 5972877333)) (node (lf 11585104751532957843482) (lf 9371900847131911159852) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869901) (lf 138001460477960) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 828743704692031500) (lf 3490077) (lf 3490077))) (node (node (lf 1302683) (lf 15033491552) (lf 1302683) (lf 1302683)) (node (lf 1745091) (lf 918839882200645690) (lf 1745091) (lf 1745091)) (node (lf 128108608643271) (lf 1130534358689366042) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293515) (lf 7674539170375017906196) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2751602697) (lf 900805692213133319) (lf 972878684648833046) (lf 2751602697)) (node (lf 90068884478223274941366282) (lf 954848890023739420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1144024264971305032) (lf 5436465227) (lf 5436465227)) (node (lf 1126035161941164210) (lf 1044912086343319560) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805715085) (lf 1116987274916986924) (lf 7305703376888051138596) (lf 10805715085)) (node (lf 35737416572945) (lf 1144030862041055272) (lf 35737416572945) (lf 35737416572945)) (node (lf 12618104419557713788950) (lf 15033172054) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17249018081) (lf 792726996127137800) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590831888008332066826) (lf 981894675969933323) (lf 1044946176573243466) (lf 85232590831888008332066826)) (node (lf 12953575583) (lf 11543593004) (lf 12953575583) (lf 12953575583)) (node (lf 123159933730974) (lf 1130496974353940492) (lf 123159933730974) (lf 123159933730974)) (node (lf 3309863) (lf 7305604284502109274124) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 774704900767809564) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 1117004865827602490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 138001058660388) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440987) (lf 7674584206371291693076) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3342703) (lf 936849887495585812) (lf 286731)) (node (lf 11476983971) (lf 774704904928591900) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 15033172026) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176133265261609002) (lf 1130531061228175402) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 95118293082253) (lf 94560953106443) (lf 828755800259641370) (lf 95118293082253)) (node (lf 97318390292621) (lf 94561490010152) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 112157300277324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583256) (lf 765694402843820040) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 136348502523956) (lf 7674638259462424887334) (lf 14161207443)) (node (lf 1387172460461703188) (lf 954857684640104492) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510288969) (lf 139653010145376) (lf 6510288969) (lf 6510288969)) (node (lf 3326217) (lf 118759604551688) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397525) (lf 1117004867103031372) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557171377) (lf 1008918473160097844) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214162190496) (lf 1130514567077117972) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3473717) (lf 8560054939110678544396) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3416479) (lf 6125039690877872898070) (lf 1597579)) (node (lf 94569074278532) (lf 85769020981276) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 9150539929242110165056) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584176538181550126) (lf 1130512370872401982) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647199) (lf 9329000488) (lf 7674638256163890004000) (lf 647199)) (node (lf 8707709976289488486540) (lf 112155286781992) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229187940496) (lf 139651667968076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007723) (lf 972862187813158920) (lf 1007723) (lf 1007723))) (node (node (lf 116558702747794) (lf 9328836666) (lf 7305703380186586021930) (lf 116558702747794)) (node (lf 855785096216887446) (lf 9371846803936382615596) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696388745191374922) (lf 137998104625160) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293463) (lf 972891874627551240) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 704523) (lf 2214846491) (lf 2214846491)) (node (lf 1630403) (lf 139646433148980) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1130491477735243802) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 828744804740546580) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1220741) (lf 1105931) (lf 7305658333195195957270) (lf 1220741)) (node (lf 57727112241161) (lf 918820091662532636) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162635) (lf 918844282260521032) (lf 59928820162635) (lf 59928820162635)) (node (lf 679987) (lf 666609712007053320) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 954857684640038923) (lf 7305658340891777351716) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 13422362664) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 9371954912317672259668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975227967) (lf 936838887815544840) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 2214764553) (lf 1008911878707740736) (lf 7969930285327948841008) (lf 2214764553)) (node (lf 12684992669) (lf 1116987273641639980) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 138002668584968) (lf 6510321693) (lf 6510321693)) (node (lf 3244321) (lf 7674512144379207122956) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 1144037459110920203) (lf 1318945) (lf 1318945)) (node (lf 1745097) (lf 105560230330426) (lf 1745097) (lf 1745097)) (node (lf 131407277777063) (lf 1130500274231050272) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 6272613642368306118676) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605864921497911300) (lf 954848888546885643) (lf 7453376400973216923670) (lf 79791760605864921497911300)) (node (lf 783720904639398026) (lf 1035913683047989276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 9150593976835685220424) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 738671705165299720) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 9328607284) (lf 8560081973902582349860) (lf 14027071633)) (node (lf 11215908654132681310224) (lf 704552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106603593) (lf 15435874390) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 909820588183601160) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 109960491778120) (lf 1071975470918910040) (lf 120407060603027)) (node (lf 17114325151) (lf 139649520484396) (lf 17114325151) (lf 17114325151)) (node (lf 139652608147614) (lf 1130512367516958732) (lf 139652608147614) (lf 139652608147614)) (node (lf 3522857) (lf 6493974566855176880140) (lf 3522857) (lf 3522857))) (node (node (lf 1008911880453079196) (lf 85767678656540) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007083520195) (lf 1008922871206674490) (lf 127007083520195) (lf 127007083520195)) (node (lf 1908841) (lf 1130534359360454692) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 7674593213570546450452) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 7969849205141493235732) (lf 548899)) (node (lf 15235113123) (lf 981870486713958428) (lf 15235113123) (lf 15235113123)) (node (lf 14027399367) (lf 139646433312826) (lf 14027399367) (lf 14027399367)) (node (lf 7315742765) (lf 1130512369932877872) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552966797) (lf 9328607272) (lf 1044936278955327514) (lf 112711552966797)) (node (lf 130303739125925) (lf 1035922479140667432) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858317001) (lf 8486484170782192386124) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905775456441) (lf 891795194289242120) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 105562176487482) (lf 972878685722574886) (lf 1220629)) (node (lf 12416606375) (lf 1116987273641361452) (lf 12416606375) (lf 12416606375)) (node (lf 136904298930389) (lf 136354877866086) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260685) (lf 909831583300042760) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186389) (lf 1035944471588290644) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197695665) (lf 1117004865827602484) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859779) (lf 1130488178931875862) (lf 1859779) (lf 1859779)) (node (lf 3391803) (lf 7674638245168773726220) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7305631311597431685142) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 864776896133988380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 981890278997311552) (lf 58829979607107) (lf 58829979607107)) (node (lf 139654017630414) (lf 1130534361105285182) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1302673) (lf 136348502523944) (lf 936849888300892192) (lf 1302673)) (node (lf 3288719403) (lf 7114014760) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 1035944469373567060) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 792721498568917000) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 9329000506) (lf 972878685991010346) (lf 1237015)) (node (lf 1107989974287171734) (lf 112161729380396) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12765696388194831515674) (lf 137998775795720) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522841) (lf 1071984262045827080) (lf 3522841) (lf 3522841))) (node (node (lf 4228112411) (lf 139647037456470) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 1117012562409111604) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 1130500273828397082) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211591) (lf 8559964871516177481748) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 774704907143184412) (lf 7305676347593705472022) (lf 188423)) (node (lf 57727649128457) (lf 918820093004709916) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 8043735289215570313288) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 738667307118723080) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 981879282806915083) (lf 6494019616045590200356) (lf 3288473613)) (node (lf 16040452267) (lf 112157300195368) (lf 16040452267) (lf 16040452267)) (node (lf 14564368595) (lf 1144030862041235540) (lf 14564368595) (lf 14564368595)) (node (lf 14093884496544902529086) (lf 765703198936973320) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1261056276323024916) (lf 12886007872) (lf 891817192172601406) (lf 1261056276323024916)) (node (lf 69823350956091) (lf 981879283881033772) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101288655) (lf 666609718516678668) (lf 15101288655) (lf 15101288655)) (node (lf 3178789) (lf 6051207673089068548108) (lf 3178789) (lf 3178789))) (node (node (lf 53330676293661) (lf 868363) (lf 53330676293661) (lf 53330676293661)) (node (lf 1745029) (lf 13422362682) (lf 1745029) (lf 1745029)) (node (lf 131407143526599) (lf 1130514567882424352) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424597) (lf 7305631310497920057364) (lf 3424597) (lf 3424597)))) (node (node (node (lf 352267) (lf 981870486713761803) (lf 7969930271034297679894) (lf 352267)) (node (lf 95668988559498) (lf 8486484144393913319452) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712335) (lf 136352864600136) (lf 1712335) (lf 1712335)) (node (lf 8523800679) (lf 101165002031112) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 109960223064116) (lf 1044936279626416164) (lf 1543675923)) (node (lf 105564995961004) (lf 1035947767908483112) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769431) (lf 16643981398) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 101166881308680) (lf 3227907) (lf 3227907))) (node (node (lf 981870491076804746) (lf 954875280517398604) (lf 7969930293024530235454) (lf 981870491076804746)) (node (lf 175926223028272) (lf 475188) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401323098144) (lf 1130534357749841932) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260715) (lf 6493992581253686394892) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 10469310492) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 119852807929914) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500509225) (lf 1130507971215212582) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539297) (lf 828755799856988180) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 8560181044298291658772) (lf 1204357)) (node (lf 29140078338083) (lf 10469408796) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107132035271) (lf 109964048269376) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906480301) (lf 1130534360165761072) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980976582794) (lf 112159514787880) (lf 7969732118148251156512) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1144008871808172072) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 9371927886321861476428) (lf 114912724066449) (lf 114912724066449)) (node (lf 136904835801273) (lf 1044917583901540360) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5704491029) (lf 109960491499578) (lf 7969885243834116915238) (lf 5704491029)) (node (lf 16577454265) (lf 11543199788) (lf 16577454265) (lf 16577454265)) (node (lf 123159866671304) (lf 17046683754) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211535) (lf 909835981346619400) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638221) (lf 14228217940) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545776) (lf 1035944469373550644) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638225061) (lf 1130496975025029142) (lf 15638225061) (lf 15638225061)) (node (lf 3522875) (lf 972878683977744396) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 8781370837496880168982) (lf 2483101701)) (node (lf 15503515811) (lf 900805693153017884) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 1035933474525855808) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1144045712428351662) (lf 1130534361642156102) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433739) (lf 94567328546860) (lf 7674737335355692335136) (lf 1433739)) (node (lf 3154468903) (lf 918839882200645672) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 8265123246295321624660) (lf 14295916739) (lf 14295916739)) (node (lf 2105595) (lf 936836688792256520) (lf 2105595) (lf 2105595))) (node (node (lf 10671546515) (lf 136348502523962) (lf 8560262121186212380714) (lf 10671546515)) (node (lf 34638576050203) (lf 8265096202707324796972) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 137999849668616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 6051198665889813790732) (lf 3293467) (lf 3293467))) (node (node (lf 12819112095) (lf 14630469639) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 136347495776308) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 1130514567479771162) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 6493947549655459119124) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 85765799510027) (lf 7305703369191469744150) (lf 1368199)) (node (lf 32438747504683) (lf 954848888681562140) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432077) (lf 981894675970048072) (lf 14027432077) (lf 14027432077)) (node (lf 2056371) (lf 891789696731021320) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 94567328989228) (lf 7969759141945038684196) (lf 5435957257)) (node (lf 1450033) (lf 1008922871206674472) (lf 1450033) (lf 1450033)) (node (lf 118761551708308) (lf 14630469718) (lf 118761551708308) (lf 118761551708308)) (node (lf 9445881521099734106302) (lf 936839987327189000) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50029725442067) (lf 1144019866924613643) (lf 936857586492899398) (lf 50029725442067)) (node (lf 11732417495893935505438) (lf 123156845821996) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 17114603679) (lf 1130488178260787212) (lf 17114603679) (lf 17114603679)) (node (lf 3162407) (lf 7674521151578461880332) (lf 3162407) (lf 3162407))) (node (node (lf 123705863954589) (lf 16643981323) (lf 123705863954589) (lf 123705863954589)) (node (lf 56629748359235) (lf 1008918473160097850) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941351) (lf 1130534359092019232) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408215) (lf 6125057704176870785044) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1400971) (lf 1008892087766876188) (lf 6272613645666841002010) (lf 1400971)) (node (lf 24741897609229) (lf 1008892085552283676) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 8486457149184428113996) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 936830091722391560) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422740499) (lf 9060401204) (lf 7969930278730879074340) (lf 3422740499)) (node (lf 105564995944592) (lf 1144034160575987752) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120901719) (lf 126458467762266) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 936845484885409800) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 981896878281670732) (lf 8560226107782356140102) (lf 18143888236557)) (node (lf 106115691421881) (lf 105560230330420) (lf 106115691421881) (lf 106115691421881)) (node (lf 17248821465) (lf 1130488178797658132) (lf 17248821465) (lf 17248821465)) (node (lf 3178801) (lf 7969732107153134878732) (lf 3178801) (lf 3178801))) (node (node (lf 3422871587) (lf 7084324429206577840156) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852103) (lf 704570) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257865) (lf 1130522264866586662) (lf 15638257865) (lf 15638257865)) (node (lf 3309929) (lf 8560054943508725055508) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 855785094202769428) (lf 548869)) (node (lf 11476967587) (lf 8043555121041219354652) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 14630469690) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801067) (lf 1130512369530224682) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000833945388945089052676) (lf 1116978478555529244) (lf 6493992588950267789338) (lf 81000833945388945089052676)) (node (lf 11068532857727317475340) (lf 1144000075715657756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523156041) (lf 981896874993303628) (lf 44535523156041) (lf 44535523156041)) (node (lf 2039929) (lf 720658405899026440) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 1105972) (lf 8781415882289246978086) (lf 14161191059)) (node (lf 1466531) (lf 16643981352) (lf 1466531) (lf 1466531)) (node (lf 5973385289) (lf 15033253984) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 108863999754248) (lf 3227913) (lf 3227913))) (node (node (lf 10478164982626875818004) (lf 13690830859) (lf 8560262142076933308496) (lf 10478164982626875818004)) (node (lf 141300197744825) (lf 1117002666804314164) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709622460577) (lf 138001058529300) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375413) (lf 7305676342096147333132) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3219847) (lf 7305604289999667413014) (lf 1597575)) (node (lf 10773132750418740527108) (lf 981870486714007580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107668971721) (lf 112163071557696) (lf 128107668971721) (lf 128107668971721)) (node (lf 13503584176538450182190) (lf 118759604838488) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 253963) (lf 126452897726504) (lf 8560036935707285307424) (lf 253963)) (node (lf 6936768500368374268044) (lf 426024) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 9371981929517390020684) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058409375531192) (lf 855768595756695560) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 117108525670533) (lf 116553870163979) (lf 8560226090190170095654) (lf 117108525670533)) (node (lf 12013854871) (lf 105564659515436) (lf 12013854871) (lf 12013854871)) (node (lf 1794139) (lf 138001460928574) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 936859778536783880) (lf 3211543) (lf 3211543))) (node (node (lf 846763051944411276) (lf 119856096297046) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 126450683002932) (lf 1597507) (lf 1597507)) (node (lf 1908901) (lf 1130514567211335702) (lf 1908901) (lf 1908901)) (node (lf 3375425) (lf 6124994653782087483412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 94567060045835) (lf 7674584207470803320854) (lf 11074117765)) (node (lf 57727112241189) (lf 9150485866255372320796) (lf 57727112241189) (lf 57727112241189)) (node (lf 981896882577490058) (lf 7822338331533634011208) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974899) (lf 1044953869060997208) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 900814492802809900) (lf 8560262115688654241824) (lf 1433759)) (node (lf 7449600047) (lf 954873077803057192) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8486511196778003169364) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 792723697592205320) (lf 1941693) (lf 1941693))) (node (node (lf 2214780937) (lf 105562176667712) (lf 1071957878195994672) (lf 2214780937)) (node (lf 11585104749883086422042) (lf 1008900880974135340) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869853) (lf 138001997414408) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 7010429357724455305228) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 15033171979) (lf 12819095703) (lf 12819095703)) (node (lf 14295867593) (lf 954868679756480570) (lf 14295867593) (lf 14295867593)) (node (lf 128108608643239) (lf 1130493677161185312) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 7969687075554907602964) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899086345) (lf 900805696709787676) (lf 1044936278686892054) (lf 4899086345)) (node (lf 90068884532267570048622602) (lf 116558702215196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 981894677043822664) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 675621309442588680) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 1144008872681259052) (lf 7453277329477995986980) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 119852807929896) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12618104419557713690646) (lf 1117015860944044118) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17249018049) (lf 101166478606344) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897477251082) (lf 981894679258415176) (lf 972891881070067792) (lf 85232590957989897477251082)) (node (lf 17114341567) (lf 1116987273641803820) (lf 17114341567) (lf 17114341567)) (node (lf 139653010899102) (lf 1130500272888872972) (lf 139653010899102) (lf 139653010899102)) (node (lf 3326247) (lf 7674539165976971395084) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454609) (lf 85765396955164) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 1144026463994478650) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 1130512369127571492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490139) (lf 7969732111551181389844) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 972878684514615316) (lf 548875)) (node (lf 12013854883) (lf 9150359765465805717532) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 126450951569466) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176132714901618730) (lf 1130534359763107882) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 112710479126669) (lf 94567328481320) (lf 7010528444612839030810) (lf 112710479126669)) (node (lf 130304007577771) (lf 94561892663336) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502292496) (lf 13690912844) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988130267224) (lf 792716001010696200) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013756563) (lf 136348770959412) (lf 7969786164642314584102) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 94563771777068) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120967257) (lf 9372063005305799114848) (lf 8120967257) (lf 8120967257)) (node (lf 3178765) (lf 127555697704968) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 116557292945492) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171361) (lf 1035940071326974004) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859683) (lf 1130517865612050452) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 7010555458514021908492) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3441021) (lf 6493974572352735019030) (lf 1335443)) (node (lf 1368103) (lf 10469457948) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 981890277923536960) (lf 50032947060803) (lf 50032947060803)) (node (lf 110621361574202983892762670) (lf 1130514569895690302) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81605370723245044590002182) (lf 1105960) (lf 7969786161343779700768) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 116553870164008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 9372062994310682837068) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 1044919782924828680) (lf 1007707) (lf 1007707))) (node (node (lf 116558232961156) (lf 119852807700491) (lf 7674638261661448142890) (lf 116558232961156)) (node (lf 1107989974287270054) (lf 7822338316140471222316) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12765696388745191374874) (lf 81371712356360) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3408153) (lf 1044949469739221000) (lf 3408153) (lf 3408153))) (node (node (lf 2214846487) (lf 1138774) (lf 2214846487) (lf 2214846487)) (node (lf 1663171) (lf 1008926169741606964) (lf 1663171) (lf 1663171)) (node (lf 61029942616135) (lf 1130493676758532122) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522881) (lf 7305586274501646270484) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1351813) (lf 85771235426332) (lf 7674593214670058078230) (lf 1351813)) (node (lf 26940786647049) (lf 8043699236229295472668) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 112163608428616) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 675616911396012040) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 954857688331354156) (lf 7674593222366639472676) (lf 1187857)) (node (lf 16040468655) (lf 954875276826345512) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623764) (lf 126458065109076) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1720444884832141422) (lf 972867685371379720) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5972959253) (lf 1008911876090232843) (lf 8560226095687728234544) (lf 5972959253)) (node (lf 105565801250972) (lf 1144008871808516140) (lf 105565801250972) (lf 105565801250972)) (node (lf 6241820749) (lf 138003205521416) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 7969660049559096819724) (lf 3277089) (lf 3277089))) (node (node (lf 2214846493) (lf 15435874315) (lf 2214846493) (lf 2214846493)) (node (lf 1646725) (lf 12885426234) (lf 1646725) (lf 1646725)) (node (lf 135805324288199) (lf 138001058627616) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244369) (lf 6493974571253223391252) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138699) (lf 954848892238331932) (lf 7674737329858134196246) (lf 1138699)) (node (lf 783720904639398026) (lf 85769021210652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 126457259802696) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 747678904554258440) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 105562176487476) (lf 8781442902787499622436) (lf 14027202705)) (node (lf 106114751783085) (lf 136347495612456) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882133) (lf 1144040757645852758) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 972870983906312200) (lf 3187075) (lf 3187075))) (node (node (lf 711654513434574986) (lf 13422878792) (lf 1071984267011932264) (lf 711654513434574986)) (node (lf 1144019871287591070) (lf 116553870164020) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1843297) (lf 1130514566540247052) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7010483400919983849484) (lf 3162411) (lf 3162411))) (node (node (lf 8265006124671624773776) (lf 981870486713860124) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486189767) (lf 116555346772026) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 1130496976098770982) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440993) (lf 7969741118750436147220) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 8560145015501272629268) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1008892084880834588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 16643981370) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 1130514568956166192) (lf 7315497005) (lf 7315497005))) (node (node (lf 6346382602072256233604) (lf 105562176487464) (lf 8560262112390119358490) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 94565113888808) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573325) (lf 981896876067078220) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775325369) (lf 909809593067159560) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3556941843) (lf 105557411708939) (lf 1044936279760633894) (lf 3556941843)) (node (lf 12416606359) (lf 864785690750566444) (lf 12416606359) (lf 12416606359)) (node (lf 136903762026697) (lf 139653412798566) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293453) (lf 936853181466918920) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 14227767303) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197695649) (lf 116554004594740) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859747) (lf 1130491477466808342) (lf 1859747) (lf 1859747)) (node (lf 3440955) (lf 7969786150348663422988) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3359103) (lf 7674566193072293806102) (lf 1089541)) (node (lf 10847144907794660253702) (lf 864776897476165660) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99739700883462732043010058) (lf 119859653066816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139654017630382) (lf 1130514570432561222) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1433745) (lf 136348770959400) (lf 972878685319921696) (lf 1433745)) (node (lf 3288719399) (lf 475176) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 14227783764) (lf 6107586627) (lf 6107586627)) (node (lf 1007709) (lf 101165807435784) (lf 1007709) (lf 1007709))) (node (node (lf 5838659603) (lf 1105978) (lf 1044936280029069354) (lf 5838659603)) (node (lf 1107989973884518550) (lf 9150503889449974857772) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14698569931) (lf 137999044263944) (lf 14698569931) (lf 14698569931)) (node (lf 3195163) (lf 5534689831825006821388) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 1008926169741606923) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 15033172020) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780423) (lf 138001058578458) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227975) (lf 6051225691885624573972) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 85770967089180) (lf 7453250300183650320406) (lf 319495)) (node (lf 10920688686960707141640) (lf 112160655638556) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 15906480331) (lf 8265096218100487585864) (lf 15906480331) (lf 15906480331)) (node (lf 2023603) (lf 747674506507681800) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 1008900883591462956) (lf 828755800930730020) (lf 5435957261)) (node (lf 12819226791) (lf 13690830888) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 136353669906516) (lf 119311307530389) (lf 119311307530389)) (node (lf 141304358887615) (lf 792724797103849480) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1261056276323024904) (lf 12885426187) (lf 936853188446388286) (lf 1261056276323024904)) (node (lf 69823350956063) (lf 119858310889516) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114603739) (lf 666609718919331852) (lf 17114603739) (lf 17114603739)) (node (lf 3195173) (lf 6272568601973985820684) (lf 3195173) (lf 3195173))) (node (node (lf 6510092321) (lf 1138794) (lf 6510092321) (lf 6510092321)) (node (lf 954875284611940484) (lf 1117002666804314170) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 131407143526567) (lf 936836691678330912) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 7674566191972782178324) (lf 3490133) (lf 3490133)))) (node (node (node (lf 614411) (lf 981870490002604060) (lf 8560226081394077073430) (lf 614411)) (node (lf 1417261) (lf 981870487788011548) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 139651399532616) (lf 16040730831) (lf 16040730831)) (node (lf 8523800663) (lf 855765297221763080) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 116557292929076) (lf 1071957877390688292) (lf 1812111379)) (node (lf 97318457409680) (lf 119853881704488) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510288983) (lf 17046683734) (lf 6510288983) (lf 6510288983)) (node (lf 3252619) (lf 855780690384781320) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 112155958018059) (lf 8560262132181328658494) (lf 981871590588432522)) (node (lf 175926223028256) (lf 136347495383092) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401054597152) (lf 675621316220600340) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309867) (lf 7010501415318493364236) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 1144000075715117084) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278150) (lf 123151745466426) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1621353597059530792) (lf 1130512369261789222) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3359079) (lf 7453250299084138692628) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 7969930269934786052116) (lf 1335429)) (node (lf 29140078370853) (lf 1116978477548339228) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906183) (lf 7822338327135587500096) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 138001461477438) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 116557292929064) (lf 8560027928508030550048) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 112155286732840) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 8486511192379956658252) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315186392) (lf 720660604922314760) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3556941829) (lf 112159246352442) (lf 8560181054193896308774) (lf 3556941829)) (node (lf 12416508055) (lf 1116987273641410604) (lf 12416508055) (lf 12416508055)) (node (lf 136354476007636) (lf 139654620758136) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244303) (lf 936857579513495560) (lf 3244303) (lf 3244303))) (node (node (lf 103914386137229) (lf 1117009264881107028) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 116555346772020) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941731) (lf 1130500273559961622) (lf 1941731) (lf 1941731)) (node (lf 3244351) (lf 1044936278015803404) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 6125057705276382412822) (lf 1409392645)) (node (lf 15503581351) (lf 8043681221830785957916) (lf 15503581351) (lf 15503581351)) (node (lf 113813212455107) (lf 126456722931776) (lf 113813212455107) (lf 113813212455107)) (node (lf 1144045712428351662) (lf 1130517869235929162) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695883) (lf 94567060160556) (lf 7969885240535582031904) (lf 1695883)) (node (lf 4228243499) (lf 981890277923356712) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 981901274113589332) (lf 14295916691) (lf 14295916691)) (node (lf 2056429) (lf 972865486348091400) (lf 2056429) (lf 2056429))) (node (node (lf 86871553228934) (lf 136348770959418) (lf 891813893100847152) (lf 86871553228934)) (node (lf 32439015923739) (lf 954857686116761644) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020317460381850) (lf 138000118136840) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375389) (lf 6124985642184786214924) (lf 3375389) (lf 3375389))) (node (node (lf 1319071) (lf 14630871130) (lf 1319071) (lf 1319071)) (node (lf 14295834819) (lf 139646433312820) (lf 14295834819) (lf 14295834819)) (node (lf 108203214782563847118798886) (lf 1130517866014703642) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457353) (lf 828747003763834900) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1630343) (lf 85771235573788) (lf 7674638250666331865110) (lf 1630343)) (node (lf 58826892337187) (lf 8043735265026314502172) (lf 58826892337187) (lf 58826892337187)) (node (lf 15906480269) (lf 1008916274136924232) (lf 15906480269) (lf 15906480269)) (node (lf 1859795) (lf 909804095508938760) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 11543830572) (lf 8560054952304818077732) (lf 3288604689)) (node (lf 35737416622125) (lf 116555346772008) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 1144034160575987798) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249067257) (lf 972868784883023880) (lf 17249067257) (lf 17249067257))) (node (node (lf 50031738724379) (lf 918844284475113544) (lf 972886383511928902) (lf 50031738724379)) (node (lf 11732696719620923834398) (lf 126455380754476) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 17114554575) (lf 1130491476795719692) (lf 17114554575) (lf 17114554575)) (node (lf 3211559) (lf 7969669056758351577100) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454623) (lf 16644137080) (lf 123708011454623) (lf 123708011454623)) (node (lf 47834058006599) (lf 1035940071326974010) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 1130494776941264932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490135) (lf 6272631656766815633428) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1663115) (lf 1035913685531148316) (lf 6493974574551758274586) (lf 1663115)) (node (lf 26941055082509) (lf 123155772080156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 954875278302806092) (lf 1695943) (lf 1695943)) (node (lf 2040055) (lf 972858889278226440) (lf 2040055) (lf 2040055))) (node (node (lf 5570224147) (lf 5771788299) (lf 8560226089090658467876) (lf 5570224147)) (node (lf 1466419) (lf 15033172008) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 14630600794) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 972874282441244680) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 1008918475777507404) (lf 8781587036667273412678) (lf 15944730714125)) (node (lf 106115691421873) (lf 12885426228) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101272225) (lf 1130491477332590612) (lf 15101272225) (lf 15101272225)) (node (lf 3211569) (lf 8560027917512914272268) (lf 3211569) (lf 3211569))) (node (node (lf 6644097059) (lf 7379472334386467536924) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874311) (lf 139646433148986) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 1130534359494672422) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342697) (lf 828759098391920660) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p36361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c06d8d4ca51b0814943c04704594a0e16b807924f601743fb86c10d7a1acc0e5836f06e20c641948e4b074a033493a9283250e380c6d08e111b6e0b040d9807308c6015491980db1a854a2e6d981b31b394a1e70892871bc94a2603c819924454a1e13c8e02a50b0c64701473b90121cea941c3191bca4a06708824f1a85392e36086bd0d6602d40728e4aa4ff1acc1308abb0c422aca93ec6b3152e2a743108a94a4f7083413a527986e249ca8ecd1d905cd49de057871f24ab1bdc3b0923aa4a3072c066523f856e015c910c0af0e3e1bdc3b082328fef072c3fb4e2ba4aa1d723fbc7f71aa648846ee923f24a207a40cc8d931c56050c18d8daaa4a348849285275831e497a910cd53028e4882939c2e723b208ca938c8250eb9493e41387368fef1fdc93682cd0d66493c937c1cb06dd493e3fb924f24db1b0435f82ad056201f41699268a47f1fdc36086bf0d6602c405a80b706de0bc491f82ad24d70ac4934c20704e948fe3fb80b50d6602dc1b782f11c3a0dc405c80b104ee1b0435e86b5012203a407284451c8a37741d28d531c8248fc18c805300ee37fc15b82492455499e23d856ca4cb20943d95263904e1c72930c1bd0d660b341c4836e8fef1fdc715522d815e48b43a4525f8d6a497603d8172a45348a40be80791ae9496632e865100b6017419947f78fee496492dc6b3037a0e141b752599bba354c18d9257828e36aa920c1c316c51fde05b80bd2486383c3fb82cd1c3a09e46f6827b1aea011c04b831b1b5649040cc8ddd028e354a395c72b10121d8a920d2411b2549564128704a4a7112c21b52519bba0e14715524f870638aa921c07d2485493622a8444a4971bec3b25249905a2002923c2cd01ce0bda922c765015e1bec39152358d6a48d2921c2d304e149060a18d52a47f06ac35a81ad035e37146d5923d80f648d2054c0ab015248ee0fd8232a4731ad43599237819615b2910d2211b5548d60848176a4670b9c918c0af0efa48b6412871aa4571ad407182e70efa1bbc38d80af08ca119c472522982f205ec0be8d931aea488e022809691cb38f48ef8e408fef354c47287f70d7e1af432c8651244616ac350804f063636ac116802f0286364c913c4db025d488e47287f70d3a38aa695c05d05ae081412048e591ca34ac5b54e4b874a0dba695c3510d521fdc27485ed0da21acc5b646d18cde1b445b0d1990d1123964728b610d6a2ca44718b6516ae0f241e08d2b16692d8672585f51531239632c8e4b0ca223945958a9b0be62d8491185e291cb239435a8b5916ce0f241e092268fef1af43288e490fee48a4915869f1c962cac2078d52a45748ac3fb92290bf62ca4724922d1c8a0ff471e922580be4892916ce49245a159c71e522f804200cc116522d880a354a915c7f716d548a6914860116d51c0e41b8703105320a435d52298d7a1ad4328869f07920f045b38b5911ca489e59b8d2b888e10c472047f7a4421fda5b1c6b5152301ec0bb47f7a446392432c865106a236ac3fb8e4b0bc61ad43598a9109be38f40e58b4988fe15b2548cb490be22a423fbcdab1c9234ac35986a90bda466c5b49227165a17f45b185910ce21a2c40b87030fee16f426f8b4ea44f1acc72484f9169d466e337919aa44b0eb423f83f2a4470c647155221863638aa902c0c906dd08469028792841f083c1088664a3d30d2c8f4521f8bfe1a7a346c4cd0fae1a34380c701104148762a6921b83a615d290cc15f030d485e337878aa3e747cc3c9521590321e264168788a4270b741ba52118cf20f84271520f83960dbc906c0cb0ad5482e33f86e706721a8a3d3c7030f4d48263e9882d0fd91e2e35586d28dff1e2c1bb86ff0f55481e41b920590721e1a901c30d239b1aec8e6878aa403199c34651ff8e861f5640e87d48fc31f8441c873ea3fb1acc33d86dca3f703b41d251f98f1e0564399c7010e6547de27d8f20a3eb20e43f051f39072205a8f8c1e50b191f6e41c87daa3df1d0c8f6c81d0f1547ae04781e3034947a60f0808f034909b6169826ca3cf0b4413747ef8ae612b640d881d0fdd128e25180b90959479636f86a0a3c719a427684b10995478600e803107ad0a46103829104d9477e03f8479076a11228eed1dd1e5a0ffc79046a78dca1a9a8eed1d11e5e100c78f51db85d247663ae88250ef9475e05a80b90ac9475635986e323a70d2436451d188120ff479151cf80be0fc22e7c8090e5517162e285cf0cc9473640e882e841708241058664a397017c23c83f0a39301fc8e3c47b0891471624180cca387041c26251c188ea46fe0df856483e719f435241ed83e602d40f651bd8cf61a8a8ddc583237311d425551b781d60e4c17d458b8b161b228dac5810d9146ce23a84ab016a15a28d7c07f075e46ba2b3c47300be10541d683f28ac7159c0648562a36306fc2c184750ad146be2298471088146b635d8375105620b43d451ab869a1b228d4c34b0d91469e2a286af0862184c29686bb0fc2469641c8828a3470b5413851a18d761dec4078830a33f1abc29a846d0d9d46763578545086214ca24cc499094203328cdc68b0da2466640b9197907220da8cac6670ce613f43464171822205c28c9d193199213bc672519389ea140465b44bd897a12fc01a51918cce1a34323830aa31f15048c6c6af096a14b2344c6670d11) (ReplayFast.packedGroup 6 0x4c6641c8837242d029e0538a98a62b36cc3048dbc814f0b7498a8d69014e37cc1248d42a62f0b6c989531585b61acc989c4830c754c3e07d927aa61311dc0665305856a0adc6f75301890615a2053c0a705ba366c24180a705ba366c977c2db25d31acc31d52e58206490291fc2050459488e05a80bb244547668ec923f1ab205ec6ae523f830205f46be51d99afe36b40bf8d5e952f19ac54b488d817218ea053d1d9014e0b6c92d924325d2223400e924125220c6c972923f04924be469c8d35009649f60a08d32911b0c6c921888d24824a4405382db24b64ba48ec92e524fa48fa972cd3f25c349dc6e5523f85b61acc0fd92e1247d223605382db0d662234064863a911b00bc05382db24b64ba48ec82b700ae1acc1b78371045a4be4446923325c3118c31d51d9814e0b6c92d82b724861acc0d580a11bca0dbc18d837125522d8c017801d045a4be48ec80a8a5bf37540d78da6952f0c0497740a7814e2a5c93ec24904964be42d38d50814f1bcc0d587f7056e08bc02b92430d6a196432880a71bca182418d92a916c600bc00e822d25f249f2954d2e51b2a06b46cb4de58356372c0d681af1b6638446ce40a78de6029c05087f724860c6c92d80bd019637949458d3f04924b826f2c2b7045e015c35a86590ca218246f2824924fb49f42d692518bd6477c8ed4de583561ad469a8d490366112469b803116c51bce16e86f29bc3099405792630ee11dbe412876e9603378496f8d648df701fc37bc3af08911bce58087f71b360c6c92886f308da11bc97a46f38fee366c18d8b0124a234d406f8057057635a49828d3f00ea02bc91c871d0e3e1c8c37986f70df61dc43b0880b2602092c6a882bb1bca0b849548d490c1218a42d685b91a8e4a0c19c81490c06107c6a752a98d6a1964328842b23be4bd42f585b9255137960fd80750d6a196432882650c1235248ef85eb1bc94c060fd807500ae0aec13b82650c124c0497a530580fa0b4c138827524da0a4c01781f525f2490491f80731a6d494606f8249260a01f4169827104ea49b4012802f00664904928930700e6051c6ca52518d6a118c234846d089238fc0749250a60b4c24982846d08de4c3c988c1471b4d4c3e35a91df261b051c6d2530b8d6a38248ef8e06a61301d493b53058492037c91c9277828e367291cc057057649da580cd9b00ae1fdc15d8d690d6a1964328923925d234e412493051baa477c2f58dd308de16e44548b01260e372c93f9230a60b015c15d807708da02bc38f86f70ec24c146e5930780fa0b4c13a81f5247d4c1602b82bb24754c0e0fd93018b7208e297fc8150ec14bf66ce8d85028634fa97dc0db01aa34b297cc243049234ea6f0c27f04f63782383c8150e0d4bd635a8d4923be351a6cdc31b1ad2366c35a86b325ea37240de923724b54bde3048df8a5eb051c69e52f38d6a11b42378df923be37da91cc1bd2472496a93dc055015e49ec09d52f181c602ba977c30b04220d0a976c8390f254bae076858703e1115635a807f23be11146b684551c754ba606f80db1a714b9e335830b242a1a2a970d24303862d8c0818d8524be05e415d92751aca00fc04292e10e214b960d781b31b594b8e3b892e1a52e0ba296fc2791ac14b7632e865124b60cca96dcdf90b7238da96cc8270e2148c691882e8a5af1ad46d88dbd0b72477c6dd51a58c9e1aec8d288108e071c0c36952d58cce1c0c90b52d3a58238ea968c0e9259f011c04b52cd838e4b02965c0af0e3e1bdc3b08236a59301d402b81fb255609943af92c7904e1dc2962c1e507494b0e02b92aaa58311fc95352a9a55234428edcdf91a924aac06d91daa57f06b40be80af010e1ece38d88250e1d1bbe01c875d00da08d438280150dde1ecc1f3524d88e2493294ac46d08de38da37ec7bd015e1bf4392475d8eba1d9437786fb0e0a1eec94a52bd8e3e02ba95dd28f05761ad49488db31c0e34fc2378cfd1822058495cc0af0e361c7c37786f70e0a1edc94ad29500d94ade05783e70e3e4ad640a87b6a5670a4c13852b18eca1fac3dd52af80ae01646fb52ad80ea0aec35a92ad08d2344467e8c1104c20ba43be86ef0e361d7405792ab02c236c2956c6b50d6637ec71d92ab08de1d9437d87bb07ce0ea49338e3ea55707ec11a524d80f21ad492652a984c23042953c6b50d6615b2952c02f04e94a8e1698274a46b49d46e64e4b8d6a11b42378e1723be3852708c07b246937963598b5f16ca18845b64d699c9649b492183191c060c6416b86c10d7a1acc6b483a524dd35a670887f71c960c6493682d70d6606f41b783291bca35a2950cb0504c22ada94fc0e308d24a626f2cda104f60b0403a805d1bca06cc94f529ba53611a46a6529f80aa035413d8371058201d494f92a1019a118c94c52a18d6a1acc05c81e70ad14a7e03f88dd0c12388a6f2c3711b6e2d8c92f801d005e05e41168de501aa0104940929d810a0b9c3889297904e1dfa708c3191c214a3603f84710199392e18c81cb1c951ca640a8728a5071acc6228c410c4230fa93dc729102a1c7a725c2d71c964a0c03c927b00ba1fdc36086bd0d660dbc0668371074a0ca493a928d04ee4a4494b8e111b420154231847525370aec9479299815e1c8c17587838df61e0a94bcda1036636da94ac00707cd4a4e3048da6a52301cc03a8db2a51f)) (q (ReplayFast.packedGroup 6 0x10d41344ab5956a06fc6e681c9028e367a55ac0c9018e1acc31d8ab4a5730954203929980a64ae255ad29927122ad49c892811ad24a640e286c10d7a4e940df8dad1b960e8419e93a717994ea6057872110121e841ae4ab5a5322ad49d2c1bf1bb92ad602981c527224a646b49281273e4e2455a93a5274f182406480bb0d6a06fc37b8dd4956b4a442b88ab5274b06fc6e54ab583560cf455a8771104e1c740579365837e4dba55ac26705c22ad294cc6bd0d8207349c880c90d66031c31d8d6907424a0494c9365179e31041309277839249da9b2d28106e60b849508e04a5334e4494080c90d66031c31d8d69273e1af436081cd074207140d58053274a4a443599299188a2f3c620862526ca38d29d2c37327474e4470f81471b454a5694a8e3d08d639029d0c71b015d387e18f8e1ea73f4dec15c8e04a73b4a446d981fb27294e6e70d85cb1c294e669cc82c5058e37d29cccdff058638d29cbc33d06c14e569228234a7271ad437b53918cba19440e5938f83920cda9b7c6b508da11bc9b7538d818e18ea9c5c6091c094e260df81cb1ba1204e41688130c9d4e1e0fd833d270b09dc1315383809604a29c0c0c9018e4ba29bfce0f247e37b29bec45908894dee15f82b51c254de62ef863ea6ef0b1c707537586e60bb29b9c5ad04814dc61b882faa6df37548ef8dd2a6db20243d0536b86e209dc1795263802e02bc93186f08eef1fac3bb4d878cba19440a681471b0e3684080926980b604fc0e3832e9bc7378c700807d24d14da60809366a6cb4d946e2523f840e48fa9b3c05b039204fa9b2c33d1c1d4d8602d810126c14d8e02d9361837604fa3dec7a50f794d7e1c182faa6bb01e41468270a6b710942905357859e18ea9a5c7eb0e791ece3d980aea6831c74057531b9c020cf4709528180fa4d3a937d35106f548fe03e828b04e5467e1c983309bb70c641d04da99bb636a26e1c04b247d365619e81629b031a1c19d4bbd8286361a5bec04f04592d5619e8262964b150425a852e903703ac40d48db8d66070c41bc2cd06dd206e708865d0ca249849aa83368fc7031c5cf46d380ea098a0b9c57102e63654708807b0d82197432886bf037249d499b86d306611dce3339340896f2d8c08181a882e715c470884b70ee636646ca807b0d6a06e40b9818d028636023b9c5710ee608b4708865d0ca200bc1029241066d1e56170837a8ee701ec36086b5003a012c023817502ee06e40d446d3866e4d3c15680eb07264d5225bc57100f62c143598219096e36540dc8b6324ea00bc5de8bbf043e2da225bc4b71b2912e61aa8374896f2c1412984b90cce4d0440d881d0f56093c10c85711c2201ec0e681b90ee62d8c93a802f177a4c7425b821f06f62df498d83931c0112de2b8807b043206e493a8b63005e2ef435a8b0504a612e43339341102e20e441b8819105a1f8c3ca866f007a014c3548b1116aa236c58d821b06020d0c1a3835b06b2099403284b689732c1412782190ae2384403d86a90d6636540e681b916c649d401787730da6087c5de8b6916362d9c25c833916492ef636086bf05620abc3d3c2c904e91b4e35486b3177e2ef45b9833916fa0dec1aa86d28ee71974328833124c24a0225cc3550f4d12de3b98771102a209c37a871d015e467c25b84b9002d1e9e1808a970686093c3d34d958ae2071468485709afb20b43ca4d098d8201ec35a817316c6040c0d480811c2235fc6bc814d1b2d1b4e3d487af105a1ec43ca88430686191c3694b9f816a0bea2b8cd370ae236d4582824f1b5e09542d38dc28ae334dc2b8932b0ae219743288b9f1b2a0cc41c981471b592e7e5cf8d7d00b6040468480c7027d34262b88b9f1afa040458286c10cba19449ab832f1b620e4c1228daf009604a40d280e7269515c658285711a1249bc9ab865d0ca20cbc6d8824d1b861a7419d5357863e36da937cd091b2a4cb40a382cb1b5a370607582fa8e331f443d287188ae334242b843f180be11cc1d683f09a131acc166926e8ae34d5c6e18b051b7215c49aa8db1048a169c6d74c0b8eee1fac38b45719b821acc35e80ef01d636fc6d6858d0ae2302c684835518714d66073829d05e54d5e32886bd0bda1a7c19d8db6a6ab0b2c17d52cf80f2039c14e92cea6a749846da5351a6761eaa5cfcdb71a6e2e7c582833b028605446ca8dc1063e1a746d8824d1b852e7e5cf8d36a69f08341688274973f36dc5828143029a36546d6831f072636c41248db4943729945cf811d1435299608d812114c94d362b785628df31ddc00b87eb0df14d2e14e82f6a6931a2c9a3c6bb103220b441553458f1a1dae407876aa45b48b40ec4ddb9bb6365c0a98d349bb7052c0a48d389b5336a46ed81471a9d1a3633384b30a12150c34647018e021f5a9a1c4ad0ae94d06337868aa67f01ec35a817702e61b04017801d020608b414e81a8a67b20b43f1533b903a206a391c723015d4ce66dc8e111b454cde930926ca66b3684999ce111b6d4cc63ef87f310811f4e41687d2a65f19ac180830ca65b19743288336a6570e0c6db47a786ea1e4e3d38792a65307941d05327a5564c962d68634a64719dc369532186020c2a98fce2f08da38d298ec07b04e609c401780c716c54c6e12d839324ea2c046b3827d1bc538460e08e10a51303949444d7f828e050c6bf92751ab1) (q (ReplayFast.packedGroup 6 0x37e46b183a902b94f1e02985b9048a4e526b0c71d104e1bc438d88250e1e01cc0298de91ac20ea401c815d82ba02129e2c2c700e606d402980af0e3e20543db80a30d6a1acc7048def27824f0e5a48e06a783028c35a86b30b724a4c70593bf88ea15b2724d3bb01463924959d2c125293926707807d269e37fc1a89399036a01cc05180530d6a1acc057871b104a1c149bf8e1d049239245a48e3c9c93028c35a86b3256610142008e491c8a11d42bd8568a56701f405180530d6a1acc0368039007a15b46ba8ded01964aca9bfc71f102a1d84707807d269e37fc1a8939900a64dfc12281f704654ef615c82c31be14eee35a86b301464ec255ace091b162ad29d8c4830ad94e9e3598c190c42304a9d1c5eb272316e4607535d85924d729c4d365010a10bc0aec15d002d4dc613d937126c937ce9c092611bb1366e6cd8df29c4338b41b783831c414e1605186b326e737d49b9836ea70301fc35a847101de48a69148448a6e70e0c6f94e358fee38d29b2c03901114a1e06c80db250e375298fc0b905f548e61249238a6230c64711530d81b611ac95c529388ca014c1d49292a59f014c949c40107cd359e06d80d11acd10ce21980aea52309249ca5287a4c2385a6ccc07d04ea009436086bf00fa09c413a80cd040e366293bc05303ea00540fd83e726e637e292bc47725d148a601380cca44709e405351d988fa18ea6d2c2db0c75366607482b09b2f01f416a827500661ad423e8448956b014c7048e3f00fa4d3c16a80dd15693656159863a9b1711dc6adc6b305aa18ea55ac275080237e410382c31bd202bc122803d08671c7c383806c81471acc06380c9038a10cc06880dd014635746df924d0c764ec2051c1bf01451be62c384aa814710cc06c939101460c646e740a3886603640688d5f01ba37649268dd527224a046e593811bba182435a8dd101460cf4602842f1b31028e21980d901a2357c06e8dd9249a37549c892811b964e046ee860901b6373405181c52522374419e81c91b2e03ec37c8dc7040a0a7494346f980a600f40fc86f904d110ce9c881c50192031c35a91d9086636ec8ef8d9f276110ce0df843323b207149c89281252206ac06480c700a61ad435981cb0392356c9c08ab51b2a477c9d38d8b0e6e209c38e8da5015d362e0b2816701f60cf46d14ab5a70207240e5843323b2032435a86b3274e2ad46c591df1b4b369498f833d1812301431281471bb9362e71e8dd3252a11a40be8454956b4e9c9c080c701924e448ec81cb1ab607242198ab5038a4a0494881ab016a014c35a80af0e3a209c39b87710f86488c6c591df245203ec0b4833d028e3742914cda31b4e10d49d54d8b9c5a0cf46c552239bba38d4914833d04ee05a400882628e4b1c940574433837e47649c880c9018e1ad40e581c91ab610cc6ca91df1b3e36940a392229b4b36ac2368da69b2b07248ec92769ab7356c15f82c11c5a367c71a4d5ba50238147038d9f26ed10ce21981c9039647640e2939125024a440d580c9018e014c35a80af0e3a209c39b87711ab6477c6cf93a71b2a058c00880fb04d24a4c6d54d95a74e072c19e93a31ba1356e6d28e071c5a03ec6ca44338392356c9c0843324474d946ee4433a3b203240be843308d211b422a9310886705f40af88e51aea1194219842d1c8a366622e8be09ab707240e5939125024c346ad8d79a6ee495a6adc1c9261a057c0bc91d9156a07149c89281252206ac05a80bb00a61ad4057871d104e1cdc3b887c32776362c8ef8d5b1bba4e246ea84350c1210e4133844b010609dc04e8d5e9ab7057c0bc81c9156a07149c89281252205ec0be81471af2356c9678d989b1705e46e9817b02fa362c6b692cf24464e146f353bba7224a04970530da3b24e4406480c71b3e49de9868dd291cb1ad447252579c0a0b0471a51d9a3b2072c9d19388a3b3031c55a835124ae47640dd9276a76b136c28e52778cba19448db8330a4af4e0406480bb0d6a1bdc9d851d9a7224a0493b91d9038a4e44940929124ae06ac029938126ee02bc38e88270ee21cdc55a80b5018e0cf40b1801104c609dc17b53a589b614929b8c44b088947660e2939125024a4492b81ab00a64e049bb80af0e3a209c3b88737016a02ec0bc9371274a47649da833d02d2004413182770092025a9dacdcb02f636129d2d371038a4e44940929124ae06ac029938126ee02bc38e88270ee21cdc9d2833d02d20044131827727694e960bc93a5038a4e44940929124ae06ac029938126ee02bc38d88250f9602d405d8e0b1b9610040be8d65008a026422581d309154dc69c89281038a4a449c0937724ae06ac02980af02be2ad439088090f424dc26cccd9d1ab63664911938583f24e129b8d39125024ddc0d580b5018e4dc29d2d3a5037e4e9a9d2d381274a4ec419e81c527224a0494892570356014c9bb80af0e4220243d08ab5016a031c940937726e34dc41ae53b9816a4ede06382f6a76b07149c892812522495c0d5805327024ddc057872110121e8455a80b5018e0bcc1b8835ca6d7098c9b5835ca767007c12053b1a7224a040e293af82e64eb698a8dc4a757182421e53a7a7224a0493bd2771b954dde15f9376a74b032405d86b508a6111292bd38108de06fc0e492571bb94de69a684909b3f1acc9bc4435857e0cf4009801502d2) (ReplayFast.packedGroup 6 0x37426cac6b31b29374671891b11ba137ce0ad81ad25520ca46e84dd3859a37ca6cfc6b50d6646c49308e309abf1ad45f3c07f089114a692c80cc82bb14ac32c86510d6611fc2418e3502ba38b42948e151ad237dc2dbc5eb04922c0c5828621161114a605186b3019614ac23f8e2102bb14ac2418e3508fe11d432c865102ba38c42948e191ad237ec2f585b904922c0a294c0a30d66032c295847502ba38c41b783831c49057629584831c6a11ec231807300a61aa4359840102ba0b045f38d5f1ad238bc69385290c12304c68e8161015e1c6c38f8825102a1f2c3db848d252611342db87029abf120c23a8be70a5638d40ae82c1080211ec23f846300e6056c02986590ca217ac6cf86091abe02bc0b08c129b3f028c0298e171bf24b6c12492ac97cf14ac23d8be71b3e4c447174d9f9b3e14ac2418e351bfa05726cfc46300e614ac2418e3502ba0b0402981611b0702bc6afc71b104a1f2c20086b50d664de25f3c52b02ba11ec06580a30d662f9c6af8e2f06de0e0c7114d5f8906194423f86590bd614ac71a80cb01461acc3048c0f0b724dca5f3c52b090638d40ae82c108c6032c039805302c202bc38f88150ec24c0c9c2415d890614ac0ae8be7250235a47024be7890611d40ae84010a5638d423d847f08c6032c05f815b0cb219442f58be704e209dc6af8161274e30426afcd2500e6014c6c18e171bf209249184d2585760b146f84be780a638046f782490b724aea0aec52b02ba4a049428e0482bb14ac2418e3508f611fc23a846300e6014c32c86510bd6367c6928be702ba4d747028def24c20b149e08de50df905762958d6b02ba49840d68d5e97cf1afc040844f08c21acc5f08be70c422f7a6cfc52b08c6032c03980a30d6605840af8d9f0f9a05749ae8e0506de0e0c701415d8a56120c71a847b08c635940ae8d629b3f14ac2418e3508f6118c7048df902bb0b140ae47cd8072113c0438711104e1f34724452b81461ad4359852b01b203746cf92d323624b046e9526788ea11fc71d4d9f8a56036406880dd1baa01e406d930f1b960cf406780a30d6a499c9a6937d1b3d4d3602e82cb0199499e23d92669bab1ad43598d712362357a6cfc3d90d6a196432886b31a4617ac6cf91b11baa37746e486092721367e71f8e450c12367a987c6b50d6637348d88e189b971ad435992772362372c9ae8d5ea4ef35c49ae8e0aa4cf14ac06e80d101b611d49598e3f1c3235c49ae8e0b1c830cf46fec6091825080639b87710f8608026cfc3d90cb219449d18dfa8a571ad435980a324ce14aa6bac07f272514ae05186b50d6614ac231856c9a530b646cf4bcd86e62f32691c6b326ad14ae6fe82bf036a01cc05180530d6a1acc057871d104e1cdc3b887c30a56348c10093c69a4714ac05186b50d66182c2b64d218d6635d2400c0530b5a4e54124824d27351b360da8073261d182e23f84831c7914ae05186b50d6615b46fe82bf00e606d402980af0e3a209c39b87710f86182c1008d291002017438f88150f6e1c6c41287cb067a032c23a8e3f080249dc13493a707ce12341d591a6840702e406582f684030cf415f81b500e61aa4359852b0a5210d4304843904d224d41338c150896185c00881f90406080413b86cd02c605e404191a51a42348c023809e9003182c30f83d91bfa0afc03981b500a602bc38e88270f861dc439b833d0cb219442f588011a4b4b6c60848018c3e19441ec86590bd60cf415f81b500e61aa42958529086a182421c8269181e099c30b81fb040608042db8d252349182e359860b10023904989c4831aeb0b6431d480181461ad435992371ae9182e9898dfd057e01cc0da8053015e1c7c40a87610e3a209c3b8833d0d521acc9e18df91c2e07ec124826904c64aac30a85910c1616ec400882d10761b3c55d53138d664f341658d75262639026bac05d1bfa0afc03981b500a602bc38f88150f6e1c7441387710e3620943e5833d01461ad4359934d252639242d6844b0862113c9d9893504ce15b413b80b90906026c6ba53cd8d664f0c72093cb89064d5a9e1cdfd057e01cc0da8053015e1c7441387710e3620943e5833d269a028c35a86b31c9210c4134856d03f6120c6ff534d81461ad4359856d256711d42418e449c931ad43598401269a122a6fece491bf91bde03f86b508f61bda724c6b50d66028c9334dfd81464eec9598e49058e06d403980a300a61ad435980af0e3620943e58dfd25024f0c948d2810d6a1acc94893c981464a9a948c4751c1610049bc4dfd9c920b1c0da93c502ba37f494853c7969238da948c1b500e64a449c4c0a30d6a1acc5a48df6a5230b1c02980af01461ad4359923700fa028c35a86b304e209dc5a4871b104a1df41638e1504920ba26fec2c700e606d402980af0e3e20543b083d91b0637e496d8e17049208da6c1c07300a602bc05186b50d660ea46b08df1246e01f438e88270de21c6c412870500e6014c13a801f005e07d41038ddf007a093c00b806d01ee10146c192271bf9358603e8053015e1c7c40a87b701461ad435985b9252615b4065847504ea38640fa929082bb01f40398053015e028c164923f26ba09c413a827703ea05749608e370e3a209c378871b104a1c3c03980531bce35b401e938882bb01cc02980af0e3a209c378871b104a1c3c6b0803d278e)))) (q (q (ReplayFast.packedGroup 6 0x107455a4d2790024e2440085b70f9601cc029852b273202bc38d88250efa23940ae86b50d6609246ad8d272596030c06585ad1ac62bf435a8621180a0d541764d6391ca09240398053015e1c6c41287051c7a37cc03683fb07ed356e400852b1c1e4c2c21593c49a4f01f469388e490034f240ae85b70a5611d44004d279b3609d2400c6510cb20f642f586b51bf637dc722452b8b6e1f2c21a80730d6614ac71d880126f6349c6ad91a51be9356e0398053015e1c7441387710e6e16dc71d88e5086a057435a833d126205a40b3801102f2098c13b827b04f2358c3598e489a4f16dc3e58073086a20049bd852b1c761acc8d28dfa900316dc3e5852b1c7620046ad8e049003367c2db87cb0a5638ec47282b91ab64c2c6f78d2707f601cc02980af0e3a209c3e185b71c7610d40ae86b30c7618d405b8801156b129c00a92528f9706d40d68dd08a5714ac3e5843526f623940ae807300a61ad4057871d104e1cdc3b88ab51bea0cf4498816902ce00440bc826304ee09ec13c8d639ac64b446ef4ab58e3e20543b0847700a61acc12493268f9723942db815d0d6a37ec3e58e308a5723940ae807300a61ad43598d9f08ee362c6ca8e05036a02bc693871d07f6209c39b87c3235e14ac31d8ab5016e10dc22584a69b3f23942db8dfb1c1638c4161807d05aa09d40da8d9b83ea4b6a601c2d31b312d4e6b48df11c3a1b0435a86590ca21afc1ec85b90bd633ec6018af5048a366c12d860904c2385c5a9924d0559366e70082d31bc5239621a85b7250a38622dbc5b708ce11a423293bb11c91f2e1248d9e8d5309246cd45b78d5210d49dd87cb1ad21fdc96985b68f971f2c9e44df3800a4b6a3e5d3bb0d5205746f992811c3e1ad471a8e2d1c0a477c3e54e1fa5021aa470f4df3a7761aa40ae847f1be54b6e0398053015e1c7c40a8761049208ca6f9c6590ca237cc71e52d388fe4f22967c4831a414aee35a86b3276146960fd8e49900218d26f9c5eb1be5360e19e92ba8d531aa49e44d79849248ea693c0730d6637bc12493251c451aa621a815d0d6a360c94084831ad21aa40da8e351c0a11ec3e5ce2f0c1233fa354c15d086a360c94084831ad235e4200807300a61ad435486b3015e1c6c38f8825102a1f2c3db8e4925760cf419f8e351a4e340c67f8491091a181c30286210a964b3c1f486770756469295dc15d255b1ad46034e498d6a1acc7078d0319fe1884949847b1c11360e1ec815d0cb2194424185eb1b0606d471a8df38d6a1acc6818cff0c4233f26c1c4350906349403980531b0534969cc8d250fed368e06580bf04ea09c40fa827724e5368698282bd1be1367e19e8ab0886b028c21a82cb1b3e118c6d08da325d2028c9608e489b47368423182cb07b211ac6d193811a464a526d1cd751c7d3686231846708d211944728d291aea38da6cfc4351b42368c0da8d9f1be5368e6d18da124ce4f22948ce3108e638b271dc477090238ea6d1c0a30d6a1acc2b68da3086a3684940815d00e6014c24187f708ea11ec7058e3f05824a426e7cdcf015d4a460578e211b9f375438e4da3a79210d4940807300a6120c6bc80af0e3a209c3e18da1086a0574039929108ea11ec9598e211c7d36869e484351b46498418c83291b42051c6e74e2187524eaa6d1cda31c4211fc7164e21886a4a046d18e1f82ba1ad470f833d180d387e23f8e069b4710d471081b50366387c6d14e21886a4a042418d7902ba01cc02980af0e3a209c3e192ad1c6a11ec71783a91c414ab621a9281090635e40398053015e1c8440487a10e3a209c3b8873701720b2c0ae9291067a05a4008936aa5231c6c41287cb2521361e05186b3059a0dbc1c192611b9d10d605186b3086a0b341b7838324c2361c6e75299857a48ea942c0a30d6a1acc9df49bb8d6a01f49c589ba9c931ad494a91af1c7510d621a93c902ba1ad432c865108ea11fc24192b324ce37ec2f58df78b7233f221ac4351bd3118c9e44435886a37d405186b50d6615b40ae807308fe120c23d8e2d1c6a38bc2dc83a9252638846f3c7b51bab209c3e14435886a118c233846908ca348c472443581461ad435984350ad935b603e82c90199111603f8444886b06d40ae807300a611fc241847b273202bc38d871d104a209c3e587c3086a37dc6fc8dff07523754724443580e606d402980af0e3a209c3e187710e362094387847b08fe032c05f815d086a10043058e371bce10ec21b8609000e35b221ac073036a014c057871d104e1f0c3b887370e36209438286510906196423f85eb08f603140ae8de91c6e379c21a84369bd301cc0da8053015e1c74413873702ba028c35a8de9067a05a460180f301f616e409f8daa9bd301cc0da8053015e1c7c40a87b726fe4f142dc923f25324a4c1228de8a4b3039c0664e2380a602bc38d88250e0a01b400293949c434eac21b8e05089e4d746b54d6d9c0e4d741388d6d04ee02226f3c2c3017202fc039844b089e35b49ae80491c0e4e1c04d4435836a01cc0298007086a01b47038245247e379a6ead3ab089e37bc9ae8d628a5706d40ae807300260ea40b4833d1569057605186b30a56057406780d901b6034406e8dd1261e3754166926106de01e46ec838308ea14a26fed2ef1c6916de32c86510d6637dc2db8e1482bb1ad435980a302ba15b26e8c6b50d66) (ReplayFast.packedGroup 6 0x59c18c8bbd02ce0c6403493349377028c0b392611a11236e0b382630f9b0c640348db684c7059c32e865104c618947088ab511b60e0c199462581b603640b3806926a636b2131c16701461ad432e86510d66098c159836f0c4a01ec708817725ba0ccc017838304ea3684970462582ce028c35982b306de01a46d882b7265636d2131c16701461ad43e6807b02ee00bc95182630f86059c034817300a61acc4dd87f715fa11bc23692f30c4618949858249157609848ed49bb84c6118c977816684c71f340b3880105a6098c03a80771c11098e03481730f86059c3e6880105a60b6c57e87f704c6182491c8df89003028c708816725ba34223e6c7c302ce0d440348db51b7a36c43e6846308da37f23e6c24900d236f403b816700a602bc983871f24aa36ca3e1c16700d2028c32e86510d660b341b7838326660cca0b3c06902ce4ce46dc86b500f6028c0bb81030286362239bc1770062471a37bc47d1a41059e37b81668c1711f46ba4167a776059c4dd807b1c221ad40518177005e040c3e193c882cf4eec0b38af52502239455a88e50d6a01ec0518177020638441ec929510021ad405186b30ada01dc03481731c221cdc35a807b014605dc081925f02f2182c3e68d7e8e6f1cdc6d54afd9c2e38043048e1c95eb4eec0b393990f962bd23e1c0cb04ea1f0a57ac3d90ca219642f5929500d21acc6e288e51b7a36c42dc8af518220d6c68b4af580ee01a46da80db1ac12ad605180d901b648d46b342638d6a01ec0518177020638446c281431b39059e034817301461ad435482631b7238d403d81770062059c30491c71c5d059e1318167059238124ddc06901464b046dd426384c64f222dbc6c10d6a16da472c069275d098e131860a8ddf01d493d460b819602fc034817301461ad423a92b308f636fc71f81770c1200bc13a8e0a84c71bbc06580bf00d205cc051860b258211ec13186091c6d1f0e034817325fa1f0c30488008f8736ac0a18d928ddf032c06280bf0d5201a40b980a30d6a1bbc7088177005e040c13a93770f9609042d6847b0f860374231815d1003369c0a18d8c8f97384499647c3836e36ac6d387378c123672377c06902e6371437792810e6d1bbe0348dc5058e100406e846302e636c42dc86ef0e6f11ec98a46ef80d2014c91f935d1b5e357412286ee8b6f01ec92f81770046040c2db80cc8d531acc9e545b781ce03ac0d44529a4ca1c1222ac4771a45059e03480a30d6a36e4702807b02cd098e03480a30d6a36ec7038167a54a05da0aec05300ee1bf4949406981461ad40ae8167019e036406d80dd04c611546b38dcd1c3201e492692870a521fdc6b48b531be238542398c031c02182457b8069049a1cdc633452985b611dc92d852888ab098c0b380d91b0d098e0b380dd01b6036498787c3014605740b380db01a2037413184550d6a1aa416593810f9638d471786090b6e2bda3e5c0a302ba059c06d80d101ba098c22a86a90f86033c35a833d126211d49a646a98f8605740b380db01a2037413184550d6a1aa46b58e351bea493471786090f962bdc3e182631c6a05740b380db01a2037422a8d6b249a38bc30486b500d20934633841d1c651f2e6fa8e350d6a196432885eb1c5a16e467d46a98d6a057435487c382ce036c06e80d9261e059c06880dd01b2372a22ac6b51c3238c47229277067a301430484548e6f107470d42638e6e11dc691816701b6028c35a815d01ba098c3548e128e6f059c06e80d101b6057435a8e191c6249dc354c33d156216de03281679bd2059a22ac6f71c7d10d67258e1c84c7386470082d51b31059e21a815d11ca059c22a87f71ad2349413186a900a61ad432c86510d662ac457e8af70c420984304925115e9098e21a816708aa35a469287f711ca16dc0ae807302b6028c02986b50cb2194435982630e6e300c6f7824915fa2bdc3108af50bd64b3494592ca8e6f16dc472816708ea098a2b3c0530492368a131ce0b05a6098a22ac6b3262e059a131c0a30d660dbc1b880531c1601f49a7924304ea37ec13b81f504920adc939416791ca16dc21a815d00e6014c35a87cb08aa4a049cf80af0e3a209c39b87710f86059c13188010ace38c471a8e2d23be38bc4dd8609275610ec009801508960594132817904ee09ec6b580e90139200613181670b6e1f2c039805311ca10d422a9281273e02bc38e88270f861c6c412870f02ba1ad44008e311c6a3884717807f249a11c49b88d6a9003360c1314567867a4ab2295c05d083a174c1fb4263a792115494085b708ea382a0b3c5b70f9601cc02988e5086a1154940939f015e1c7441387710e6e1acc16c852b02ce38c423b863f1a5216b42e68e2d257238ca0b3c2d90b6e057403986b5067a24c40b48167002203dc0bc826304ee09ec13c92571b1e35c46f58d21009602e404b452b85b24a043598e0b08ee18fc69485ad0b9a381c95c8e0c88ab16dc3e588e500e6014c2959399015e1c7438f8827102a1cdc3b8876110022ad422a8e311c5a37d412492ab0b5a159a22ac15d0b6e499c9cc87cb00e61ad419e8c0502d20044131827b08aa349c97b8dfe9a4f014c6bc4ab5900216dc3e5807300a614ac9cc88e5086a057405186b51a4e38c471692911bea38148ef8d99049238bc05b8567015e1c7441387c30cb219442d685e3272a)) (q (ReplayFast.packedGroup 6 0x4c8a5dec07d23cd09b603e826c852301f41484b9f81da46ea220c07f0881027e03c809e813701e404d444380fe110a223c07f088d090602e824084eb01f413a426f80fa09ba138c07d04e109ce03e82728dbb1acc36e453f8d6a14fa1f9c05f07e5026603c8098812f01e404b409d80f2027209fc05b027d05c603d817082df01ec0b7417580f605d21fac05f07e90fde02f83f68f4f01f43d34b5380d24bd2580c3b523952bf60348d4e95eb01a46a64ab580d2351a54ac0691a7929960348d3a937701a469c493380d234d2472c0691a65236e0348d2c915301a46a8481b8dc21b22400c6190d911f3622e84a68f971e343bdc80f0ef51f1e5328b728f8718741544771a52e1dc23d1c58323811e862c381ec8f3f06fc2bf81ea8ecb15fc0f643f980be0fe23b0c1bf0ad91c8634e85228e3f15fc38ec1bf0ad51c6e07684a68e231fac3d143a3a6961d921b0c2c3036a0cf491d83610ec220543cf439b87461b141cd460b8d6a29e222ac7a50f8d098e3db80af059a1acc1c18b9f06dd05ce03880d504fe010404240af815e05cc03482631a92351403b81b924be06340bc92751c2201a435a86b31a8234d497d8d2d1a660ae402a81b7007e11540428711104e1c7430591b11a991156034827704f64c7469f426382e638440348d351a7249f408181c516c502be0b98e110cba194405783310726206a057c0af04c505de157816781ce0bea057c721059601740b980691a9211546a980af00f607142b340af80d24a0469f846d057e384469a80551a7206c403b8167015e1c7441386f100d2384469a805500ee01ec35a81c5258205dc99f8d4701e6040c69d83a91a6607e4021801688ab01a469c81b100ee0b2c940805d00f61ad4359871b08aa1e8438f85ad0c7e0904064802f02ed1ede0348d428e431f2c0b9c57104c605cc94092cf00d235243908d528f6703ac16582f68f430b2c35985cd0c6d1cde05a80b90ad91c7e0348d3f02ce35346a38d51057e119402c83a907fe4ada38dc4811a51080603e91a282e715c413180691a9201a469e8073036a05cc9de873704021ad435991b10f660a4c23687a10d521c6c02b846d0d6a1acc8d8928f015e1c7c40a87b70f86039403486b50d6646c46a6805708da06fc9608d4703e20ea42dc83e70afe0ff46a747c380d2353435986bf1a5a11842278be306aa32b23d0c7370f411ece35a86b323624ef40da807306e20a4c23687a10d521c6e03e80691a7a4a3c02b80af25361c6c13b882504e61df410392f905d91e86149872180d2390469f4435815e1c8440487a106bd0a4e0348d528403080432e8651271d08062db86bd0d8205cc1d08737277a06d403986b50d66080435484350f6637246ee856d00ae4dbc03e80cb08ea09c46ec82770526038c6e3824324611ece9de86b50d660dcc3d9856d1bfe1964328847f0bd64a0a3d9c0df06e606d403986b50d661ecc236856d00ae01f4065847504e209dc149929f2466090c6f547b386e606d403986b50d6615b402b807d01964acc1388277052648ac1218dec886b1ad4359923700fa1b0435f926b04e1080635e86c102e60e8439b820100d2354c69f8d390c120cf45e64201a77a1ad457e8df11c024c6c21a8e1d1266301410088270ebe4b049818e148e6f1acc95d86f781924e32354c0691a81189639080ae8c17119497845b780d235220b9c65d0ca20cdc0e481730ae301a469b417382e6098e0348d4482e701cc354817300fa0b2413a802504e209dc9ae923f036a15c42db806904c635222dbc0ef08e60332131c0691aa611b469e805704c515c60b9807d059209d4012923f26ba09c413b86a900e606d494a92af00d23524131856781de112623a80cc84c701a469e8d4d1a7634b41618041089e035c3d9808882e702a43548173275a15c20b9c0690cb2194469e8d451a92354c19e8609258217ac9c88d4682cf01a469c80e11a9902a60348d3e81470b3c17d40698146059c131806905ae0ca4054817324c24aa423d85b682e702a403486f702cd02a6034816702e635a405180a900f60b5c02e925f0d660dbc35e86c10632236a0b9c0a902ce01a405182d706524a0493085b70c16120c3fb40a980d24a0496788e480d3028c35a80a900fe1cdc054807f0f86098c05080ab02ce01a405186b50d6636c46da81731b660b4c1b7827506e200cc2b3844882e71f0c0348db51b62092435a80a923be36ec2158263015a0284055816702e6014c32c86510c4a1fdc2f592d724fe2a54955926d0eba49342008dbe8c4b059c35982db23b102a60b380a30d6a02a403d8177005e4a8c35a80a900f6028c0bb801d005e38443e1816700d205cc9dd87f715fa182c93a926d014e08b4580460b84c601a40b98de50c124b7a054c7c304c60284055816700d2028c02986b31b6236d412480a900fa490c169827504ee0dbc0fa9278815309240348dbd04c6059c35988e51b660b6c05487650c7618dc3f58477090216b43dd8dbf252636ea131c16704c6189430587cd0def1bdc6b447cd9376098c0b386250f9a182a312c1670146036406e86251ba62ad2305c26300fe028c35a860b02ee00c422480cb1001182e13187c30d6a477c0b3806900a619643288db11b7636d412482b70c161fdc2f5846f0b724e74454930691b70e940f091c484c7059c13188db25ca) (q (ReplayFast.packedGroup 6 0x49960bd817d1e8d497e168820d0481495e165923ea4ab012404d42818cd61e2440282810621494e30a8261105249469768340a49b084c10a8664a47f08141204e2b9c560d3404c4de7816a12a221ec46b07520fac6f3843ca47703bc25446ed80ae07dc3764d9f875a367a91cc46d075216e41f5523781aa037c729523581d606f4066445788ae1b22915c39305e9479e07591dd837e03328edc2c905ed474623984a6867f1ac419f8812a39703ec0d9805526824af493d86f125fe0f8c11c51c786ee1ea43d58789267646428e0d319102d46f67a7814b1e6d46ee07680e51e9946c63048d28a35f00e422780869bcb09ec6f24f81856a0adc7c051a5809604ba6f2c08518161b4a004c46d0c120b0406b844f010e1c3c3b787b1087210ec00480151bca058413451a38fe220ba8cdc07d05a60332725d1af1e9539260878a909c8b013c01a4e418d0a19923b8c2b505ce1dc43694e3f88de16bc1f34e3d8a9215cc71dc7ed0fa6134a17ec2a101ce026a17ac2fd016e0bd271bd1ed0f5538d604a81a89c6738cc1d24ded86a237b2719cd750b1938c625884eb099921065e685750fe22102717c6e70d9104ce081816e825b04cc00e812c9c5b145470f463d890618f2715c0e9013538863eb882e9c3f12ec26e434586aa0d1270ec65f0b56013c1d883d68f2f1e5c8f6932e9bd713bc6f584cc9c3707941cf4e198b2e00d26f5c7d7104248023f2c07300ee37ac25987e51c2f1f542664e158cde4802709c2d306dd3836706830c9c1f165c2ca80349bdf15346f74e0d8c8e48026f5c5431bd5382e9a883769c0f078c0ee80cc9c0b12d429a4e018246062a6ffc4ef1be137f61a883769bf74bb439f4df98d7619049004df790520c0497683469beb4d1c3444df386020d1a6f8d347240137be039807103aa06226f6c1cd073d37ae25985329bd3015c3dd92b524964af400682349bcb01dc23687f29bc701e407280cc9bbf00741164ddd875a105c8e74dd9809202626e9c0dd01a2036c7ca4dd18752101c294c3e70a5201b2224c1bf01da11226e6c2b906e64ea26e5c1c1021205ba0b8c53902e1372616682f69b8f040c0dc818d02dd36fe17b80cb094d36e629385649b6f11d42b545db8baa176c33243b9862e0c8c1dbc3b9076e19926dace2b046936be16683831b4136b61d983d687230e641c886c89b5711cc1f94da7869a0aba6d1ce2b0465368607782fa9b3f10641f94d9d8b0607c26cdc80d1b3300bc0944d95871a1b226c9c7d10921363697f82329b17150437a4d89859e0bca6c3c2cf05ed361607784a69b070e241668dc09aff0cf40da81629af30e0c16682fa9aeb0b340e585669acf072c6b34d71809e0f5a6a3c4831a8d1e8e29387a29ad711fc1fc4d69856e16c43144d6785b647126b1c1c7066935861d68d5d88fe473a6a3c6db1a8d356e18083409aa718642304d5188e6473a152c0e503d10a8e15282a30d910e1e1c386c89a9f0eb48e74d498fe61c9438287bd1a91353634e85209a9301b41f2c00707c9351e16d863c9a8b15ec25546d98db21b226a1c74903b135061d683f89a7f162c0f84d3d85b60aae24080cc854f0aac36382a69a771b6c2b54d39863a199269bc0e908ba026a69ac77704c934ce35d87af06ed0ece1d983b10cc934b636f91bc9a530ad413c81f925c60992693c82f0fe215ca692c2b70486348e06a804104fe348a19ac101027d0cb619686570669348e038929c9a43015c9ca4d0980ae4b2a381c6ab0e052d5606992be952f01dc986415d88d605723aec0590eb90d8602b8360907301d45aa483585724dd2419c077275520c603b8e208d9b0b0c366482d80b24c0a415c6ab25a9209e355919a904b17b48ee481d80e24d9240ac2bd2591203e3588a96901b012c11646d18d561b42405c40b23a1202635a91c880db014c036460f8d5a183a306c6ad0c1914d635785348a631abc298452d8d5e14b20b1c07302c508ce02b8232811301c4044426580ea09920b2c07302c905a6039816887cf01641f3408580e2021221cc07708710f9602c83e487d701641f543e980b20fa211cc057047108d602b8234846f015c11b413b80aa04ea21bc077086d10ee03b843a810f01c4043430f8cd60c3a186c66b06190c463358310899f19a426744d38cd2134a268c66909a1133633484cc861719ac185426980ea09a221ec07708791a2e333868a8d9f1aac36743418d620d02299c6af0a6514be357852e868f1ac41a343458d620d121a1c6b106851a3e333868e899719a426546d58d561b52133c07504cd1cc640e8730900b20b44154741905a1d0200bc815002d1d6640a87588fe720949d046ed904a1bb23e0c82510091ec641287c08f5f1ec43d7479d8f621e723c8c7b10f211db63d8876c8e8f1ec43a347358f621cd23f8c7f30fe11f9e3f987e68fbf1fcc3ef47d78fe61f5a3a2c7f30e89200e40788028ff3203c3fc47c9901e1f223dfc80f0f7d193e41c864e8f4b1e9440647ff8f4a1ffa3e8c7a50fa11fae3f5880a8ffb1fac3fe475b8fd61d6a3a7c8090e9d1bc641386f08eaf209c3ab46bb906a1aea417c8330d7520ae41586ba902320c435d46f5905e1aea327c8110c9d005e37a80168de31bc400b46ed8dda005a1aec33d036a0afc1ae4cfb80ae4a62295c4730a55300e3359320964b1abc5924bcd8d56) (ReplayFast.packedGroup 6 0x30405981f101864294124860126660bec8575395a7264e2c06080b326ea4ddc36f869f241607c475f860126654e4e9c588912416030405981f12722030405981f11d7e27140eb8954a723017c02d8401271f41c40a390bea71b12c4265538b912225a4242805f0c0210a281fc4df207d4e1e02f805d1db64336866824f22154e0602f805d07fa102c76d537d8486091477f5379849222ba9bbc0c5018215aa448c0c126ee02cc0f893751122017402d802300324e2c9c3938d26f205240a78e8b1d32399c9be812f1d3a092c9c05379a71a4dd406280c11d7a4df49bc869ea71b017402d814b02a640b481b824d26fa40ea9c5c05f214a4e2c9c690c3217e4df4863931b0b660934453538d80b6051c9a79075049a4df483c538ba14a030c0598f2d1d7e4df49a78f3104960bec77f5389849205447f05387914a13dc45153859d1e05147395381818a030c0598969078e0bec2548efca14b017402d8edf20a2051c852537d818a02cc9be537f80ba016c9bf8e8b02a23e9a9bfc05d02960514737496992d226a4286896092d313dc27d8968a6eb03140609374a6fb18042555377867222449bb537b89be26aa9bbc0c501824ddc9bcc6df0ad54dde06280c10d464dd633d856aa6e73c340a48e909123031406088910ad54dbe9b5936f1cea016c9b8c1411d214dbe02d8eb726d74dac0a3814d1f594dae7e881432061226602f8fd51fb6251444c536584721cac09d53579d32050473e5353818202cc0f8834b03d522662038898a69f22940eb8896a6970dd499fc7af10854ce61218f009c6b0d3471a53358f120c32999c96903ae2502991c147029a3ec278fc9a903ae251a448d3230d3a224419c8f1ea14716cc7374f1f8cf64ccc851933900be01740eb896900d64c4478f8f2f266a3b7299cc0c50166250403584ab00be017478f8f2f26723b72851c0c1016607c406284ab21454ce62d9931b12a14cd62d9931b13854cce06080b303e2017c4528899112e075c9888ebd217a101c8624891a6461a7428b842111214cb6759824b1d694cae06180b305f5264e1268255214123a6492812111d1251602e8fdb1f9609347354903a00a39cc1268fea91df4a149974891818202cc0118019067207c40978891214623bc4c981d7128923be02d88ef2656240a477c05b03ae23bc995c1211f62051c73e50a380ba3af4851824d218922460118019025e030405981f1114a227c44b889103ae04847eb532984a63b72991c67b23ca4ca42139322a653031405984ab26474c3c99153279d92090c77a5325849209148705323818202cc0f8805b20c63c2c0a390b4a6430914797531b80be017498cc5930bcd4c5602f8f07049244fa988c0c5016612aa987c05d00b60d9c196530d824238c2985c2b71a414c1e3ae8234a60b070409f5303858a08d297ec48107e542c68588249214d4bee06480b903e14be622c8444a5ef03dc0bf8164a5eb1a0c36e52f38a722a426f2c33d04f64bcc0b1800300223792979c73d0e761ddc38a8839000a02126f2c2b51bc94bc60d980fb02754b561de8664a4cb0af411c51eb836e04ea7b7ce0b0d1d23de0ca81328cdb0d340d281a902062a42321c6730c86155c66e46438ce6191c32286670c860d441b5836d17fa23dc2ad89af135603345fe852719e219b48d38c8f0c3a2d2c7b785430a8e32dc538808f23d64b5454848f78d8e0d444d789ab0ab60334336ccf1234e323c24f88f706861e6c3f3852f0a6a151c2158a71011e1182321c6730c86191433686470ce233b44d789ab0dc2199c36e855d0ab6187c31980cd17fa33c48d38c8f25e21b1c30e8b4b24ca056c0af91eb14e14bc624f8cf10a4e23dc9328b4b01224b4637d846091ef149c0ad815f14e21bec968486b91ee215c090886a91ef047408d88f6a5df0174120802b01991f863f08188a5d31ba48e952e38c8a191c94552e18d8e1b0c99452df8d661fdc96ec2db0c6d4b6e3378688a5af1b1c0d281a3008a026a96ace07024a06a2969c34d0c3a025415652d1893e023c8f586c708c14b3e1e083cf00694b36024809ea59719ac94e52c98cfa4b0637386a09b6b36d403652bf8fb613926a9c07f00f2354a95dc551023a4a4295cd1a30ae94ade2a78df09307185c4c152b390321e2499752af861a4ab63c8882324014aae30988dca553154c2a3897ca54b01e403e861b05594a6e1a5807900f64a6a951cfc902fa3cf294fc42d085e498a7c7c27d04f23e3a94ed1cd18053f3640c8fbb8f12300a7bbcf7704f6438a7b5c07d1f763dac0be817f1f993dae7dd807900fa3d040bd8f6aa53707940d249838c2a260a306c2610c194a5603c8029003601ec94a452d886214b294cc503252f12cc2665295825e069a93fc07f00f649fa47dd295023a046c47d529590b604844375291896213c4266528f8a961bd2945c4cd250f0c34942c7910fb14a0e03c807b034949fe25d853ea4fb006c015822ca4f3170c33252658c2a09841a3860d10061e627ddc07900fa01ec7b0907d03023eea929c0bd01620bea6e8c46b1ba1420635888049fa7275c30a88e29edf1ac49294f639ec649947e9817f1edd3d8e7b190809f831e447e052778956118293ac301240549ce38084cc9ecf06040bd8f66a4d702f405882f69c2f385c37a52679c42132a7e0c8230d153d8e7e081811ec5))))) (q (q (q (ReplayFast.packedGroup 6 0x394c72a8e5f1cae393c7c081af048611ac91948bf8186009413b826f13a6395413c8e588827116c2bb8453210646d422e8577002622940618da1004a169c2f68583090a24dc45c826f0826274c4f048b9804600641a68128882726ac45f88b9265e1e3427d87bf0825278602d8e631ca6052472749d384f609fc762493780b63bfc75a81491d1d04c6061802300320094098834d04de237c06180c106de274c49b89e112aa09841aa8ee8a107030c06086b306de02ba7f2c45b094d3a0e91180a89a8b03140138d5f04c534be2a19296914b229400949b5a55a4cba4d8c027003218641eb48a58046006491345778aee271244cc34d11ad2126323830c8b6b017c02e911d2702446a0ffc1ff081610348c041ffa2f6103c8be401383fe004c02f8e790aee16d20ffc01300be39e40ff90190816406c02d8faf0afe051c7ea41ff80be004c73c805b1f5e07f42bd814b203507f61fd931080270fec06280b300261004203840503fa408c6a2902083fb004c2bb83fb03fa4c440ff45bb849222920ffc40103fd16d603588a483ff07fc2d38fe483ff01747f68245114907f600984050802016c0fe901f0afe4c8c7eb41fd80b615ec2c18fb3028e3f62009c3fb002622444b485231cfd004e02e8e6f00b6399c73a80c500a2420c73581af029239fc2bd8e7d1132119c1ff80e10d3a004c1f081fd0b6a07fc038807700e6393473d8e690a764be22dac05d1cde030c05982c3056e39dc9af8e7283ff06bc391924b047107f602e8e6f03ee03fe2d38e6c81fb07fc0fe864e802734c402e8e6f00b6399c6978051109226c499c89b505864af493d92b5002603f407f83eb0b7616d498a49b59d0634bc4da53398b720b1495e92b507d6004c93d53158d12193c40b50838afe160c73f83fd1cf926d673b88270db626d22bbc56f0aed3d961a581288aef224498a8891130a15dc1fd80c5016612ac2918f2c92d7164c2d5489ba6723b822f4c0c30166186c17b457792d617a42f6898507f6226c2028f650d1e20843f890830aed4d666ea875ea1070314059805b09563dc60a390749ecb226c20285e9130a0fec44880c50166017425591250b4e43f412288b49137224498a898507f60314059805f210517a62f4898507f60314059805f11363d942078f71210712ac8bd4f7191224e927b2c3fb11224c5402f88910a46460244dc405080e17a44c283fb1122031405993a50956461a2f4c98507f60314059889b0bd2101c25590209c7b1e2418845e9930a0fec06280b300be38f22f2c5e90ca6179244dc98507f60314059805f113638f62559018913726141fd84052622226c71e4f1f818202cc0f8489b80ba3fb42f6889107a2169c7f28245116a226c347854b0fdd38f620283fb262201747f685a71fca091471e889e9333067c04b49859332017c4c28f07081625ac8af49db93b6420c0bf8f7093b706040bd8f64930b122478f80c10166276c9a981f1072e26129a7c64d0c8e138a4edc9db08160fec448852327212616364861913094cce2d186c8a06b017c02d903502863f52993c66f0d9d276e44889db262b142c27989b093b7017c4cc896b1e41266644883fd07fe276c34788190fa64c544cc854923c626aa98ac48907a226126e7cdcf086d4ace1aa9216a07b135428d50338caa198c19b502d8182008c5484f1f818a030435986b50ad1394640c8e3b8f120c2a4e1d2b30d1d26a64d48e5302fe3a7a4d4c18102f639424b5c3fb128322442914897818202cc0f8936e912322449c5930f112e1a744a080c30166017c02e896b222622bc17d931492d7030c059805d08023b6445785a705f64c9a4a0d38b112e1a7498780c10166017402d8023003207c49b78115065a04bc1a885171236250499988f5128b1bfc997489980be3a041ff8e78912f030498780b303e24e2c4b589c3028e050c44b851709b6226244bc9c3112e25ac0a1814701824c3c05981f1271613a40118019135225840978945113d258625884cf0fa61fb44b049a9804600640978945114925862a48574912f25ac4e18143028e225c9c584e912c226a428b898f0a9238ec2ba4529802a001429449c3912225ac06e889701824c3c05981f12716031402f805d00b6270c81d9035205a15ac12684670b661d7411b82c5058640f436d90329387017402d802300324ccc0a68517025e3ed47d3824d269d25ae44b80c1261e02cc0f8938b0186017402d8023003225ac74e8e8b1d0e4ccc28b812f269e399c125824710d63a3c74482f305364d640d4496b912e030498780b303e24e2c0628f1f26ea15ac760805f1d72017475985b300b6270c011801912d6229c28b8995025e241409089449e3f225c98780b32716030c02e802300324ccc0a08517025e3a04737934f04960bec739489781824c3c44880c500be017402d93750ad6225c4e1c5e70bd2198436d8336928f017c02d8e9d07fe3a5244bc0c1016607c402f8897128e228c453934f07c24e6c4a84947818202cc0f8806b12a2075c78f89471385254602f8ec107fe3ae24a3c05f2739225e02f8897128e2544035939d8be60f84791539b881a43028f2c67b23c94dbe02d936ea61f4e2c960869d261e4dda9ccc61b23a94b0633f833925814e5630d86c8a717482c9c553938242134a9c5d39527264e2c33f88af27321a7c36f9376a733) (ReplayFast.packedGroup 6 0x3ad413f88d7091223221eec071080201749a98eb312a2169c6c68eb11d6a07dc15b824304fe08943aa92710dda0f7411a402780ce0be42008f5b05f215fc17c80670d9a26c428a8027018a100473184410b46169c75880670802017475981f7004e03146af80d7002600fc03884670d9a363429d8eb51d3e0adc8e54e6387a226c26c6c395067535360fb82b7048636344e949b187f635341fd84011362009c06280811cc6357c77b8f5b8afe254277bc3fb0a4a1a7434d895126a61b22731c3fb090a009c00c83d7136211824e5d1a30af126162bd8db892ff272c4c2897e939712244e2494d898a199217cc01302860be49bd80669283155c54842f98026050475f8afd0d9a045406080b305f207c49a98397070a1b241fd805d00b6250217cc3fb0026045436681411d7e017457e805b05f20e5c1c2838f0d9225064d8903309b90be61fd80670026050475f8f5b1e5a0be406080b303d225042d18afd0b0a1b224a0c46700ba3b7c0618025033a06441a68e631d5a09bc038803f01ae3bbc15e81fb23951b3600986cd1282050c0a28f0c92831b34033805b1d22101483246cd802604549b783fb018202cc2bf81f1261e148a2ddc57f112d0de622984a680cf1b344a0805f00ce3bdc1fd80c501660de48b0840d0df245721bccef70d9a15fc033805f07f63bdc02d86cd126e45742f684e900ba22444c289cb0b760de41a8832c86f3017c89f81cd22aa0e244a6837926a21a3a2ddc94100be019c1fd8ef70d9a24dc8ae898500ba16ec8894f5b8b064c42033c0670d9b004c4a0814300be016c0a8907080cf0fec00989411dee3d9401d805f156a016c49b8f710b4e1b340a1806720ba41147f29069209a3d6c8289035031e03dc813504d80b6017c02e8143209a00ec0598f8102f21e7a7c0c1f7056e3e046c6cd8d0e2540d602d805f00ba413415b83fb156a24dc83780b300a20064828818f206a409c39e873b00e606d43c1862508ca0ba4836827708b2026a828c0c1016600640f481eb012e026422f92e8a06b016c02f805d209a0adc55a80c5018601440128179031e409c03981b51afe059482a852725f209bc83682770532119491983711ebd3f9602d805f00ba413455a85a7208a07dc15b80c101660e140f4817904661d7c96c8f811eb6168c7af4f8184fe02127b8c14300be016c837840d20e53d961c9932a9ebf03040598f1f03d2162477dc19d0d913bde00989411dee045481a4ef7802605344a04ee98ade2612751c98510f139760608023032e05ba366c6cd00be4e1c72bc24521c91f3606280b30f9936560a08e949a8b060406980869283004c02f805b1d2a25040a28f209283017c4a0801300b63a540a0857f1d7125a64c289c49283017c1fd896912823c824e9c27f011124de2c393108bd317a445cd32b072b0e546ca48a58f220c42423ce752012100480645b58ce648022c0c0c50186009c6af925b015d15de200916685f3017c098882505f20ff47974131880a04c217cc05f104a3cc2098c401080e461a009c0c3002615dc45281310b0216d42008405108e0be48b391b70b190be61fd858100d2030c05980230032274c36488b91eca0be247bc1fb1a41211e0098577114a04c42da8405126e23dc203805b108e431c445c14720f1211e0098577114a04c42da8405126e017402d8d4520c241442d38249209222e44238f5f04fe222a6a2c013114a04c42da840511ee35140a390ae9a8b004c45281310b6a101447b90a526f204c249bc581126e01a41fd89d30d9124de2028407080201a499991868b6b004c2bb88a5026216042da805f03fe01a449b45b58aee2294098805f00b6160c2da938e909b0af496145b58262103c2bb858300be16d442690c093a703140598fe4909b016c02f814720e516d605983fb018a129c2bb8013114a04c42c085a708b616d445786cd85ba09249c345b580d21b2401180191eca017c02d932b029641722c0c5b50802101402d85850b023dc486145b58d9a017c0a581470b691b3602f805b20e2102c2c0906e8b6b161485f4131914a15dc009805f117e04c4412884d0b6a3c8c2d38ecb126e1ba499586cd1df1213602f8825117e274c7968f3108ce169c767893700ba3b7c0fb805b1d360144374858526563afc77f81af01c20adc121823325fe213495e49d380be209445f805b07fa3a6479789370b0a052475e4999a3821dca49bc58d266623de0118019033604a2098c577114a016c2c181311d223c340a48eb682630fec06280b30262129a3abc7570efd211e059801913311b3612188ae8827090c98541318826004c2bb88a50896114c22e845b0d9a22fc8da813108ba004c22d8577114a104c22584530d9a160419d87178cf61a7a098c0c111ee0314098856d09b214fa366c583117e1b344238716917f031406092a6908f0094974880c8d9b017c42391b5071a3c0477c84031dfd104e22d845d08a6112c2bb8013114a160c060805f00ba016c2d384130e2e211c8da837d071a23dc77b8ef91dae3bfc75a8e8f1df6396c75184df08d6034c36648479a8a1aa238bc37105ba1c5c1a482b08e2f22fc91b80c300b600941378847126e274c38b89e19d123b3c0a48eb08e2f017402d804101121c5c3c182e704863b7c75981491d15274e02e82b7056a3b5249bd23700be017402d80511cba)) (q (ReplayFast.packedGroup 6 0x41460ad8df2a09f00c4010812e893b1274066504d8dca1b227b2d26f24011a36090868c90271ab42c8867110263d92822c4b119b940e6358866b24e940d61aa877323e6356a816d32f242a1dca10ac215040e16aa74fc27500662f9a41ece9f1079409e2828c6a9fcb481c36a4f8f89de2ea27c0d2011eef20647b8c7890fa638c2728ce510d1d398e3558e629ecb20643454849900a1bd440c91ed10921a2a710ce2109a13d7e34e8eb69ebb18846374f5b8c423412795c621199d38f63108bb883ff38f440c4131826207fa53bc12314ed3c7e71b837a9bd712c46f54ef785e20ac2774c0c703e108466f9821118053aee8e092008b7b0f842de460f8b2218843074ea3818600d26f5c6731bd53a7e99d87729d0f2a240918cd69ccb47b41864e63900a20643b94e5d8d56201440c92da91eb004c47a4e5785920bea729c4d31c9f4a1418844ff89fe14042758c6283df06e40f74e31899a19341864df78d6237da715c6ab0cde37c26f2d3470d1d2dce35886ad16e52efe35586ad177d371627a8df09b7b0ae46f24993932642c26ddcf8f1eed36ce07182ec9b630afc9cb415d81ba05724e9c04113a5365e2a4930c9b1b150c94c4d4d81de47426a2c2cd246920e615f8838906b037c41a483388da20ca418c46b106120b6160882c904f199c4134413838a104a68cc03f1a892ef616791b696c304249824b5581b648da4d8c5491c6126560748e2a8fcb150c3f2481d81a220723bdc0730d6a01dc6de91df1b7601d46d992811b62365c6e286590ca21dea0bac6b502ea00c492e80c917ce070c05748b58dc622d231bc1c50c6d07f62e381fc85230b4c14847178dbe1c5a4bfc617255505c60e2817092d31b7c8fe4951875e110a4a3c5b9104922c603980751be50a1e4ea82871211204624182d501991dee2dc85eb139d0a1e335861b0d5a1844470881100e201d43bd8287043e22c249bc47f1bb924162fd86a10632178a46bc121252122e628a86a2916b0d9c97a48a381b6209244cc663066521e6074809c904b14a4983480b83f64992390c5430e411f368b2916f0c1244da390c5510a9e293a389c6790ce619dc68c46ed8d0a0fd2366c6850b261782098c131104907fe0988f2f10163cc2098c13103fd18de08892f28267071409946358a8e48622f4c66f16c21b3a2c0c5cb25f911461068bbc888343341248e56882711ec29d856885f318d4065863683fb194c32c865f041e0676165824080cf13c427b84fd199501460f592e903d100ee2a58450804f16e4981401380b60fec0098067004e00ec0288405080241d4988805b0076009c033801300a2101420090750b0603e60a6903880a3016c74d83fd1d3207f402d8e9b0b06010e0a78e868077016c01389330d9a019c1fd803b0086014407c8e87126e1bb474c9333128d03e602d893307f603140598401080e03e4252903720ee1bb499940f987f6031405984ab080203e402d8933206e117c37686c881f30fec06280b30956101c200805b12660304059805d209e40dc83b8f5d0b4e3c7c0f585e9208e0dc40bc8d2520bd0146009814d004e016c01d81fd12d23a62021c03b26a6016c013806700260fec06280c301660174028802505f23a2c74380f900863a6425287cd0896114c7278e97007e11ac1d48d450e1e1ec421b8527205a3a145aa82bd04ea3a32021c02700b6017474586cd00ce004c23389471dd203842d38e89008607dc2098e8f056e11047278e5d033a3a141a6817b10f111067748013030209fc44c8ea288271b1c02d893311710be69a9805b022a10040fe8412807715ec01d42978e261d64112419d81f202cc02d80510032397404d80971d0a11640ce80f71d2e3a1c1d481ad24c503e6061805b004a01d40388e8d1c9e0a5c137403b804e00ec02d8e99128e03e42d38e8881f3016c013803b1d321b344998067128e1a7400985e91d1e0ffc02e8e8b09d2014402181f7048622d442288a3056e0f841ed8673046a1a243af88170de21f6c07c84e48077019c013805b0d9a004c08a803b0802101c83b82f908274c8c81b42f980b6169c2c490471eca417c2d180db00b6017482782451266030405986c9071e07a47af81791f023d72013c41305f21b342208013004e1c84366858108820be42bf86ed26a64cca464c5430966132a390c69d07f6031405981431d7a15ec29283d10949110601382f90d9a019c009841307f6050c22087210a4615fc2bd8ebc8883110498d86970a4116062c089ba8883017422088c90b663b7449b8eb29193265409089048e43145444844419e5e24dc76044138282004a1eec6cf23324802013c0130282009a07ac1f70825009e03383ff08020fec17c86cd004e03d41ee872112a10f7605980190b024d4c37683dd0d92168c30d809b1cc90f762c0880081eb009c03382f90d9a03d42bf82f881eb100405980191376254472980f5013602642d1834d0afa1b2207ac40107f6254434e83d10a41009e033840105f2004c07a86cd007e035c4d8802707ba15fc4a88ebb089e26ec02e8eb30b46169c7588d4d11723ad21eec3dd0b023c7c9a986ed07261b2406b83ff080201742d185a91dc23cac7808ed1089e35321eec4011376254434e83d10b460f74220402785f2019c36689b107a2009c4bf46ed872e3c7a220c08112a2169c2f48eb10562) (q (ReplayFast.packedGroup 6 0x1992992c1d70f29272e2a589ca985b30b4764932521954dee287937aa813087c6015407866650160868664a80702dc05a836ea803450c879827922694ffe1ff840d1e0d4fce18393fe9c0f01740618e069a6f012469b48138cce204a8f9d1f30d1d30b661693f2a7ff0c2401a53fd88ea12929fdc2d904814666337919887bb19bc1ee53e5a7ca4ce2616c24f04863b62614cc2918594fe678791450492445a908c4b524214fde25e8035024a13729fac09508c137de3358df697a714145e95159a2b2450c1b990b686830d541a053b38a064eca9f9d109264a3bd29f8c04d025d4fbe33f93e8a7db04140838664a7d704844b053e986120cba9f3c1bd06dd4ade95b9109049a3bd29f2c1bf03454f8e0f881a0a64f3f343b94e0780b603041b7832c8cdb381c066808d0cd933be3388ceea56f092c12a8ed8a4cb199c27792b6990b2e4c2448b84907b20f49934c33a4ca3212616cc33185930a62848c2898c733dc27c8c76985313f46144c5b98b6141c2788c62887f10fc23053e199ae13c467a4c3389e230ca21fc6fb087e4722639cc7309f233ca59cc50909fa2ce262ec50909fa32da62acc550a0a13bc62e4c55996213e462a4c5b997213ec62d53df968613c45a653dd8cde19cc67b53db8b1a156c70353d98a8a34ca822c4b32089487e34285e299ab1aac3568cd4998733042a28c808e33006c097934a891f1c64247452f8a5e20a236ad33f0da9326e33e86e50a32487a641cc9b0a8615146414c9b9986153c64d449f893e125c06653cf83ae15d26e2c6671b894676356854523394cc699884e4964b4f3c5924ebb8cde3aea9ebc54917414afe95f8816a7ab47d4298448d81c61232918c0e3057648c29d2c15b2749134694284d0a7a714bc3c353d199f2150c6644af395a61514579522980fe48a27adcf5b1a194f3e0ad81a2a79b47a417b53cb8a922d029d6c54927591cd639a87f4a7931abc3568cfea78f38dc18653c5890625a224ec47b0ac9125624a849c8557017c155528782424a1a9e1c1a3034a4f06022812e98bf141c2788c5ea77f180438b5199a402466436a4b838a0e2e0a482c59312094ef63338e2a8a5f47d429753bb83ae4ae2636c01f18d9325e35786ad192d4ece65b84f318b14ec62448c58939712244e553afa72e14fa9d6c54119814eae01780330989472e09091ca9713152c2a48b88a75302e42b553a788f6110a9d2c11503454e8e2a78ca2a7434e7c02481a6a44f152c6404d8d824236326ffc509244531fe3398dfe98f704549cf4b9183ae0dea597d22718f52c4658886170c262cfa588cc7f0c2a2cba585cb0b17222c429cfc1a3034e039404d4cbd803e00cc1eb4c7b98f6152c2a08c7898f731ec2a28cbca73b19148fe4e418b263902623cc470a96315a6f8cdf90f220c2c32586471be12d6e5ad86130c2a2cca5adcca10c2e2d6a9cdccd10c2a2d0293bc4cb23231f643eb87911042464265fc6af0d5a32fa666c50f1999409e1708374999701e403f80b1017e49da636c02f025d13fe63684ff0a1e019c65c4c6d9996409c6364ccb9966332c27c8c5698db31b42768ce697631abc3568bb0a72f11ec2b5538ba7162a9a9c8c1bd03454e3e55385f517094e2e2f88bb89bcb199c6f24b918c2e2e429c3c54b0a822e2a9c0c0b1017607c4941537b89fa144462f5379817249529bac01312dd4d2e03d8079034d4d1e2cb8216a40719ac90153398346069c07281f09bf3208c6fc519d905247d48ce531b87a2254298acd1d0c2a2db2953d2a70c26185459a531187a232624e5c50d13954c3e2448c70a61b33fc30a8b56a60f346c30a8b6aa60b17ec352530383c20e8297ed34b0da94be610f830aa5e718545ae52db847a4b562f385e3258712048e745e989ea17a2956c20b045948d63579234a55720143d4837a92c313ac4b052a79952185c5b24a558a9a152c52a5299875e111a662ccc50c82192c95741ff83fe1a3a0c3c1d3030d399610f8e64a52f1a142cc8664975f2e342a28bae998b199c66252918cce37c2866c4890ae5337e337867319bd37d63338df49ccb19bc8524cc5a19a1bd43238e6481eb480410c81fe81bf037c07a4a17998a2e342a98a16998b152c2a68a12990b33142a28c8494c34a442a0854714c14a4665e854d14bd1fbe3f792daa3830b748e052678aa2499a93ac5430a9e2e2a266c121099949be09090a4a4671e4491952678a86152453952658a86153c64e525b8ce2433291bc6210cea1b3a91ac4b323f948ce323830aa44f150c2a78549192533a62778ce8a44704847c0521989d210a22dec5910c4216f270cc5ab07a63862903c6ab0cde43324e5c1d713951cc63d5873102b147f63349266a3a319a441787d711ad472e94388d6a38307341bd51b587764b52452c8a50d752c2e30a86131615468e23e85eaa30314040918f80a2f745bc8bd8a4b0a9629828bdc54d0aa631ea8b7c54f0a9215445285155808e026260fcc1f0aa628ca89fc5011f034b8c7c051138f1e1e443eb86bb0c921342866c66b1be1430e1da8479088542c633e85eaa14b07fc900508380fe12f426e83af024a00d2368ce3d0da141d603f9073875e00d2256c575095a1a22837c3491c5d25ce0098972a0db199c335890c9b8b19cc6e25069805e00c413a80cb17cd3a7e06380c91d3d415616981c306dd) (ReplayFast.packedGroup 6 0x5f40bc84d502e239a40a98fc6839f1454905418388e22542087c1cd0dd216342898515021e31d40e686e90b1a24dc26d85130a2a043c0c1817d030238ac5b08b2d1cf239f41ff8d7a8307060447281cd0dd2163449b817d02f2034c03886c925d2060c71581c516c24974293853b039e51c4596838d06fa39e473e8e7b1ce639dc02c84670752113c15c8dce850310047d74183830205f45c38bd7165651c4997838d0f0e4bb46f9827b28d1043e0c081cd0dd2163426d88e509aa144c49b828103061b249748435030223940bc8081038a2d8492e816f0aae14ec087846115e2314473c8e7d1cf6113c7208c9107c2329a628c181165b4c8c20081471f5d2bc6596808318a110d60c0817d01a6020403881cd06e23f0c7e28fbf00b2119c1c6837d1f7a3d8c15c81b10869060e14081cd0dd2163426d84d50302060c0be81791a622bc4a3788e51f464d9c08586830b3e1992578c6e90b1a136c2898d770ce6319457885f500d635ee2d18e809aef1844374858d09d24a42698cd311af6051c5b08d76a8df15742ab925c9c573f0c7e284011cd10a0633786ab0cce06040e686e90b1a136c47284e90306480471588190c221e249749473050251baa39cb13265e2c72a38d46716c23efaa37c08307a22e4aa36c26f1ce151ae0e2816ea8d33ef45b09413922a504c7394fa39f46051c7345467839a236aa32c0bf24fe15b2a2fc07500e63d823b8c1f904f21dc2a2bcff9089e3fda9efc6e50b194dde2c985fb0b554d4e99c81bb03454cd623c83b507f141d600780151a4118a630a8628a09314fc7d5c3af274d15ce23485729f03048499a4d9f82462cf62a88f80938b08f411649ab822a1372367c6710c421b3a1dec65f0a7e0ef49d349738a1e142459e48a396724f7a41fc7f9107d1f1602790748e1f1b9428c869e887713bca268e1488730adc4514265960a06e63098ad6811306e40b740098c120aec236844f001209ec0038005087209943bb87c48013113c13d86090576038c236800901121c3c3b787b104ce057c21d443380a610ca4adc07d00f20a9c44749258ba6367a48fc07d05a2033248dc4151ac103de07b81ad02c924560a681471f5523d6a2b87a881f303e44d548cb828e412244fd32f250a26c2448c0db00d903e60608891138a227c05981f128ca016c011801909ee03e47ec812f11960f3447a48cb89ee232c4ad893d12e6075c99783c70f1e262c3f8854b0ae9232e27b8013232a517c41087f1122a246c0eb83c7123e15d244fc0c1018a15949bb94671122241c4e28013113e246c49e919510321f4c6cb83cd1249227e37189c528c2227c4b983cd133d227e4e284f7117e016c8ca945f1032045407c81210f12387c9a98c03113e087c364861b1195519e44894658a3e518e1e68522a8c31524943545f8ce626d2a2ec0230032145c097513f8a9244faa2dd33f282951662a58804a8af35f41a1491f8a96247a1a1c30106854afe95f85b4a8ab22fc06080230d920d2c0b754538aa2134aa28c14302823b02327c6b10602193a939d2730d11513e2a7938ca89b2064a25c7d32719512602f805d00b61a149b58661066d511e9268274a4cf177c9fd4db3857636ca6d8c1b51b6129869338a6093a703544e94d4d883a3532895c61b225530563558c14a53f01dc94f4dcd836237329c4c2452711241633e8904a56316e491c92b1046d3c7e78f932ea88b0bc417780cca887151437a528791ae0c0494354418c221bd2a1fc04d23c204aaa1ed1e127e150ee0a390708d031a0431986dca873048c99751e38a9e478aa1bc04d07ad4c260769308a3df18d48f7932ea86b0c04957c11b255d50ce16791e6a5c31b841b486dd059e4b829e3d3c7282950c60ea854d0ae950be68d86131955403e8078f0d02864192a16c2b1055e0bbc13a4ef7811a3bda446c0b711194f8e03d8079016202ec9f153878caa195c0894bafa70e2ebaa15c2611ab550a606a8dbc8b2b16ac2ca83d6a46b150c91a4ea3817a3a8aa09c14d02823a3a930d261015d258e27e851112c517762ee8664a6e30d2c0f281a8988f311c2a4854f18954dae34285e69b8b152c6e25131897612fc548512b8b2e08a42d54215842a09d2774c0b71dd133be0d481a502064692389c71319dd3f961aa8fe5180543761918664850b098414248dba6d63adc9b88e74882301ac20840a78d52029c46d4e8386023a0a86cc22118053e5e10f9412982b1ac43568c1498131abc3588c0898033e5c600854517b93e7630b861517c13e5e2a0854b17b53e2e12d8d5a9f0b44d48a1827b1f3936ee6dd912b1f0a09fc86c4f7d9efa44c47cb827d21d53df67be827904fe3e2a7becf7d04f64372741c35506852abe35480af1d062992556caad0a9e2abaa13c2c904e112de36484b703495096164826e814f490c053827b0151508e1038272841308245be52e583862a426efc02f1bbd41ce45f81a5035201eca0d810325ca013483980ae9cbb199c72e4fd981f23f6473f81471f6503e6a1080f91d3550860a081431d7d507e16982749d07490c741541d8c120992a0dc033005e1ad45489241019250666af80aea4d349a419946ff8dfe0c2aa0bcf0d2286092488a50c785ae0902445d0c711163cc2a0ac35506ed504e8138e3718055046261816d281f4e9c29f540d8caa4b52a05c68527e6)))) (q (q (ReplayFast.packedGroup 6 0xbec1534a3d817e02f438b863a9453186470c49ff8d5a184c2a9880493db51ac29f481b8d66206a4e9c54b0aa628a24a3c2af01ce026236ac3550daa505208cc30502320c324a0c54d100924161aa88f52829232e29d91be913711746ec4207840e1f12442ca690242287a432c685066d21561808261068d1f7638a88b48eaf0db409f43bb877614dc5f34753865e0ccc0e39407027d1d46099853e8e9f199419285ea8e9b3b3420290f88e97186c2d547498dbe24144b44715890650ca384cefb08be186c92a42e785ce226c76842e785ce092412290ec85cf434c12791108013446c890910b00123e0a111c0db056a07e401e8279049e0b9c3ab82228a5b0dcc15c8d2289d71b1c0d244e78d6a1b22272c4b10cee2f342759330891f50641d780ae891712d42964487858608da22bc46f128d10b6241863888070b5413a4297852e43d48a28243222d0a5e14b8251048e442214bd0e10496432a0ecc6690aa220120b9c6e50a2a1a7a0b1c163223216bc89141638b6616c48bc410f821e3d2207bc0f71e7d043e7ea817d1f8503de7dc817d1f9502ae020827f052e274a01fc1cd0dd20dc42b780d3021e00fc26d80f71b520a040b1834b0d9216a42178403070605c40b98d2501561c54127874f03b206bc18c8e8a880700fc26d80f702c607346d486e906961634140847507420f345eb4163807e136c07b81cd1b52058c1f8c61b25d1058e01f84db01ee058c1f8842e850310b49b94163850203dc37481cd007e136c2c6810f0ade100c211816288070dc4020840304fa07346d48475009a2f5c094802f284a10b477341638ade0dc4069810f007e136c0e686e90b1a03dc1408041080609f4077816308ae051c0a491db1ddd115e22b91db1d19115e1b8815320f24194129838300da41ac38481b108ad100e069885110aa02146ba87150e9e07640d881af1d26054c835428182c603dc0e686e9007e136c2c6810f06e215bc0b8828107e210bc13f80ab13fe093c12884231d390fc601f804d1b350a06069803f09b603dc026810f06e215bc0d781d90e964b640b98d9b085d058e0e6803f09b603dc374858d021e15bc1fd816307e20a020b8c17102a6051c8304171890e3a3a0b1c3fb039a36a423a804d01a60dc45eb8b2b025204cc01780f302e206b40ec874b249e058c21694251dce0cf47824281850215bc201442f885e054c46540ab81a605cc69187150156115e3a781d8880701340698371026604a40b8802f035a07643a5875125b21e0c0b9845704e6314420142818502051c243c1491dfd100e2018153028e416222bc06b1bbe10be76781491d11100e76285a7080510b60a9814720c9100e7778eeb08063bc21eec2410642083a140d0611d1e101482e425d838a250207fd3ed025103de9b4803e810f0d2c0d2403f839a1ba407f814f007e16346328fd8807f03fc0a780d3021e02049b8803f0ade0dc40a0825d039e01c42bd893705022d849b3802f07ba06b40ec874b0ea21d2492792d90e2203dc04380850a4e112c13b8617253210b4785844f1e1110b62a2807106360c7c22b8f271e2e10b4217445780e2113c78e8f1508ce10be1ae842f0fe60d7c9de8884885f0acc161826f1da90f767548ea51d560164233831b063e3a9c75081b1058648b2140c0d3039a1ba41b8856f1d3224cc74a88db08ce0a040d881ad1d263a141be83dd1d2e113c2478d1887bb115c23d853b08890a0601f80d303b21d2c92792d9010e112c2278e9708f61114293853b25ee3a1212ec14d01fd059627c86730bea1a2490a92f881ff0734069810f0dd20dc42b78ca70b1a144c28a893707ba03fc01c825d03b21d2c96c80870dd207342c6893701024dc401c825d01a60dc42b781d90e964b64042806b02ca121c80c83df13d909760d681af1c562d841408fb082cb09dc22580530dd207342c6893701a601c41b8856f03b21d2c3a4924f0fe60acc5968b6126ce38ac01780f302c609bc0b2825d28ae149c94c4135a042100480e40ff821e073465386e90b1a144c28a83dd0ade03fc09a8e6681ff39f449b8e7907fe3a04233805901a601c41b88b6126ce38ac01780f3035a07643a58749249e4b643f98163085e021402080fe885f0acc13b825d28d904d608781cd194e1ba42c685130a2a0f742b7837101a606bc0ec874b25b204d473e89371cf20ffc740946711ca168c2d383951cda05cc73943dd8dd207342c6893709d202049b880d306e215bc51e8a4707ba39f473c8467085e399c0d781d91b261d4a217c9371cf2119c0698b6126ce39a407981ad03b21d2c3a9924f0fa2059424585270896113c94c8e7a87bb19cc43280d300e215bc01c81471a6207643a6874b0e924ad438392d900da021c1ee8a490aae28fc25a854509ca1f743ef933d10424634344844f085a10bc2f883e720310f763398ebb07ba385416388170fe61f6c23784e69a6319cc0d88ebb1492155c51f84b5257d329e65381470af631940a98fb2994f15ec6328e7f192305247334c658af6072426e84bf027d314613d82b505cd2cae1bf8b2a97af0e345954b8782ea15c2595c6c908b6361221ac2c30fe5043e08784db009a05e4099817d02f204a40808171886a05c2578c3a908d60f9a21ac15302923a120b8cead028e40a2087c10f02e215ec26e4181816a032425341718302) (q (ReplayFast.packedGroup 6 0x23ec13e82791eb123ee7aa827b2085237646e8a03024227e246ec11b023a2c32462c48124ce177c01983f8918712041fc48b7a4be495c157489d913a43d488b82451e1d227644e824d048e3b2244ed0cb04a63b62449ca6302422862447d2b727f121f64c9932d1d8121be4379099049a3ac2437c253048e3aca431cb2d0199217e2bd80ed071e0b9e0df81f081f7240c07d8e8104923fc207dc0fb049639ba069c2e710c6034c42f82e710c6034c763486385ce094412982471dad217e1258ec290970d2c09646fd8c26467231ac66723590e0631d86cc843b087446242f38ce64992171d2b90a9615244ba42df8d621ab449a425f86aa2d52004c0091215095e03c807b0342220c5348f6a843b218c4a9894b1286246408fc26100fe01e403e807b01063e247b0843102be24d208bc11b19890026004885f022e097c004821d04ae047a12fc07900f604540d086fc84af49fc4df854507a2262208fc009022e087408f878f0e8a24ec12b88b71fa6331212bd27f137e02ec014801b00f604a4441815f0c6a04fc7d1421d80f200a400d807b025e26740d0850902422cf444141178012045c1e489710bea22ca08fd32f1275045e4858257039a002405d80b1070207a443e811526960d3412f886f0cce01fc03c807d109625644df89891276238c179811f022e151494e82df05c634cc13c827f043a0d4c94f8f8890fb095c4df89890a8a275c0048613198a217e27e89ae8703217c0f283810dfb046c4414381803600a442f81e5025201e403e802b07020e3c1c992a5045a29a47f98fdf1e8239c412a827f111d0e0600d802910be079409482571cea21f41c08389254a3ffc12a86fc90fb01fc805807d1fea01ec7df9007067a24c449184311269217e05d80b103e2217c0f5834b00fe01e403e861b055a0e6493091aa90bf097c12b885b001202ec05881eb03e2242c42f89c890df1abc358893090bf0d2c00d807b0a1e31ec662485b90b626042a0897c90b715142a589b885e70dec42d87ab26760bca42dc66725551c6628984dc8dfb006c014812900f2224c427889d111e046c0418f4485e70bcc2a2919512f10bce8ca89a684bf260c4bf8b3484af02ec058825703d201ec03f853f005204fc12f8349254a198c32a8389233d097e058825724fe23ec3cf8029003604ac53480bb005204fc03e8ffb1f52052c738425780121a1c05e80bb00fe00a403d853f027e1954331825703ca155c1b7833b0661095e05d802924fe02c40f8834b0e31043e01680290989002600489de81f7093412a8fea8013002407d85ed017e02ec2b58ddd0e2d03ee00480bf005a277c8e78c9b07f103de30e91aa81a3195c33085e080730c049e34009801202f405889df021e00e406882fb25490346459810f016202f4179825304aa014c03f807900de006c03e802b00f608b412b90e121ce421c8728f7521aa090418f831908d60ea420380d10b5a410c87183e703660afc37e40399166094c12a867f021e02f4058801b00fa00ac03d85ed0d8a1a8401c80f705e608b412b908721aa0c6419e90e281ef19fc2f686c50d42095412680bb016201e4014801b00f60d3409481e901f60a6c07b825f10b607447e78f6d02fe41fa12fc5ed0d3e094c12a8c030f1e1f5c12f801b005204a40e8811b1f9d03de05d80b103d2006c014812900f201ec4798863023603dc7e7831f122903ee05d80b103d2006c014812904a601e403d80fb11e6218c08d92a31f6d03ee00d80290252094c03c807b01f6216c0e88f6920f605fc7e440fb8bda1a7c1298c030f1e1f5c07d825f80d6219c387851710fa21cc6cb886e81f7006c014812903a2046c7e4403984a6095405d80b10052006c01c834d123223b409481e910be074408d8fcf05363f2201cc25304aa014c05e80b100fe01e4037801b00fa00ac03d82f3045a095c84390e51eea4354873831f063211ac1d480d10072410c8718935036603ec46182bf04be498a43fc0bf017649fc28a856484af02f4058801b00560bcc11680d2821f17b496040d3849a095412990c88013034c01580bd0482095c05f80790052006c03d85ed0c72277c33f88dd0dca1c3c0b9869f025e274400485870342043c43f48dd817e02f431c88dd02c718640b148dd805602f412080bf016212a44e880098012233c77141638792332a004c07d11ba01fc0b1807900f616c42d780092111237646e85b10b5e441246ed1390b66441a467c5b31e4922de1a69282821f01e403d89a92146043a12bc0bd016217b417d92c113bd034e05e80b10bda164c366936b045e034c16e82f705f6186c960896b116e243c49f821904ae4d1460140d3817e02f42f6863b01a6277c7e980bf017a18ec359801b005617b48f28a3d062a08b4720896b17ae135430c88dd117a234c4678b350d5a153c8e840d38d661a1405d80b100f200a403e807b0c360a9c15691d50d8a0d344ef91e50d3e0c6418a938301a6014472084d511f639dc7398e4d1ce239ac5958e68821f276c0874bd780f201f4524ca4917ae395413c8e5a97af09ec13e8ec690ff213c43f85f310cd2d5603c807d1b752cb605f80bb0ad52cae0da817d1b79034e05d807901a6396c5aa80e325d63982069c0d501ae034c77e92eb1d692256456895b04c22252534c8e313ae098449d4a499cb23b1413f8ee4948f) (ReplayFast.packedGroup 6 0x1942d6884d1c9a09347a882670b8a3d22133cf3f00ae11bc9a0897f01b23d341338f3a80cb189c3af83cb0c4a3d0c1658f3f00ae042479c82c91e8207ec0088073057e11b49a0863f1e92009c0328e4c8c7f0f2c065803107f1189e0848f39079618947a182cd1e8e0b247a0833d05963cfc0fd801101960afc0798031258e493c13481690c12276a312c7ff0baa1894234846f1e9a246c7a4462592b2393400881091e7201cc15f83cb019600c43128f490b723422312c3f9239e16b41fd8e2280230f2c06580b702123ce4086810b057e00c40118029014202b40d681b51e763d1c6b38d4505ae3d4c7268f431e7e09240088f4908ae12441fd882b09563d32008c6f91ab200447a885c507f112566d78f44879712541e58f46892b125424186250e7612544e481091e72189c79f810d021600bc6ac863f0b5a176c2e48f491ea2275c4e885f7836a0afc0798031067a17dc531c16908d6276e2938be71e95275e1268e4c8c7f12540848f390c4a4db401782750c7e3d043658db09187230c7a44625892a27240848f39036a189c79f805700e6043408582bf1ab218944eb846708ca3d247a585db2669275e24a81091e7206d403982bf0c4e3cfc02b89c90c4a00a401186f908c61d8c0178f4d0ace3d0c72682490c7216b442689d184ea3d024e4c02300521be4067897f019a11dc7a64495804600a437c84951233033c4bf80cd0eeb11d47a6446d88de11b448c44959ea6042479c81b50c4e3cfc02b8073057e03cc018802f04ea3d040fd833d0eea09a43048f4b092a189439d81690a4e472224ac031004600a437c846308d211bc2218f4d1e9212546a8477580e60afc0798775258e1cec9a0816908de11b42938f4923be3d2a4dfd1bb12f926e60178240857f26e4159802f04ea3d0415f89528bbb175c2ee49b99e7e0adc7a186f900520acc4dc82c31e8e008c06682bd1e820b147a9802f04da0bc436d8e1293733cfc16289af89063d4a4d4c4c32815269e09f8f36933b00cc6b54891859e471240ac469058e4af23f5cf470fa306dc79b81b50fa11d3e37c813e8c5f0924448429b8612043486e428b863e46f2133ce4d01de1be46ac8f3f04ce09147a28f3d24560e4c14f829b1a7d099e79f85ad1e8a46dc91582c904ee3d0440a81838c12060a0fec2cb05ee09dc17d861f03fa119c1ec8d5908f622dc7a592930f6a1eec9638dd50fd626742e8828b1e820b04304883102ba18bc133835b02c23d1c79c86370e9d0a2e1a4828b041a0a3ca16499da4be09047a081f513270b04a0e48b78b5a264c79f82cb05f60bdc1a4861b116d264e2d685b91ea626262418983859e18e24c0d24b101525fe06e8e4c92fb3cec4bcc1471c9925d60a38f3a92b3036c72647a58ba6090237cce4d0df2051c0e48f36883711bc234846d1e923d347a5841b16011be60df8f3a876b109c37c41ab85160bda008c05f001203348cd82b305ae0b347a08f3f1e8601d40fd8011046a036c985876703561e942068d691e9a18241da8f4a92a717e47a34011801216cc2d88f491a7a3d4a005c1b700aa002c95e927b25fe004411c400b801600349b2494b85ae124c79f472b85660b2c79f81fb04721cac9784943863e051c79b42e9856a09e4174493f82165012498cd471ea524667a593351e9123de2fc8f3e905710042028f4d0af63d3a403c1b105721fca052c075057e4af2007c0a5015a119c23284691e923d2c7a9807f266a1c540078f428fff3d1418f8f3e8ffb0ecc72247d196c23ce2071cf43049e038c15d925f05d209e47a047cfa3763934316824f007a18ca3c2c3831e8918ce06e806c8c5b10047264629836e3cdc313c31f1e890eee23d83ba8bf30c647a245f780ea23da0c1c1831e9517561248e4c89273934248c0e3058a0924246c40108ad060e2298182835702842d8824b109a1d9c3d2848d0c1206ac7a5448d86a216c41258009056e35a4313846f08d23d247a6805f092207ec7a082d308923cec726848d046d12462d8824b056e08d472687670ffe17e490b88430f5e4bfc3c082ed06ee12363b387ff0bf2054c75d41ab849606ac1dac453218506ae7a680071e92477c7a680071e920ed402f85b1015a06ac00482b71ab214ec79c81b31e6e14dc99a813f003a502c11b8767077a1f44225848c87970c6c7a24357800200346da400f8b5a017c2ef85cb1e7e3d4415b824b00120d5c2248f4d1c9a10341e5800f1e950f2e03b84651c450d5e2e58f510bbe3cfc12582b70b5a0b543198f4100ea07ec4268d210ece1f441ab8b9f1e9a11941d3cb011e950d5e0df847f07f615ac2b785831e9a11942498f4b0896430a007c937075e35641ab800f274d0d5e8de8e4c801f35842ea805f075e01fc1e583c72816043429b84c4800f0e9c003800f1b65001e003800f84aa3932003c5af07fe119c00383e70f761ff42fb40078576038c1d382e90b5e0ffc2338059001e001c1f487bb256a1ff43f587cf257a17e43168629091a12441ab854b1055001e00782bb01c60e9c17485af07fe119c02c8d55000e1f3c40392bd091a124431686290a9619dc1ab8702800f001c07183ff0e0e01b472643a787fe119c3c08785256a1f4471f848d074e0ea422593a71e9524563cb83428b93172493c458188321602487d0b71d6e052c8184903829605440a98fa491f7))) (q (ReplayFast.packedGroup 6 0x3344df806101e63cea030c2671e92042c79f862d0052008c0508f530e2a3d0c07e8e4d087216b40088f37057e0154030800b08da06746a48113836e04266a38f4681fb02847a9810b1e7e008c01480f31e761c5472682491e8503ce00889791e6d02860088f3712fa002c0508f4300c2004479b810b1e7e11b415f82671e9216e40d940a184ce3d240858f3f0b72002c236806100223cdc15f80230052175407e81af1e76112472684911e99002e030810b1e7e099c7a480111e6e0afc08480a102263d4c2dc800b1e8e0b341698f431e8217544a5884d1e9a1d9c3de92391c950286030810b1e7e099c7a480111e6e03cc05089591e860b3c164813b1ea63d0439685b91301044e03080111e6e0afc07982db05aa3d1c7a081b70ddd042603080651e72004479b82bf01e614ec7a580770212044c7a982db1e8e06dc93d41138212019479c853b1e96149c030810b1e7e099c7a480111e6e0afc2dc800b087a3d1c30482d31e81042603080111e6e03cc05089591e860b3c164813b1ea63d043938dd5067901860858f3f04ce3d240088f370df2137c7a7806112fe25642368f4d1e86032c2bd82cf059215947a98f410b72202c9ac833c80c3099c7a480111e6e137c7a7810b1e7e019479c8023005201840d781b71e763d1c2bf83eb1c9a3d4c08484491e9a12447a191e707124bea084c57f016e032c38f91bf06d205b40f7406184ce3d240088f3702163cfc02a82bf0212067495e93410e0e4bfc08983e107c601841d18e4c80c3042c79f80111e6e015407982310de20184726411380223cdc15f8055257a4bfc95a810b1e7e099c0898f488213019479c80310196042403b82379e9614ec5f3410986be3d0c0858f3f00223cdc02a82bf257a4bfc11b8f5305aa04247a0423784ce3d2415f85b90baa08da1afc10b1e7e099c7a480111e6e015415f82cf05923d4c7a085b900ea08e6922880a821708e41688f4105b23d4c03a82bf05963d0c4ac80111e6e015416b8f47036e1c9422a833d0e461c4406586f902163cec1b981b70ada1b2c1af433d80ca3ce41338f490a4e14ec4188f4a821708e41688f4100ea0afc1658f4312b2004479b805505ae3d1c0db872508aa0b647a980cb00ca3ce41338f490216137c7a7857f06ba46fc7a585271061042e11c82cb1e8625640088f3705ae3d1c0db82d11e8201d415f810a847308e419e82671e92004479b80f31c9a10044dc85ad07d21ee42e791eb12a508e619e80651e72099c7a480111e6e0afc01784df1e9e04e472681471e7615fc1ae8f4b047205721f5c4830db61c7a1aec47b11950cf60088f37004600a47a6844912f908e62d682408367002c7a38f45070637020cec02f00ea2742085c0f324f503f66f4907507d5019601480fd1e86019401186f9067a033400882671e923cdc0858467137d042e039819d1e7e004479b81b301fa3d0c4ac82390b5a0afc2ea8d0881fb03f47a980111e6e008c01486f9059e042c19ec0fd135d08e67a182391e8e03f4498423980ca2564017823906ba274211cc2671e92004479b802300521be42e4406592b203f47a9819d1e7e004479b81b304ce3d2415f80f30062032c16d82d51e8e3d0419e806514c60d7207ec0fd1e86256411c40fd81fa032c1338f49033a3cfc2dc80111e6e06cc07986f905920b347a08f470e560cf426f882d04723d3c3af897f249e3d344c281688473099c7a4846f00223cdc0d982bf00e6015439287bd0e46492c0ce8f3f0b72044e6848239002a0f9c0358e4c81fb099c7a4846f033a3cfc2dc801102b63cdc0d9807300aa0afc079802300521be46aa8d570612044c257846d0e461c9493d8d0924961ef427085d504723d0c00a81f701fa159c1f387691e9a01ac1ff825888db008c01486f912310676017846d0b8a25640ce8f428b8b17142ed82d105ae0b2c7a08f4706ba3d0a2edc46d137117161338f4900223cdc01180290df211bc2338f531e9a0b64984897c88db17e4008815b270e11b44bf89591e9a3d0c1658da106120cc4726839301b23cea236c46d1ea2171c2e682671e923d4c237801102b64e1c79b81b300e60afc0798031003a008c014802f1ab249ec26f8f4f0612502c19884bd0d3a4d6a1aec2671e92004479b8073036603cc15f927b09be3d3c02a87230e224d049278d7f067a0d740bc8dcd06e21d9479d446d9e8e056c1338f4900223cdc01180290df217b423682d90b8a17262318467137e03322e2c01104ce056c2f6846d05b227242eb8f37036601cc02a82bf0062007401180290df2356439187110906171436589a90ad917166d892811e8111b69c380d10bc2197c089426788fe099a1e5c9251ea10e8e0368357800a08ca133c0111c9a37748de4235849a0d5c684410b819a03ac4be40658e7a1c443bb873925fe07ec41c823305c20d72008c03100ca3d4c08588c3079601947a982d91e7e004416a8f41059e3d0c084c5d519f500461e580651ea60b6479f805702123ce416d8f4705aa3d0419e82cf1e86256400880cb00e60afc07980310ebe4bfc9278a632579042e1e580651ea60b6479f82d51e8207ec1678f4312b20b6c7a380cb02123ce4086810b057e35642d685db0b923d247a8824b0bee0e8c11a406580220f2c0848f3900e6043408582bf1ab218947a182c905963d0479f86270ebe) (q (ReplayFast.packedGroup 6 0x18412a819d1ea1005606c80611c9a057400a825508463d4200ac2b305b23d4c1688f4105ae3d1c0c180cb12b2393437c81b1002a1df441a82ed1e8a3cec1b892eb0515005603a89591c9a014c37c876f0f621f043f988070c5606d479d86cb06b63ce42c1856904d2104c293801510663d2a0d8c2d91ea611bc20a8f4880db00f4127806d0e161e0c174415d81b20b447a082d91ea601844ac8e4d02ba3d4412a81b11e7a060c69441b182ba3d4402e800b040a1f1410280611c9a095406c82d11e820b647a980bd00ba002c7a58609009e00d41d68f49080e2b2a0aec15d0a563d220cece4d049e042a0aece4d01b20b647a9806103663cec7a2819d0d3a161c29140e38c5210ca06cc05d00c2256472680530df2356406c8f4d251a3d2c03b815d1e92038c23583a904aa093c7a880fd1e7a3d147a9923f06320c7c18a8321057616b42e38f471e6e19940db92bd256a0f9c1fd84051e9e20ac34e903c82bb03647a6805d0df211cc066802d00123d442e9841d1b55038e06c8f4d00ba1be423a891f019a3d0400480fd0361036602e806105ba1be406c8f51001203340ae833d01c63d220aece4d1ea21034030825502ba3d241f78acc82bb0184071c007135d03660308e4d0df2356406c8f4901c616b42e685d10b8e3d4c15d8f4506320c7c7a383151e6e19940db815d1e9611ec29b92288217169c79e40e381b23d2403082dd1c9a1be491f8f3d007a093c1f1870b0f06038c4d792ee81b3174c15f40619e8601847a880d902163cfc2e982668217042c7a68f4301b2017c37c81fd03de11a42328f531e960b3c03f80cc83df0aac0f78f41057a01d4726810b1e9a25fc7a1823500a608e2155cf451e8635e43f541fd9e8611fc06c41ef9c9a07bc12283a283df3d0c06c805f0df207bc23f8d6c83df042c7a68f4301b2017c11a80611ea21be47a0884d25fe07f40f7847f019907be7a0807f115607bc7a541fd9e8201d44bf8e4d00a60b3c1668f531e8e1fac40a41ef8b9606c67a986091159042e7a186f900c23d4406c847303623cfc085805f1ada3d040fd841d01fa3d4c11a82f504ee202c3af92c713260e9a0d8c2cb0ba64bba085c0611ea203640d88d4c81b301847a881ef0216036421184a70363116c1f440d983fa01847a8810b03de03647a581ab88460de206ccf4900c2042c07e8f5308de07bc11a8e4d075206ac06c8f3b03620f9c3da92c705f60bd416482771e8207ec4c941b19c9a0fec20284ab0b0e3d3a0d5c07700c2042c07e8f53058a3d242378e4d00a6125417d82f5059209dc3f58f410e4618240fd8d34821707bc7a482350df23d340d58f4b02163d0403e8d6d269a3cfc0d8805b1e6e3934155815d05860faa155c1af036e0aaa085cf49046a39347a681ab1e964a4c3dd924b0216202c79f410b9e9208d47268f4d03563d2c94987b51baa07bc0308f510df2042c9a68f5300f60b0430488311e7205740b0893483fb4d5479f41ab9e923d342338e4d12fe07bc02986f900fe4d3479f81ab03623d0417d80a3059a3d4c7a387eb07e506c637c932b1ad906ae0f786f900fe4d3479f8f49046a06ac7a982cf019a00944e884671c9a25fc0298f4507063d1c3f580a525fe202a0d5c4671c9a25fc02982c503fa091479e8f4507260e0c79d8f47036206ac7a083f3814a4bfc41643eb8f0a3d1a0fece4d12fe12320f7c0cb03fa0bdc0658e4d07d60a7c79e82451e7e3d148db81ee87d7032c17d83e99ab20faa0fec2351e9239346ac83e91e9a07f46c380a308fa3d2c94987bd0e1a0f8c01e8f3d053e0fae1ca8f4483fb118c7a482351c9a0fa47a6840112fe14a43ae8f53004e3cfc03081fd1ea10fa606580c5017e1be42b343e3880218ca155c3e91e8d08de12281f7007a18cc112875b0e1508d62d68267116e3d22030ce4d001201842d682351e7e08dc1338f490b5e26ba11ac06100121be42d885b31ea63d2416782aa80c33934030805d1e7e09344538f4500c208d4061935e846b17b4a244061801239340058d5900c209341298f3f1e7a3d14102832107c501861f58f53001217b472686f907e6112479f85e5058a10f40668061059a3d1c20780651e6e46f40db841b0469103e726840f126e3d3a224c3f307d600242f686f9269a11fc7a480d10eea00240058d5912fe112479e82050d0a1ff21f9c0091c9a0fcc79f823724ae3cf4030844904ce3d2222ac20f04811126726803d1ba211ec7a543f387d63d4c72682c5087a01841f98f4908de10e21f9ce4d00ca46f41d6841707e510f61628e4d08c6018421c847f1e9110e6203882487d7002437c889087d30e2479d43e3862a1ff21dacd3b1e8d0e8e7a18f3d03570b240d5435f9e923cfc24989ae867b3d0c4ac848108f23d4c7a58241040a083479e8f4104a246c215fc99d0f49099e23f8d40846f1be49a6823181d607be79d81b392863d120cecf4f05762564202828b1e7e175422b40fd9c9a3d4407e8f3b00161be40a389a682170b642e692ee81fb042c07e8f4e821703b423b83b481fb393400586f909d204fc8de40f3875a1602050c453237a161c21084a480c33934030806580161d3a030c0d91e7625647a1897f1e9a1be47a2839325d646f2008c2cf0acd002e01882671e92019479c800b08c611ac11b400b80223cdc01180290df2002c0508f530906) (ReplayFast.packedGroup 6 0x17960da9428815b1acc05645db8ade06ca2eac0ef1b11029e93680a6893b1a1c24e4099833202622e7c07128bd07060e0923c8b971acc328865905f2179c24086b523be369405745c996c6040c3608175117e01ec01894191a8a06a416692588b8b03a444d45878cd231fa2c0c309280d15a61a4942c8acf19ac6f8446988d248c2297c6671bf114ae33491128a531304a0644e18d8241ca252c145284112763378712892b0ed462d4493860e4a5a248c5512301042e29d810a86ff0dfc1c586c8891b195444c42338ca6198432c8232890f074c0eb8a36890b090492b85970b5511c69a185b488df3504214446da37211d405a856a88d7431434e90b488c7164c98c93130bc1116611e821688af4cfc3c544498a2a137221ec515027e040408684dc88771ba41a58e33019d10e62a3815f0a5d07be33481ee8867047493941398cce398a09bc139026e498a20ed3512829106e1b592f4881f2c2c94843f38a9e10ea1f5c5fb25810fa6091945287cf34543108d1a87cb11dc25543e38b2218842df42898106154c8d0828887b31a0c197875706650f2e2cc8274876f142465d43b58a2213f42848c52874f4ecc62f8c5709f632ca1d1c19b071e07b21bcc0751bc1020604088fb1ead0d7e07581f086bb013426d91e1025d0d5e198833305ae115219ec5150d4d0bb63348e1685d3083c9fd41578cce4d22029c05500a6055a168c3551d750b167e68e14858700542f142c189ea16d215fc35517990af636d93168577152c86642b7896219cc93942b38236048451942ab8dc60e7c1ce82918e2a1b72040c08111f6410413f905285170edc8e7426d805e00cc5148cbc84d3224c08e811b1739099e072809c847303246f34045834a01140d142358096011c0d3409981ca011404c4233876e0fd2118c5011be9081e10382311d6a09148504231849e090c7594207a1363ac4124909883fb19ac8d641fb869a068a0d9c1b319bd07d60358f0e83df154408e8e168367190c67c40218062008409441b1836204740908a1c8363299c08d8ba082bb057452f811b1731057608e81211429019e033815d0a12143c65941ab80fe11ec8ee4005800a3e647bf82791f190676544811b1781060e36186c7073905760338ce700ce140c65c4113a0c640340a18f0a8217071424e4109838a497207ec34b0351038e80780e31f5a054474840e38296051473a40d98caa198c19840cf8dd20d2c70d40ada62e1fda006c05d00190286140890e80db154409188ef09a501960e5856a80c302cc07687c508c100de30e93f4802b1984329832e801f04b446d400b88b24a62003c34b07410016002913304fa43b2002c27f04f6437a001c45924a900060328f371c9a25d400180eb1e86000415c8f47056e23da000c0651e6e000c72680150002018424280030166003c0784001800a3cfc2fc8000800b00dc0028f3d03ee368c0028f3d1c9a00f401b80651e6e000c05c91bd028e3cec8dd83e3000d001601b80030166002c0368705000a1d9c97f87bd014201d403b8f41040e3d2a050ce4d0006019479b81471e7646ec8de80cf00a64af406c89371e9210041f283e2800b00dc00180651e6e39340a38f3b237601b4382804f0466393400180b30162002c0fa8005006a0f8c1d68f4880db000472680651e6e3d140a38f3b070a00dc0018d5924e208cc67d81f51e8209b414882950db2500a01bc0651e6e000c72682491e8600560758974800f37747a4400180ca3cdc7a380031c9a000479f8015006e01dc7a5800300e63ce40328e4d090a001c07891bd0afe0d7200ac01500c3019479b89bf000500de8dd8974802b019479b81b71c9a014c00180cf0fe61c1405c80b30162002c6ac8485000e3d0c0788f45062a0c840068f3d007a093c3e784331e9210341e5400d840a1ff2003c00304623932000c0651e6e3d1c0db8003019e02e472691bd028e3cec8dd80eb1e8609246ee8f49080200dc000800d1b4618ba001ce4d00ca46f400189371e91000e00586f9000e02b40014007814200547a68e4d00c225640038f3f056e0924036843901fa3d4c7a880d925623d2c23881aa81b3002c37c8139134d028600586f9000704fc001406d8b7216cc07e8f52800700547a68061000e3cfc15b8e4d0df23cdc7a2806d0b5a02847a980fd08ee101c54b8f4b12fa160c06c83b50492121c3b192710b9e1c148f580030c5d036600a8f4d0b06137c1ae8f4f10be069c3cf40a19c9a01840038f3f002a3d3415b824912b2115c1fd84051e9e15ec8dc406d80c2001c79f82b71c9a09244ac806d1ea616e423789cf1a1101b679b80151e9a01840038f3f056e393407e84770b662a5c7a580a112f900561ec8061000e3cfc15b8e4d0492256437c849106be10042338f53104a16b400a8f4100fa0b54066805b1e6e044c422803780a64af421992ff06ad00560038f3f1c9a018412482b708ce256420088250b5a12447a98109000e3cfc0fd807508ce393403082b70492256402987d12441001e03089591c9a036416c82d11ea63d0400a8f4d006e3d24200800700da042c7a8403781b2032c492803700c200547a68e4d1ea209542068acc806f036416c8f5300c200547a682d11e8201d416b8f47056602f44ac8e4d07f601b479e815d07f611a44ac8e4d01c6081402e800b006e0f0401a415d9c9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c24c0c6e903ca001a21dc1e5253610ea3f0d24d04e514ce3f0853292ff13f4630497d885a1b724bcc5470aa631224bac545147525be00c832c92b325642a9854d18952566520854b1475255605c80c903d1254e02482fc9297136c0d4442f885e278484e814b205525166e4839e92871a0c970493f86ce001a49eca91010d24d62ae890c905b0dac41649319c6a470444c4851869a21420bbc177055124965b093528edf197c331876e923f070c9c847019b2e1c04160491b83ce16323dcc0e70139004e00987b89057004c41544c180261302148c01305211df6009877c8f0b004c3c2472580261c9236cc0130db110ee009843a8557004c15541ab802606aa136c01304d91ff600987fc8f8b004c3e240118026004248cc0132815243e0098e0e90c7004c43147dd80261f72486c0132889241e00993f6893f004c24f48fd80264fca336c0130cd923ee0098a2891ef004c84148f580264b3a477c013233523a60098d4491bf004c6f148d78026359a066c013019912660098498806b004c01a44bd802612f245fce4f11ad22de00986e127b522be0e8811b128922b630e91d4910f0dd412d82dd25a521ae8fe86452521215e30e906e85a709d420182d30db9214630e8095055d20e63588bd4810b010413e81f9010a302c41c40f981d6395a061c23d243d006649f813e802700640098339018622b407c40c381f2006428a88b681671904324927280bb12c41764019803222ba02dc6e906964b12012c1211369006600c937480473b7476682431df9006607c805d004a006446f88bf045a030c05982f701a6008c02d890d110e0484477899e80b7008c02d83cd10d5016e08a805d004a006411680c301660bdc06985ed00261ba41a581e5000e068c103890700b60d440ad814f0a2623a48f98342804701740128019045a030c05982f701a6008c42888ef025e215a477c01303ca1ba428984230b19215e00981e506961ba4059801926e2068c04d861928a921460128019045a008c428812910ae087c477405b80ba081c02d8171085e3f64121937e91bf237c45fc013117e0fc246fc0c301660bdc0bc802300320094483822d0252237c08d88ee91bf241c10f88de91df01747ee8e6d04923f82465cfeb1ce609147f048ad8026006402d80e3004622b405048c38a32482a45bc0130166016c0118019025e03e49b780e303ca1e7a456c1e5025121be278938c81833a2c1218e8880274dd4009886f01812246103817102a6052421782431d1521be300833a87b33ad4817814b215d0316122904a810329247be814b0101017e437909f1d82091485340138182004c4b780b3018a017c19d88910cfe10a438783d89157186c8d548a7834626540d0489b8d5e510a238c4f508e122661a680950c3a0ac2449c34d0b77186c82643d9879212a2060c05b0046006406084c7025e038c2dd88da8183255402e805b0046006406083d9025e236c0e68893131d0f660608e0726ea255444d805b01c60454140805d00b60f6447e8893865a46541a88e0a87b301740118893061a0bfc1ec489380ba016c3c487a91131030670393751126267c060889b8a2603e2060c955112641b49ba80c10166017402d80a101c60a040f881e90336206c308832d06a20f1c2ab893d1316270435893d8913337f4196489789b64fc2449c01312de381c696945d0a32225a448c51901f122161278ede90bf0b4c315452b8a560c34325864d1c412136088939e903b165c10285aa82ff113c40e417d909a05fc0be8fd6909b00040bd8f7290931b140d143e987ae18644b5430f87d2048c187484589de336241acb6d05c23112419c2e116d520c603a807100ee3e2240ac81514cd2096412856490571ad4415482d8dc21a02415c6650983130c2608034904b15b437086dc902b1c842a98c809023292c52c8a4d0e42161a405c4ef0a022ba2403ca850c26295a3ffc1bf0b1902b605680ae8fef13648e147f3833a305c6218bc10dde347a3f5ccd700da2f023e8c4db02591f3e40d85228f833d6c68347bd88a21eee921832e8e171c2c52b854d19451ee603e88108f6302d406484aa8f573f3434447a5a6ce0cda3c2d3f31a710f9e1f38d1e826718dc09984dc8f07071423d8b630062357a3bec6c50d02127c3b180cc8eef0d34544477586d61a023b7c28b0bd51cf60ad873c8ed30f2430147678d3e13a4389437983f20de23b2c76517062e6a3b2c50d0a062e023b1c0910ebf1b1c968475d8cce21223adc5fd12d51d5e668861319011d3e3f693ce8e7b23d41bb473b80f20a9a396c24124be0b2c153472b8c262e4a393cc130c262f8a392d12b259d12360af93d3265d0b5e06c82d7091917960bf85e48e47046c08e8b6e8e2b0ddc3d487ab0f124cec706471391de34ba388c885023a046c5d1470d97ba1534510470b8a96154c53f41ef823615440f7864d24051c1e7ed8e6b04aa3f3a382cfdb28a240ea37cc66106ad1bc666c85491a191bbe0e880388db30c24967441d883a3852353cbf10c7f28bc0918b74890f121c61c81d114f918ce0bd9414861f4a14187462f96fe18b61688bc28c57195c32e8663288d18a633086570cba198c92692810806178a313c67318c10f8e33a83e28c4b0d2c98142858c2a0a12245c545091517e60df8d9c8bef0d2c77b45298cbe14a22f3c5511c01) (ReplayFast.packedGroup 6 0x23245738ad10a9e21ba0e3c54f193106f60de85f518e22f541308b28837b4a8454c40f5837a17c407a8ccf1a2e19bc2f88bb9004a304207ac1bd01ea184435f86190c36071c5d08bc3177e2e4c7c7866f1595071e2fa81c705b6336465b8b4109fa087c16242db8a12164c00483cf0782246409084af099e1f643eb879110424cbc70a8c18838f316463b8b290a12048473240f5837a17d40e385ed12d6164c10c80f519b232dc27e82c5858a2fc207ad3dd0bda142409080f4838f2e145d08bc317520f241f98b9281eb03d42d541bd837a17bc1e48b050372327c63e41bd993e26540de8611079231f20decc9f0d0a0b6c4ca804f00120f0447e85930bda0e0434381bd0676071c895882b07924ba457e8447082e02bc18c9318838f013c2c9822d103a030c24085cb189506f6004899507820b6c02786850b26071c47a81bd09d21edc48c8333a7da043407141bd85b626540278009038e23d411687b7066600241e088fd0b261a141c0891927da043419880e3037a162436492e9069a500c0f4433387821a142f6833316fa2bf2199c0090b261a1448c93ed021a236a0e3c0090782013c47e85930d0a17b440e80c3065e0ccc2e581c6932b0b6c4ca821918ad0b6e2c9868507021a1c00485ed12d6184435f861905b60cec4e083cf0782246447e8aad153e2d241c281df03ce0064432823d047e130424c80cd13ee0fbc90c4b4998f610846514aad820e4fc254fc5930e964dc40f28d3719450b6e2f6896b0c321b1c35f86110b261d2c34283810012317c1e783c1123223f416d882b11ea470c088810d274203644fb84e918f606f45a4846293ef27dc5d2866f0e422ab44f59435153d328e4b586c316fa163262fc619271e26543088c5e993f2b842778aec953f2efc54f8aa105e62a8a63fcacf0aa627aa4f4c54f13d131f662f8aa698f725ac361858d082a118a4e0cc7b132b27042828ae085b71a1411e80c3132a0b6c1974c7b8bda25ac30c8611271e317e56b8b0915c2153c9034381870217bc1e683810e032e644cf870098b70f342f7470195fe2a9c3808ae098af2a9c58482c5156d1c063808aec98a702dc6ec4c5184820b2c154446f8a3e11ba55dca290be2333c2a48d04933f17c45dc8ccf133e3412514caff0a922b82254c0b7019612a22f7c5ef159a17c463745ef8bea17bc581438187020f342c98abb070200241e783c111fa464c343851f15fa17b421483ef14521a142f18c4b8d0a1bdc6d28c0b80322192514c3810d0a164c1e78009078223f411e8c0a9017202c5144c478ace47f45d04c3985ea03c21c0c5930d0a00242f68381225630e41e283d125aa2f7435a89db888e276a61cc5ed0d0a1a1c27f851b15fa30e482783ad07664c6418a832701c530e62f683810b261d2c115912b0d0a002447e8c0b9056158a5bec93708c50e069bd86870a46164c34280090bda0e045be922f15fa4b5411e8bdc96fb164c34280090bda16ac35f8b4587aa0f1496d8a328703164c34285ed070248bc96a823d16f90e069bd86870a46164c34285ed0b561afc30c8bed18160e041d683b3062a4c621c0c5ed0b2616ac35f86110d0a0e0496a83e9019602e4228831500920bdc7208c15095e2d12605c5ed0b2616ac30c91e1287a30e436686f7181530e62f685930b5618648f0943d075a0e040648c0b827e038a1c3c37d070d2fb662385f514c7298c5704bdd8b260f5451943818b261a1496a91cf047e0e025d2d3bd13ed2d169de8f7d23fa2d12240c5930d0a2074061848126312aee2c98685001217b42398abb22561d2c1158ba50792105436c84a90d9a20ac05a9300974b17b42c9874b045644ac342800909460f0c47e882b23652aee2f6847315760f24254888d082a1b3223bc4a901da48ec6ed8ba488e711cc23b86cc974b48ec8fd84a8957717b4251861912d6164c027822d01860f9644683e493ef2aac57289f700da2aea5d1c5470aa632525cfc40707fe39f2187c30f099528de51b80ae95bb002447a4ac795ba2b1c2a4854b0be22b3a56ecadd14c6153c2f88c9e97332e7c5cc84f515b92e7e28084ef19c217c45744add998e17c456e4b99996a17c456c430f896612c45d2864d096612c41878a6a97072fa427a8bec96b72d6c2808b10970313543324b6fa2aa0ab25aac66116a92cf63308b3c96ab194c5694b3d841216aa569c33315a60cc2595c2cb07b92b4e40e90c69597153c9484ac98a1213f465a4ac78a92152c63e43bf877e241a54bc47b0ea129a60ed834b02d6011404d80868ea312ec3a84a638a92153c5694a598a8a297a525c0b52751290e2cc8a41847a030c100821694771ad425d8664946f098c05346fd82be1bf2519c4bd123128a656c84f515b927861b580cc93b702bc18c87b693af15ac0e2853e93a3418c0a38f0a93934b541d6936a93832b242778ac6937f013426e48458a9e37fa1dbc845076d246e374855b105a157424c891b0199071e0e380189373190c9ee49b5890622d24d7c4b509190a2630b8288891b151c246477d8efa206a161c685059a0b3c16149a9980612e671b84b8934f08f49b5499f8a92488a4cec3552331265634285e326d60fbc31d499386ca03324bcc8fd0cc925d64bc8975147d263e6268553148510ce284843289a3150c25984d1265d262e04a81a4804b142401249858f5e)) (q (ReplayFast.packedGroup 6 0x71a565cc991023184c67f47218e4220442a9854718f129662a08a5090231adc3908a5910212b2635a9394958f13f45d44abb95fe13d45764a9f953e299c2a68cc8953f15242a88a7e94fb2edc2808ba094c3323c3098cf088df11bc640855314cd295e666850119d1290e5c48b9b0a9e2e32518cc1f0aa2153c5184a4194aa29f24f4cc7f0aa227a24e4c34d0c3627224fbcb6f0551272644c82b1012616524cfc68709fd0ab607282ac9237313c2a98a44918b1d4470f489d913a295c2a28a78913b154c2a38c9890d74ffc785840722b92116218826101063e2240ac61910351ff610f8acc8e5701249b84701889a21aa2fac45d09c212022f7cc710c2a2ca223bc8c9176511be2a8854f14ad113632484ca81eb029c24740e381c60f3407a86b30d06038c2f783758b2600242f68b44861f16845c042818d621ab458d41bda4be3142095c6711915045e9f6812a81c706f407a81170502038c2f786b30d0611dc2ab863107921b849ca834d089906f6071938b01ea06f41b6800906d60a042f78499022e08641e48a9f0ace13a42ab88b727921c02071c28108ee03d40de836d06d60d9c08b86830d661a1c00485ed0b26156c1ba912b0bea0f2436c8add1c8220ac9f6810d279219b4226830f17761cac23784e90676038a187c5ed0d0e03d408b81bd06ce11dc140859306d60db4004855b06ea44ac34186b30bea1b6441583c90cda11349e48219061e1c043e2c5090ead1c0633386f5259647b4353c6a706210c3e226830e8beb17b42c9861b225600240668995064a0ecc4158dad17ce127c048846086eb1a0c3598009245e08b447e820506761d4a140c7010bda0dd489580f52326045c10c86b300120a045dd938f16e60f2436c83810e5639042578c4685030a042c985ed06ea44ac23b80f50d0600242fa83c90db220ac59745f58bda0dd42c9912b232611dc07a81bd06ce0d4408b82190d061acc0048bed132a17d41e18325001a471c48c882b27da073408881fb14c10a062f68375225603d48c9811704321acc00487c505020f2436c87571c8212bc93b42818bda1a1c07a81bd06ce464c1a8811704321a0c28d89950bea0c641948281238d1f168c981170432159a1bac0f5232611dc08b82190d061acc116820b095e0dd49c58abb2322132c3becae10be2333a1bac11708ee08b410280091bbe243c91780f504321a0c2f692d507924a9c333919306ea2dcc1c08805103214be2da8ba8837b045c07a86830d661a1c00485ed037a17bc027852f0dc2155c36e86310c3644ac36c93fb065e475419d46319bbe48bc11684c5041514be0de870084131a0c3d241bd822e086407a86830d661a1c00485ed0b260824370855b105a15742ab80cd003211dc318852f225606f43be833b06621b64336844d092a0c3a3bec90d03ce0d241d0452f9bbe48bc262891888ef013c08b444d8e422052104c11701ea1a0c3598687001217b4027852f08ee0cec104912b089a39043fe8635821a0cc2226c6870a3e464c19d8117043200242f683090db223f43e2938f17da128c1d691630ace459c098844d189d08261168209047a0cba23bc5ed0b26002434186b30dc626d445a863522560d24155877d15ba1b6414d8865118a11da3becdad062a265231acddf045a08242c346318d06186c6ef922f045a23f42c3c23d0f4914be2c986830d6600242f683c9132a0f0c11e8919045a00d408680d9115a0cea254c72b17750c3e9e4830f17761cac237c9c9252219cc5cb430f8ace4644187875686eb464c1c0856684df011c02581a8837b156c3be411781ea1a0c3598687001206f42f7938b0792045c1a88367159609bc19d83cf078223f41ba859f0cca1d4c863802f0aae13121bac0f50bde17b41e4835106ce2b2c137837500120f3c1e088fd153e1a0c56983290aae22745709235108a2b421bacc9f0be22b22137ca9f17322b1c2b3852f0f5e0dd41288ae1160a1ab492d858715d5045e0de85ef01ea1a0c3598009079e0f0447e81170d86167c4be8ae7018e006208bc1bd271603d434186870bda16ac2cb81170676267c00a86e113ed045e0de85ef0bda1a1c07a83c9153e1a0c37189b5116a25f416c82cf01a6327c13789810aae045a137c4a908dd06f62f680f50d061acc34380090b2625ac3a586110d8e18640de83cf0782246447e826f06a20d9c52088f509824fb408893c92742045c64f8509167230a440a82e10c6909be2c98009037a0f3c07a86b30bda0f0448c88fd12d6186436386c30c221d2c34186870dba18c413784c50fee044408693a110ca0364462833b08ee246c2748117a792045c5d0927510d5045e4e48815022e4a443398a5c93931c8443544778a3e11dc214426f8d0600242f68a43105506f62f6896b0c32164c3a580f5271e32f4137836b037926562c989c884df17b44b58619197a4e3c36185930e9603d434081bd84de17b42c9874b12d606f430c86870a421254a1e8ffb02422652573c68312fa1b7416c8336933f2aec5cc899f24462b82565cac50be230fa54fc9db0be209924fbd3fb0db9276e6888613194927061e28bdc8beb30742fa8ac4932b2b842fa8c5890df087c5a044818dd246a21c0c381244e33221c0c549274503d607a8c5b01ea0b6e2c98685001217b41e683c507aa4b5447e83d1047a28ec4ed8bdc858b) (q (ReplayFast.packedGroup 6 0xdfe1bf8395065d290e521821f264d34fe260816d275d28ce1c388fd0d0a28cc017858685570d9c34182aa9a7b2dcc5858bb728b22e4a69dd30f1a0d2cce69c826502ad2cc6599854b0a822cc269ccaff0a962b5a23bc8190fa611da69bc54b17c534d660c8cbb02712d465f88cbb271a2ff2140c281254e199c5ae928f16692cce5a8889b166534c624087f708ea129c21188a895971d5c4648aca9a5f186c2cb890f012615a2694c6131a3911de23b8ba09a4b048c9718f770d11336e3248de494b32964506475d82461d72385c70b1bc900fe01f8f9e98cf43cc786824f22850086010875094f704b40d8800092eb29ec27c897494d728fc27c8a6a98534cec40c8667113627fc63384f919b5308e64b8c29100925fe288897e95cb4e346114959907225646f2470199c227a43808ae49847308c6474c1f8cce307c5888c811136330260fc8c91932307c5ab4c5389962c4472e8cd8889b11344024c239622185c5a54177a4be08ec0bb4c218ad2314c13a499d933a30aa60dd2a715e510466118c2118360f842084d218dd2139a68cc5051191274e27b921c8e1b274c3864d119f3a2c7256dc68315b514f66d0853d006d34269e58b5c906720cc5834cff8d622fc2526ca6b14de469c526495b80f2256a674c90f042e20aa4adc8851efa256a25ec4bd0cc9291e03e8079016202f45234cc38d061acc00c80cd173b0dac5734af381c62e7225ec21709792b7e1b689e095b70db409e8336959f027c04e801d198524767be8885123921e613388790b190b163e9933d058a2b3a56cc4411db6090c77c48339066310a11ac235273d2b465688af2959f2b6456f8acf09162b6a340c6b3249a0b4a1b4c6e306d21a02259c4b3096229aa673d1932521338654c861715ad2b462a0854b15a105be064816e97ef2fdc5b54cdf893e118266ad1ff2575334e0329158999b1a0c9b38330999714546964cc7a6464d5a662c20124861b72661c0b502dd2fde30b8caa9677504c7e78eb5028640ba4a6ca011bc90ece1d9894c9413075c504499d99b2322c4ce8bf0940f281c2a8854716752e0e5c184ef0a022fda5fac6af0d6213f45fa4cbb97c6153c5f84a079406150c5034cb9981a15245f84cb3a75a4f42504c1d1141104d609a8e80919f31749f047058e0a233c7404cb19e3642ec0a6901683d31ffc0f4858c994f150c2a88a6a9927149427f91768e3f4bec38f4bf3991615243e04ba399a62e8c5f94c8b99b23cac6684947928e0aa2624c6e50d4530a62a38a9b8a9a324a549c3e725bd231e03c807d1f0a231a2b8d18519163cd20d7c1ad035e15c47088932950f16340778475094d25b68118a871e61259e862840121811c16382814d028e3ed22f2d151212e44f48bb90230bca3e824afce6d048639ba48ec9e5152630a454d48cfa8a23a722d8cc4918e116be2d88edb0b5e3b8a2bbc5771e192216442937d1d9e09248754885a21e22148684117809a045a433cecf21fa100487d45b18b62233a08fc96d12be24744638867023e259a651cca31dba0ff476d4ca3880a102c88d4ca19dbe4474200912496974e345a541eb816e031c0f54ae59cba2b921ceceef1e66182479440a7814e0e7264fc4fb169932760778dbe991710048c4403f807e42e2435c86b191532561e884a299173c3c8b4840122c1321e2fd92c898933d7463b4ba384c22d0a5c5c489195529d611e87528ed71dac12c47358e6a056252dcec11ebe3afa0e3c1c71985294e4ba8c8b14ea294c53d8b8b0b7a151c52d4a7b990e151c5264a758a8a154c53d8a6b0b7a29d2529cba314a529ce2a585450aa629ca5c5cc9d189216f464a42a58ffe0a92509ca130aa62e2a500ca010aa615145034a019402151c5984a219442154c2a28a2694432f6c2a38a20991719cc2ed85470a8a293263fc4bb15ee0ebc29f4a518a8e151452846339d0618cc997485f8c2a3792390c6b90e41195e32b840310be1b7242dd27f10b52f465e884f917d131f653084f9189d31ee05b827498f3153c6564a158c2a2c4a509ca130a8a285257bc4bb281d2b5656a889b15ed316e08d8c5b0621317e34788230f5e207c3b582e10f2a087c12c814d03fd316e12781589647074c5914c5783a22fb2628c2e1169503e644c80f910a1312e301916a988f1854614c54d1bc9285e50b8804983f185c2a7870097df023406648138962204a52cc6131401293e52c8a4e97db28e40eb8a7e955b19ac4ff42c385960b0a327c66b0c9d09b6015826c91f70f0c47d47f78dd247c226cc4d91559030e2cc80c287630ec43fb45f981da17e25f0c03128211e9e36086bf026f0ac43d382ae80ab015409b44398d6210e2030c08f00c108c62a48230890b0b2c242470981ca1c225eec6b125952e2e2a38b8a974b18642d545098a1213f45f44a978caa1dba059c0e31bca02cc65f47518ea22a5c2214b2f81c64f245978de4973b2d146f24b9b9c8e37925ccc66507661364a1b4b8d90b63792543c14320f110ce32486ad19aa10cc5434b89982a37925c0ca5d0a8e32c25bec4e90b1a019a5b7c51f22d52d1607186b10c8219243568a2d08662fba52ac0e31bc9290652a8a410aa6328259cc6b10d5a0a046b98a2d01062f8258dc1e526e2040c043484d8d7e19949f6884c94d302d45344aeb971e153c5ce4ad38d861b1415441c78a86) (ReplayFast.packedGroup 6 0xbbc65e827481e71d5c6ff84a8807f00842c98001284e07e401f86b324d627040008021007e32743dc82eb116a509c0718687025a149416280f30b9a06c453d8fe71ff639fc80f8fef203609f4200823685d700842c9803f0aba1acc00086850d0e49ac3ee812d0a4200647ec403f807e00842c98001284e07e4175926b0f6e2702175c38324d6080c24789c085c74edc2b6403f982a4a9c07180068043000434380210c360d2417882ef0c06376417140218002095c343802109464a9c07189590c060c82010c02105d6305424e92a700021ee4071868724d6080c301803f071203ac0ef934d065a372c63f889d1be900fe071803e85d7008437480010d0e0e0c1c9838d24d6080c64e8603091e16343bf80e30d0e180c1ea83c50fa213542cf88fd0cca0c8c382402180021a1c010861b06920bbc175860305c7085415742c5825a44f48808fa1204609f446e42b5982a4a9c15a42678a422a1a12bc9891169037e341897c80434a9c00087b901c61a1c3018b39000f11bc6f2400181c600842c9868500020d2c003861b055217dc15892a5012601141e2928111fa28ec94c82570946037c13387b70ea5099e1cb8385015e22aa06fc685147616b406f82670ea5037e3548a650b6e26ec54a8af500ee06bc23280de84cf1a141c38b9910ca07040fd4257a5d207944c08d31283e0d74a0d81fa808b1a1465e83d7075a4a0420185ea800f00040108007008a038c06a8223a54e047a06ac3d5078a1a142c988fd14764a6455780a79382036c0fc404586961a142c9805b03ca4a6c4c0831306ca0c6492182230d7e12f472091310089001e01092a700021a1c33380a70dc60d9c45a89b506d2260400386250a4a07340ed801311be03347be82df05c62362053c021254e000434280e30d0e029c60a80d50a4a3794098cc6714c5035600080210d0a029c34391e1254e0d2c0bc859306e2038c29293f115fa03540d48397070a2cbc27385a319263cc488091511f420ae41278d2281ab1a1492a8049111a0f5c6d683ad062a17aa053d1e10696016c0f2898127860c4c9f89241035201246d6400180421a142c980010c360d2415482b1254a376402480a7078a23f451d928101aa206c8eb40d58d0a02e444691cf0bd5029e65e8c20800303540108593014e1b8c3428cc503f21acc00092a701c6270408fd27f05be2e3206ac0210b26029c3718685198a07e41b386b30002157400c83d5138200a409480d5073603642bf84dc81ab008400080a706ce164c35986850aae1b8c66281f9136a22d41e283d513824b0c01480b1023e04a425380d50d8e168c1d0857f0261035640d838f04ad029e0718c15014e4a9c38540a7804203543748001259a099c36080a684cf30542c980e301b607e44e0927f254e3794954888281ab00849538001182a035435f80db04cd09ce44e8de484cf164c0fc86bf01c64b342d189c1000a49fc4a640d58b260f141ea822306fa0e3c06a42238dd21b246909299155d035637483a10d8228cc05d946480030084953868506e2038c343812d01aa1b8c1b388b5198a1a3c40c822322f614945a282730d8e0e84133800084e725ac2e692cd1239088e3718685198a0da44da88b506ce15742ab85210212088c3638879074217940f385cd12b60332111c96b0b9a221416241f9860e116206dc68508a209c410087e101961dba06ac12d197a4b3413980da80431a1c11180210696035430d82a90562024c0fc432ba5021d2c895941f002907e603e83c50c360d2c301912b0efe241c374852281ab0084111834b03f21acc37183670d0622d44be86c9198a02f416c83c507aa23f406a41f980421a1c11181f90946038c14bc60305f20f1429183f5231604c42d841f986961ba402d929b13020c4c18e83192486180c3bf80d58d7e0f542cf84bc80431a1c010861b069207e41544021804203541b3839b037e22d434186e30d6625f416c8183802a25ba06ad2a70446127401080e30d0e180c45480d5113a397463b81f516110356071927f097641241e28dcb159e0f5406a88fd03060d5c921832b000a0a5c4f28a8d286a2a3a010c0e30d0e180c01086e306ce1a0c45a897d016e0b6416a809d000a034c54c40218d0e180c95380e30042128c4ac83218a460226912813080431a1c301822301c6127404486c70d820e3c2d592cd0cbe194c3f080050eb200848248dcb0e090226071849d0d12207c3fc88190f124cec95380890e561d62044c6870c061ba4111877f0d7e038c93f84bb20920f14567859f07aa1e1447e83a114760224190802f01a609cc0028a988eff16ac32c86c88eb33054500815716162964a1a8d108e57127460a866702ae284c5108a5328122b52369d299015d088e34382230da6180c4e446d38e56088c1a580e30d0e149430191e127e225b45b093a085d7180c0248594856b12746fa4227a7d24d9c19641f98c0644ac61040d596aa16aa020c6030362408a000c12d01c63df446e80011fce3fec801804103f20ad406a82eb0f021dfc3ac92c7044e270c369477183ca2c6c49e472ba3c2088c1a5805b03ca26049e18313063a4fc4920872b1b59088e65e82230c360d2461082a88447038c3438cbd04e64b34a1f8603000a148446e902281b70dc4343852101c63df446e90031cfe3f9c7fd80db049e088c3b8902d1539)))) (q (q (ReplayFast.packedGroup 6 0x1c2a171c0b3079a0b8c65682e301c61a3c40b919719521b3c65242e381c61a3c40c866705c634744ff8a8a85c7127400080e30d1e206441187af103e1fe46be878905c64ef42a982eb950a246c53885bd15010b8e254861318822a143198c12858b104455e42b59846293a0f3c33b03cd0a0633381eb10321a24320939c83d71f4c22640b381c61a1c0f58281052e1d5c67f80b2852f0a5c8bd428183d6038c343828122de0a5e2ab87208503095c277828110321a2c3388cec84af1a3c40c87890fa64e3412b41eb83d6127407180010d16208c3d788191afa1e2466c8c2b14ce2e843198bf083d707ac07184ef093a1a2c40c82818f12095e5d48bfd287229c20f5c1eb00021274071868b10321f4c6be8cd918562d445338ba1083a3a0c0bd902c824f03cc09341eb893a038c000868b10321f4c0f5846f271907ae0f58cf708de0b4412b41eb946207aa133c4b10c9d095e5128d2516e107ae5bc8d251469077e41b82a881e71ae40794125825a1ab450d8d908167055c3398671174e29b43ae8cb4813b02cc6f286af0d5a2ec453b8cbe807f032c902400788822b6476540018002001c1a5803f0b2617f41e7875b0d0a0f343a5809d248607e406fd295014f0f0447e884d11e902761e083cd0d0a164c1a5929511fa21342c388f4807f00041e6803e80a34cec3c486671a720a0469e94091a6e303201fc007000200fc04e80a7070601448c98007007e02741b38001014e0e0c028834b07162b2407181de80a3186c21d84810cb20142053c007007e02741b3836306a2186c2fb834b0002038c154825b24be08542128d312326038c3478885103235f455b8d5b17761b44555409d807e027417780a70dc6037a053c007007e186c0539193007e001c30d80a707023054071868f10321f4c09241df8d1e20643e98381182a2b2c6f240a78696120469086d2813b00fc30d800706960ac404e86b30dc63bec1d0409d800e00fc30d834b05521a1c4c0925f01c6305424e851f00ce2214599403f800e038c053836306ce02741c4838b05ee03bc3438b7d007d0276053836701c6127404e92a706ce3054921836506c60d44003800101c61a1c37481e52536126402d8b7d06320c4c18e89991bea30cc5f0855519d2033404580f0814f029c12b800701c61a1c0ef868703ca233c01fc49d06961a2440c8d7d24920ad40e3803f19762f849e1815b03d600946688855168107ae9538bbb15d62c4c2c88e3d0c19029e003834b01c6260405386e3136a0e840df81cd0aca2f849b38ae705fe0e0434380670d1e20843f88575199233948e58bb6814f001c4c080a683bf019c1c092a71711049624e8df50eae4e3453040a781c6127404ec09d182a4a9c52b8b8312e6202c5218ce6813b305495383811be9001e0038001013a0f348bd875b0c2204941b38c150b2617f43a58a5501c6077a04ec001079a04941b3849d000e45ec071809d22f6029a0f3c65f0cb21be2092c001079a001c8c9812483bf45ec52b8b5b02710496003917b000204943ad861115e5049600381250dc622d44da917b130618e40f583a10692306a092c00701c6049c8bd8757244612a204ec7c502720eda003c001079a317400083cd000d0146212874a800f014430d80010eb6038c04e8367182a049433889db000d049623780a7982a03cc6fa409d80a20d24374861b1a424a64057939480a3000404e812d00a2038c05386b30d0622d44da855d059e15fc31c85930bfa006438240a78002027402880e3014e17f4342841716921ecc98c409d80a21ee400080e3254e509c16285fd0406260c45a812680a3000404e81250c360d241548d21253201441b18425042901461a486e9074202bc0ef81e700a1049634392a7024a155c3908af2824b000404e80e3014e17f4342841708c5029e24e92a7014d027600080e3024a4e6445a809d0bfa4b3410082c4813b0d9c0968557116a1a0c36586e912fa331408480b705b202747be88dd1ff6400c7f390151f8e3fbc1218360824b1ba4092834915fa4e52093cc15000d049600080e3025a04942fe92cd22a244048118fa104fe2372092c49d254e038c053c46f000e39742194021918a387c1d78750800325fc0008021024a1acc37188b5059e049c455842d24d6164c0534127824a4e640108125000222d41678687024e0bdc0f080e723ae2f8407ed3f101f9049e37181e504cd0496010834b00021a1c17582e3024a0f541e2829700f20a34178802f024d0bc669780350e9607e430142978c360bbc15783210c060852092c68700420b8c175800101c6128c10182f1088a04940739254824b4ee49358125152200bc00e8031024f148c4834125a4d6509c1a58087034e49840938125121e0a5a178c20314d215aa14bc29703f22702171c00100421ba41a582e30c364ba45649299015e0e0c3db42e38002080c178873705c50bc60108001193a0bac37481e50b1a0d2c1ea84e705fa136c9b842eb8042038c17591e105e20e0460a8de505d600848f082f1070203ca178c61b069607942408d2109c2002c057924127850bae95380e305d60e045c442eb80021a1c0108c9d0dd20794290858c807f31e466c40218002008401f82f11bb20bac190c61b06920abc03e85930d0a0f541e288fd250228ec94c826306fd0bae01f861b069200041788dd9055e) (q (ReplayFast.packedGroup 6 0x34ac91f8331018e04fa1c5c663060e0c244df84dd077e04a21c4c02f060e33321c3c33512490e168da844686fb1b0c36383a486eb342c2a58caa86df1aac693436b9a162e2c63a412794e6049a0decd0f0a9632ba093c1bd024e2a6a1b2ce3d17750cae05f91ce86430dbc06c42eb80fa1cea15dc6c52671069604a834d1c6a0aec0d242e38842108c8b542df8bd6107c2f142c588b617d215dc10327e1004637b801123b200da15ac6510d910a5e08093c285034cbc9d2834284af28742a88ba0846f284413089f8843b08742a0854714fd087667c854d14f1084e51085570e1907e612d834083d7048445f41bd94e6293a0bbc2130cad04de1848ada826316640fc41278a82294208fc3cd06e903562a3853281670d9c10440a3860e1b6204ec26124a1023608d848c80a3142c15d40458696139a010c001004201445238687008a0f541e288fd0d0a164c19d87b714ea2702022c0210b260144000861b0eb6038c3438667011a01141a682970146155c9e4809d0642035462a81570c8a19cc21c8a4c813b095c3ab809c81471a1c27f82570eae02ca046c0210b26014430d875b0002038c022834d076a049a022ccbd0d0a04dc024804507ae251c15483ad011a0bec051823f0bd503565e884ef17a5029e1a68ac880a301441e6897f004201441e680e30002164c343833b254e0bd41ea83c501aa029c03d8079016202fc08f84a7239e04c426d82c505be3794954821d1402284c62f884e8263457c2bb88c681bf124c4e040a78d6a49fc25d891880a3008406f875b0d8617f402886850002038c34382f5067643d48a28cc5226e09e4451868700020cec071802101be17f4342875b0d8601443638cc5226e164c0fc82f5228a43d41e781bd1e1e093c44a80a713d1037e1da868700020cec17a805101c6037c0bb86870a4a04c206fc0e30d0e000419d92a70a42389c6f24051804201443ad83cf0bfa000434380e305ea0cec87a914518ba1a1c19d86c70bfa1a142c9868f22d6206420b87d31e1e4dac127823d01be1c02028c0e30002008434383b500a20cec0e386b501b60bd4290940118ce2a620efc54f0a0a0a020ded2a701650146953805082ef1a3c40c87d32676155c60f40b3850233fc6f240518d1e20643e98cdb18a5008602883cd03be1a1c000817701c60084059834d00a206f419d8b6e816701441e681772326038c34788190fa605dc05983810cce37940f58cfe83bf05dc8c9405182ee0084000868700a2077c1a6838527020f541e2834d0c36180c89587cf120d077e0bb937b03bd088e1e283d524fe23f415a41df846e05dc01092a700a21a0c071868f0446206499d878907aa0f1447e82b52792077a15acbe1121e28ea11bc177254e1a1c071860309fe1a1c28d83811735077e3338de518022ebc598940915a101463438001004205dc37580510c360d34301877e80a305dc071849d0d1620643338c15254e0144402417783be0f3434388cf004205dc35986e111564a9c07182370aae05da11bd3c905c5077e010817703be08dc27489630d06156c2ab86b30dc222ac2ae8cc507aa0f1448388fd005e165c10b8b9919862a4411d81e3114e22da11bc17701c61a3c40c8d7d267600840ef855700021acc37088ab0d06199c15a807b00f202c405e80bf094e25f41a882371ede07342c684db03410ad60ef83c507aa00840bb86b30dc222ac2ae88fd056a02dc065836b24aa330c573859716c20cd448382c58afe068215ac1770d061b844be8351056908de9538bcf164e2dfca158236856b05dc071868f103e1efc40c8789267600840ef855700021acc37088ab254e1a1c333860306760d9415a8f0f09b63dbc0a69010856b0b1444d8abf17962c84a048b7a846f309444d8c3483bf00840bb86b30dc222ac07186870aae12549e482ea82ef05dc1e6800101c61274345881f102e4cec3fc91970fb6077c24e866712fe0df411b8d291136340a11bc667056a08dc309889b18d233f42de8cdc846f4acc62041df80021a1c071817703be136c0108be10ab204fc301833b1e1e079e808814320cd077e4bf86870002038c1b2417798ba00841c3834d00021a1c1c283cf252a06f43a5890f0e96194c30d833b03ce05dc1958015027a077a0dec61b04ee0fec2128423067643cc7869167046e44540bbc17703790e1e00080e3133a12741c38c15254e37942a7802517250e1e9538d34870b0ed400080e30d0e0dfe290836486fb323c6568ca9189e16f465242eba54e0b8e0e38de4856b2ff46088bd52422301a139cbe30a8a301a095c4750b1902ce35c8ae516210086059802102560f349bd412b80420df417180b301c6155c5fa83cd04e625d40ab8673025509ce33382730d16191433986710bb629b45fc86fd19d509ce333933b1852226c535402186fa02cc00080e30d0e09cc15a946300410ad615a83cd05d509ce1be82e301c6155c9e4827286fb02cc1be89db0ce212a440394350e4d0d9630182f1867645aa175c2f103da128c52084871bca34ec6eb42b5992e199c3478de5056a2062171c0b3079a02cc171837d01c6127417583650d5a055c48d84f9191d0bae24e868b103e1fe440c866706fe1ab44ff815705d6318a1bfcc730272263c2a984f914dd0df61e68321864231f21b2cc8d09f23132190c61314c213e463842f18d5a) (ReplayFast.packedGroup 6 0x2ad449b8afc817f1ad432c86510d6622a451b842b23be114c5f38b5315ea11f41ff85e10b620a4a005c5a7017e00dc0ba877b0d82186c1e18b8714ca002c158880904c5002e9408a9500ae01f435a82770016024422e828d015e2bd4354824301f2235c14940f988d22be40b08ab6817f1b0435a861b0b4e0abc3e1800b04c500de1a68095006e38d44c58103017e03dc053843925ca032424740bf806e38d41a6898b020602fc42883d1234902fe01b8e35069a262c081807b017e00dc71a834d1316040c008889903b62264164834d006e262c07c86bd002214f4a2340f98d7a00dc71a834d1316040c03d86550ca60f4c07c88fb0d220f241e189190c05076e3f18a9081f300dc71a834d1316040c03d80bf878600d201bc3c3006e02541a6861b017e125c2c59337283102fe04a861b08c200dc23d834d0c361bec2c284e6806f004497d8037017e0f0c5f380f9225615841af81f118f64b4a01bc03701da12aa07cc0110b4e03e205fc01125f61c72008c0110b4e02fa0d2ce9f16c502fe04a889907a206941a6861b07221e9ca0d802f27e2069a008c0bf012a186c89580110ad102fe03f80b1017e4a6c255401187860d3423280111c6a040c4c54011915a186c0ed873d25a60bbc1c883990726243400886510cb222a414992610d4211e42f0873a8e7b076c0f080950786119458d822b225622b430d8215019612ac69f8be6895700dc1e484aa8cd319a408a932f0f0e1e2497687a9110e356a334c095069a38d40d381cd0e790d0e4078343043235f415487a924250a060e682808a5719a429547818a8220bc95c87e7039a2c923bfc66b21011dbe1e489508ebb44948a682491e59031606288848eb3007c6cc465f8cbe1d6420383ff1d791d6685e840d1d711d4600d802d07ad1d366518ca08e77038c1f346278a4e158a227c44f1f3d10462088b1484df09bc11645ef8786008224ccdfb0bcd02361a586b30dc62002012c67d260900060468c7501c6023463a8b8517aa000410c8c030f22208c313868a80032f54046802518ee000460e8b850932291463a80210e7617bc1a683d1102a3164635899f227e1a3c08a898510451cee0108301180639443c8882307a21a2c321899e8bdf2ca43fe8b848003009463b808d18ea1acc24c8a4506961b8c400800104322e145ea8c030f22208c4bf868e804b2e140468c750ee620643c480250432300c5ea4025970a023463a866f00422f541e8802518b112665c2808d18ea126401082190bde046c4bf81fe8e6f1aec91981568933023463a83d1093117be04680e318e91266071808d18ea31642a883b51a49121e33e8498811b2e145ea808d18d6121c62c81210bdd1c2e0eb93ea8e071524380c1210a063dc43a745ef913e3182243c08d18d620e433584870e0229142a6811b265e1e442f786ba8e03121c5948301011a31ac4b8870118ee2b3497c87890f520aac9928c1c85570ce41554701890e2ca4180808d18d61c0c60e83eb18de2b3497c8787232e48dc6384487811a31ac380872b18ee121c373870a890f1cac30d84868e571acc36f88aa8e173074381c1d70dfa3182380c08d18d629142a681d3023647bc9978c690f1e12ec3a2818702b614fc23d931a8dfb516c15f408d98c21bf462c81cf01191bf65c2812106020c343c787d70f0e4bb437e8c770dca13c494392bb0e26153c5228c69189e1ad407b8b290e0230741a588008e030c041a0826118e11bf65c281210aae31a438984f118c1023660e8c610dca2e1437e8c770aae31a425a8701011a2912380c6b3159a30744558b29050a31c237ecb850cd62b3463086e506aa3e5c4578b29148a31c437e80a718d11bf625a91a707a2313a142c2e105091be610c8fba8def1a142c983c307a20f4c96a89c507d11bae5d28020850b087c14287cb28111b66433874d08160ff476546d196ae0b8457c46cf8ab6157441680cc806b08ac11480348d1319fc19d465f92ce3b0232bc6570cbe3c8c1258eda8cbf0954124911e8caf452c77c824d2215177616c83dd062a1772322cbed03a6315c61d46358bf61d2a0a4c14902963b02306c6e9100117de33588a4888304b47e8420ba756082a062c0c5088217dc1218ad909be3a2a2fbcecb09be3a22220c441049e092481f44a582a24e240a58fa680873f6448185f7094a010a2fbc903192239aa291cb4105c230aa062c52309be410c0628e8e8beb13dc57645bd9122221214fc29f05e9167e576858798a230c22bbc0cb263d15d61af80c71b81156616689688a670ff477e452395b2439228dcb3b0e0a03ec43e82550496050474544ff9fae3af40a1903689c319fc62444bd81c6209a25bc07d0f9a276224cc5fb0d41123617c8292890f0d34273856282fb05f4842817d1ece3f1223ad0c727f625a2232d12b006a08ac47d44638c024b02156c2ad13ed0c8635a885685af0b5c19044238d061acc2cd842288b718d433240979c8e37d2023c097003a011c47d44598cfe1b9435043bf8cfe0efa155c34b0555113625d86b5009e4ab213ec27d225910ee1ea88fc8873186425b443384824eac22a442d87860f4c47e442387aa13541e28978883f210c5e6441d9a16152466b44119686048c50743bf8dca22e21dbc9b12412274a1cdc6770d564ae46f68702872f4f5c5db438f98761524615438da4d2))) (q (ReplayFast.packedGroup 6 0xa36076828c893716644d344978b2618d2242c051178111a60e18e4885a3216c06d42c58d8e213215bc7f31511077627782b6823f1a1408f41b98cb62a5a0a1caa7013a27d41628ac5023612aa04ecab7013a1f643c8814315c207749978aa6813b06e4583809d02862b842708aed096213a426781dd82422a9a0a1c143160e06e657682c5158a06e458484fd05a22ada0dcc09d0dc2155c57c81dd08d206e45768b07096a199c2428ae10a26163424d8ad7092b469c5824485813a11a40dc8b07154e190c2ab868d15f111a62ab8af9000211a45838643090a2b842a1850524022064a258aec890b11a4583864300022bb427c920110321e245838aa708ee2ada234c55715f202746658ae10a860cbe5768469154d077604e81e303ba0cbc2bf8d2c865f15fc58380010a2222cc36780e3189507760f181cd0aae2be4370809d058a2b144598aed03722c1c3219195154e208c34687af06ee2b841a885130d060e24367838b25ea4fec19741b98a3234b204ec2c5158a077457081b915322a9c090848516122c1455b8301265e0d5404e8786890b155c57c8543090911a69438ab6837311a40ee8ae10dca2a9c58281210d5a00dc05381b9038e12f2234c2c506750776162833b028719fc1e881730bf62c0c28a860100022bb427d83e115fa11a40ee843d244a3c8483881430b46406c0cd904c88d31454372858d244a060479090bf087a50ea162c497160e0b142748aa70a162b844dc80e3156e11a43d542c5892e2c1c57684950fee079427e82c500422bf42d48480892f482c28a8ae10a162a9a24ac495092d142e28786e90696142c56b84850a862be435a88008a1f27d42a884848a17153c242c485156d12f69018301156d12ae4fa81d109562adc01c91ef1612155c57c44ab95fe2adc4fa854d265e1e242fa874e892f27d45838aa70236038c24b8aff0a1e270c55b4497960e125c40c87730d16190c5844497954e1e249978ab6830f046c2a68186892b27d40e78ae1156e2a9c2a88485a50e2bb223cc6670e6d11de601846984321022232c3e123ed057e218815f265e4f543c3445d906a2c22229c705063632c2225d00d0d3a407a21ccef50d3a3c02215cd1f06aa310a20ece4f099d10261e880208807112c0104399a3ca1b7c18a8319063e2b9a036c5fb00d9043e33d870f02e647943598593021e1bdc4ca91e1062a0eca112c59312d60e64318410f8e92164c416867b0e1e05cc8f286e10d3e157435986350c3626542ee810f1c3a0eec1128cde87e700ac00d92a504590e3632a8663097e0e321f1cd951d710f0e2a793928733013c2d543979dce44a412790d68723451c87b824f1e210e3e5158a19264e2a0a1bed237107e0f8a06fc5511a490146028823101be29f423b852e81bf037c1be438181c61a2a1bec05117423e3c5e18051046211dc70a42b187920082118c05104620ac45e18ba117260fcc5d442b18aae2ea40288a7d176e2e841188b930a9e0ac212bc3c9000108c60288ba11f1e0df45db805101c61a3c1188a1d04ae20843f8921a86fb2eec0288b750462095c1be8a150c321ad41c0437d97761ab452a423197522dd45dd835f01c61ab430c86b500a22e843398231176e12045bf85570c59037e5d48051174213bc2da88190aae0df45d94051871e037c5db83d11726038c285868f10421fc4028438f879a000206fcac7071e2ecc07183911786037c1b2883c87272dfc1aa8b7481bf12ec35a890b01bd0e461c7855717650e3e1c78bc307a219bc5c985450d5e038c2548156871f0f445c985450d5e190c25492908703155c974862e86fb150ca25435f977600dc50a41a7869a02540d3885085df1814174c35509790b2620c92248563513416042afa5e6341a0dac6e3127d02960da80a484a7034c1748253055e3cd41279102855f09541288ed284a7454c781825321dd0a8e36386c3128a0df2146c58327f9098e4eb856284b3149c5f3423389120002112c57d054507de035800083c3103400041db8e5e056207ec101112d036e1cb8cb9145207dc06d81db050a0e3a05fc21f1032208c3c480be81b70e0406d8cb3044a03f40ed8277245e164c1e48b2d0d6a0f4c1168919040a169c29440db99661ad4112859307921a1407e8b2d03b609dc1e9842d1056036c09840fd844a2a7c65983690abe0d2c2b09295019a07848f4808f02da03f2112ca2919722a7c04686f1044a076c1198d050be21dcc40c878928120e5a119ca9f011a1bc45f982250a921df42f48cb6844b107454f8cb30d6a0d2c3738801070107de66885491a0d076e0ed8380834f069c12d905083b7342401b8a9e82c34cbc3c392ed06020d34428889904b60b741a38f1f02b607344c540f981c6266205fc31105c21ebc3b68795029a0962036c67d0d3d00f64f5811b1541009e01b83d10362186c00591d30c361d2c4b58233006e0f440968653017e1a7c2748027000200f42f98ae1156e27d40368aa6807b333c6088bb900da2a02013c61b12d644ac7f48e8101f23fa4740803d04ee40740b08ff103ee08943aa9271004e33ec81284031ff9058623a93fb0e5a409422e81350b6103e61278245200a12147f840bf806e0f44096800b0676404424a880101c602fc3bb401391de004c41240bf8fd6305a005c00b07860f2405f845d15ea22a400083ff0812) (q (ReplayFast.packedGroup 6 0x1cc03b8def27aa1cfa06ac07300ee01c448088f1176e23fc0ea84b501a9061e3f4879d116221720bac09d00de05d40c48187031621d42a1886c8317151c2a88990831324042a38858830f05d404e806f030e21742a3892e830f2774037807300ee22c42a4879b022a1f9c22484af0a6a046c43a4175813a01bc039807702ea1fa42988875120224bc08d854882eb01bc01d807300e21d1c3ce8175031222c40c38858831301cc038885d030f07440c4410b916224ba04ec09d13c6042c2ab8c0d030e042c01d854d1256245c6f7874109ee1d3a0c3c10b00de2172085c0cb013a27740c3810b0316273471681150349062e2ab8bb70a92155c08d8bb68217061c03980710316155c5db810b1991062e04e807300e2268c0c5879b0e8a179c488418b813a062a0c3c09d030e37bc39f92ed116237bc3a387f511fe13dca1841878a4e01bc01d80730a66218447888b10f361d140c3410b893222c2065c06f110102764ea803b013a032c039807511d60d1447840cb813a22c449c409d80ee01d43cc88030c1e273c484893913ba01cc03a861b26ee0864108406f93ba00ec04e806e812b0484664406f8196042c0c7809500e601d40cb85cf00de072c83e80e51dd206aa0e5c07500e6423c039807505ea422c1b9895680df042c04a818f032e173c0e5847b0cf61acc037856504020ef404789e084030eec03980750cca0c4c84641978dbe19ec662410b8216063e04a807700ea0a1c100828f032e064c0c781c3070e490c82b8ff7028242a2147c0950dbe19ec039807700ea0a3a100c0950dbe19ec039807700ea0804147ccc5212108064b48095050e01dc03a81970326063c0e282011fee42a41c3814120ad0a1e36f867b00ee01c403a8cc51f1106962a48910831722c44884175922e22c44784095812a1b7c065c07300ea255c4f18939068a0d544d6879d083d025604a88aa813b01cc03b8075013a0d3404a904d02ea0a640659091031e42a40c5913b02a63bb20c5c095069a1b940c541758dca025407b81750b9e20c429d92991061062e28a828682eb01c403b80cb069a025482682951ef60a3c7c981d300ee01c41278e5e8197025437280f71f55025603b807100ea1ad43bd80951aca06946b740958ef6506c35a809502ea507c13a80af019611120bac77b00ee01d43c18e08813b24240c58175013a01cc03b88d1118222c42a4879b022a1f9c7168e0511a9027649c807300ea084410f809c831724240908549127105d60398075119a249c108821f114100ee01d86e913ba482c28a818b02ea0d2c19088cd117604842a488c0864301dc03a82870d6a1dec05485b7034b41a40d24287a09a03dc143899b0a9e261a0bac03b13ba0c8448481750316482c27486e909ce0d2442b83c30b61139e039807110a61504468417582ea1dea1e1c54f050e139c039807102421f941e188750fb21d1c2f345b180e601c443489770a8333542f3432180762774905851511f221b408d8549124d062e90585151336242490584e9031609dc090854910ba0d2c2a083210a9e0a1c826454186420d2c374880112410c8603a877b263a02a20c5c55103161d0c8f687d50642048c7184321a57623fa0c5c55100e601c408e818a8077271c19089dd007624242a082870a8201dc039853100e61fa43a3879d030e22c4373885d092a46a201dc03b134915263cb88b08077240490585491322145c4b2892f11621e643e483d100ee01c44bd8489007515262a49287125d0c864ee85b100e601d44e38881127227542a689091bee1854309832111c116c6373834b09ce271c143854b0c32261a190c321130d14ce4a4895d0aae253a285c363132513fe66384fe848b1b643a68243048a2214299800686530ca46c188da8293222c0a4850a846337943258230895712ac5db45ab95f62b8c55c84d11551166635d92030f220c041888ab9043e2c7a2c5cdff273508c618582308b0b50bc01b9306811302240004419883235722b4c06b09f639fa26fcafd1266137c55a455f89e213dc6644559825a46946ef800b01ed142e74e8153207510d6283800080af015c21a414f910a053c2854443888627b229ec1211c9d0a4647482908a5f21ac00045298eee346c65584851a02057c60b450f8d1205ca282cc5d079a25fa252cca7170105160a2888503a505160e980c18a16129428281450181142e465895f049e09247ee4505894a4e1227cc2cf0ab113ce06981d2897b282459189fc8957300c606436f89e60dba24ac3390f6d07f633581fd17ba1aec16e82190f3a3e2c154403d807a047409089e6873730b40e94129809a04a4197c59b27d9099628c93be83a72adc0a184ab1a72074c08a8aa70d620c04132920283a70cbc553814315fe12ac56b84bd160e125457c8e1f0a2e00042518489073627d40e9811b1fae07b419c900c873712f4583832f092a2be470f851700022bb435a84f909562b5c55b86b1154e19ac0a18aff07362b140eb89cb0dfa33843958b088737050c69c8aa70cd62bfc45982ab07362c2224acaed096a12ac56b8aa70cd6125227ec1d70df90e6e373834b06720e6c30891ab19c113e627c8001079a0cba27cc14315fe13cc57644bd89562adc25e8aa701c61a3c40c86f9004112f60a18aba89570f44197c14301b60cbc57041a58d6a069206bc0d7235d) (ReplayFast.packedGroup 6 0x14403788190fa6038c06f88c902fe036c0af80dd10ee155c44440dd80de20643e980d7043217bc1e9805101c6037c0bf815f014a036c06e88c902ca079c2ab855b102a157441686cf069e127c3b141e781be2a2a0bfc59309964e3425784b310e61ad448c415f80a2038c06f888301c6014405280d70432037c03788190fa6232406e815f02cb164c06b821907a617bc02880a50c162464216806f103235f40b2817f094905962c980d7043210b405280db00a20c041e980590bde01bc40c8d7d12320fc40bf8a07147e05944f7417f8d0a20ac261823d0262096c6ad83510f49057e53c859307a610b4028806f10321e24997868501c620ac098825b206a0aca06ec05101c6037c51740d7814a014403788190f12035660186a6814b01442c9868500de20643c484090432035406b830b05fe28ec1e8806f10321e2410c8c0301c6344405240d581aa035e204822900a201bc40c87890432300c071893b1382169c45440d587a21414028806f10321e24204821918061a14688822304e6159a02cc3cd00b10296510805680b3016406a82b10bfa0f24028806f10321e2410c8c0301ae142405240d798062c5c5e38bc517920c2c30b864b05e5029603788190f1208640718ddf06164694323926f04320c2c3258c0316322fa45ec8617062237143918cc914460d2c0f2823516c21c1202cc05100de20643c482b10432300c1e487d3079a141402c892d1252513c49140598a0a17f407188a90b260f041588229014a0f3402c89190e4a13048e1829b01c622a4343833b12da0fc428f40d586e2360402c40b380de20640718667100a04e460440a584560f4c01040a3a806123a04fc1210621020e0f2834b0902068ca0d826e80af11e4320864b25cd00ee01d805680ab00ec02a40778076498a00bc03b002d016602c80090bfa164c34283c1079e23f43db8e410106126c9b58add047e043422d93ed00ee4b048f293e711b501de2fe8083079e126c03b822d079a0f0402c8009079e23f434285930bfa020c24d882b01c601dc3db86cd26d608fc72085a915ba043422d93ed07920ccc6418215013e1b5c19488db11560ab43888528813f0f3428f88db07e24f9a041c68500ee1edc1e0805900120f3c47e8e410b26105c199800d0ea501de02c80090bfa164c342875b079e1d2c1e086bf11fa246403b8417066623d411e87bb026101de02c80090eb61afc1e08593079e23f42fe874b079a0a4c07183c90d0a126c9b588f5105611449f682c5070a320c04f80d500ee2cdc5b38a0f08222d640af8b1e80ef1c447f1821f0b5501662fe808300b20f3421082e303e601dc4d984f1134101de2fe8077079e0f042c98f0f093638a4342839480b3164c2fe807726d6458424d80a300b210a203bc4170bfa020c05183c92186459420a91691c521a142c985df0b0207cc03b872500f2113c4c640778bfa028c2ef8083079a0fbc8b581f31c521a142c9858100ee223c57784f115c501de34282f524d60b0c03b80b30c75028e04185fd0d0a1b3406183ed0792430c20b85930bfa38a40f983cf096e246419988f481070e241c085930bfa126c9b591610a0a45ac02cc5fd1e1e10848b4805922ca11f43b7405981ba119c2fe805907f616b457883a90f6a4ad46ea92d90106028c314832500f644dc8ad80a52129020e1e685fd1c52164c3428e4103ce23d41d980790a4e3e7c21b817f0106035a0f3ce2903cd0e5648c88f503cf04349f681e6870317f41c043898bfa1b341c0c505082e45aa1b9c659091e468c0574345800a17942828c9e86433a8c12042c19a9e032409f417182e20f6214cc55b00250a5600586d28527121c3619376851f3c8434e8f2284eb340c13a828787d609fe19c8367039509d61008af900d609d45d98c3704fe2d5c17a86d1043e337427d81eb19820a1c67c85151dfd0a1e5d9874f0f120a0ea048c0684ff080468186df15f201ac5d986b319ba13ec6038301115629e40e8811b23f20c3213ac275198209fc67c854b262109fe1008af900d609d46608d030dbe0fec28a806d19ba33f4912846484eb2ecc1008cdd208a301c276830102420c343c787d7099d09963688c3684af300c60342019a060804680800104ca2ecc67c83cd19821c0c2318c3684231244660420184ae2ecc60382010bb6008410c8c030f22208c1c04201980e2ecc67c80210432300c3c8882305823372091c12307a20802091c68b10321e246018a2702462faa100c0e30d1620643c48c03144e30145568bda834f069c3c98930839719ec1c48475044d048e0918491062206cc7e041c188723bfa0d2c1211ee1065e13d827f21b5063e1ca82f483170ff40004189911e074a0c3cee11e4616e479a4175a45e377c221408783ca021c0e287708217155c03340d597762e5450f8bb516ee211458a40cb8d66194432c88a90b96038c2f183e705250276363845f09d606a4081889680ef028c4ca407183824a0413a862b005e4b9419b403b807601bc49c88191afa22c4028803a80df038c282868e807700ec4ab807100de2382038c071121201d610f81d280e32424038807385c2074a038c0cb00e201d4141877923da046c188406f80de01dc04e817500e621d443d885910e2061c8c7407382ea027401d80d500e626dc4a48def0e7e4bb408540738076255c0ba89c70a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc0d985110246074485287151eca4804a1a92af0432206440b882106060c1420187410f121f6c3998c5b00a605640aa80ab00c606dc0c281690e721ca400b813b07b64d3a091c0f9186d01ae53c82750216049c0ae80f901e617b409181d10d9607540358a5b12aa1d820eacbb30246074408d80391561057627d8cdc8247049c07c815d024613ec617412381f2042c09180f3157e01ac786868915fa04a20aecbb30236048c07c8c2f0ad22afa093c1d3025a2ecc08d812300d639fc2838cc0824703e40918a7903a230da091c12300d6074a091c0f9021614540968bb30452048c34b869d09d20fec0ac872f0f120c3417f88e51cd625543d0828b00ed048e7e889550f420fec6a78846821703e467c8c37043a29e40ea810b1a0211c466e410b980e03e461b8a7903aa09d437e8cdc81f32ecc07c815d1a0201bc40c878916ae0a0c0e940f981f205740288d0081f3057468080f90016008410c80451a0619bc071812281f333e40ae8d0100de205c8cb80451a0603e491b805919f903e60ae8d0101c60114681883d01f20b1c08582770ade01bc41087f1103235f43378bb3180e29e44de8cdd043a0c04816932706b613d43f784ad0ae605ec0708379068d042e2b7815d1a0201bc40c8789008a084401081270432042c059421197660f440ae8d01042229e20aec15d050e158a0aec8c30002482c28a833903a604b4035815d1ce908a608d812114bd069e0908cd8826b09540e9411d86aa34ca08cc11d076d043e2fd8557021d042608a81a6817b02f44be40f38a1e0cf206fcc85176d027e37480a7052a22aa03bc135173e08aa02bc51d2415011e0718057008e037c02840478d0e121403788230f5e011c0228c2b00ae33240ea837706f60ae440f87f910321e2440b80e300b2046466881d3199e265c2c882e50ce22fc460190d906a6193c10d82430b7e170431183ab00ed015e02b805114ce011c02b806f10321e24071805901b6199c08480f3013e2012084c05700de205c40c80590f1208d410c81090b1e28bc540822914e108d66018a2e81bf141406f40f38d62192c3568b730f8e0c32046d40903a5015e023805700de206406d8687011a121405fc06f10321f4c071858b1bca19242668cfe811b036c53e808d0efe2e0a02bc0470d0e019c02b804700de20643c480e301b600dc010821903fe08c202bc04700de20643c480e301b600dc010821903fe015a023c0470d6603cc37088aa808f01bc0718557008a011c0288235046e02fc61b423780de038c2a18c2b017f02fc0e942359682150c5ab404780de206407985570cce011c5d8880506be2c2a023c557046a011c603423580de20643e9804717fa2fc427788c8808f155c9e4806f10321e243338c0304320ac41da880510321f4c023420b903201ba02bc667100a015c5d840f38a0a03ca0ffc4a918061c9a079c0450aae4f24037933b01c61a1c02c80f307920dfa092c52105e103ce34386670e4203cc37a4045a7320112084c68700421da43a5408d855e14049cd4047a61a23249cd4045824a07fc02282350dd501161058045024a02340ff84090d061b8c662810901c61a1c2c989b506ce22d44be8983056202f405b8603008e14841a280008417049404681ff081204b20ffc12507a2049434180450d66082c1e9822c824b01641b380210d061b8c4be88b506ce02f416c922f1bbe04943d241dd90322edc7dd8c0c82eb120c36e4125809e23f2085cb0b1806344204fc09f145a18544fd409f8602027c97c861513e5027e282809f140a280c4098a0a812f0164301404582ea155c34386e3012e049404680a7008a29a408585a501c62f848d2851f027e25b2092c1750aae1a1c28f81750362038c0ba8687021604b46c89399024a025c10c855701b637940ff8b0a824b05d409680970432155c06d8687115a042c0719423024a08f47fd825b046e07fc58681dd161d08de07182671776311c11b426781c607fa12dc0db176e332460692e30f5508f607180db11ba217c50d40978aae05d406d868701c60084456808d0c32042c09683c90a4a08f44b5902304d2286c46e86710c2a025a11ec021046b1a1c02c876882eb102425d804f27321a0c06a416f897648bc6ef817502de2bda0c3c5af030d057e0af80008457406473c840d203908a633c8266842b1e243588c03142d07e6300870e83e71abc6c541e78d321a6c798417f8cd64eea0b2d2030c9a0bb209bc36d026e08220afc4ff0e0a197c20683ff1b2a39e2098c4050001035635992ac814b103c3d58d111bc9027e50680df167d0166282805100de20643c4809f180601d406a8059014a057c01b81310a862d02098c0d500b201440378819013e1e246018219014a057c06d83011afa18642c983d3006e1a144718b57085a1ad42ab882b09022db409881f9164d057e02c805100de20643c4809f1806035401b80a50fa601d45a58b40813f016406a8037163a027c03a8050813f01440528bf100de20643c4809e81af2c7430a8c1280b3014403788190f120164010821918062f8a02cc05100de20643c480210432300c05280590fa62fc45fe91e300010356052805100de20643c480d70042086406a40d7814a01641da80d68017002c1f840d7814a035c5f880a500a201bc40c878901bb06c499740d781ae08641e985ef014a) (ReplayFast.packedGroup 6 0xf4435a80e303a61a1c04080a507e20f3402c833b0002180c0fa40a5879a00840408219008a038c343800100b2489405284a305f2180c1c785710c422a12052d27f17c203e2040c021009e086435a80e30ee620643c4866f0d5601140e9844d245e08b410280b30b52169c1e680010dda128c34284ab10d60be4282818f014a195c2a58081030e029a059c0c50042013c11682050d0e1ad40e985a90b4e120417a80b2818b05bc01040b38676223a023c2ef0681011602380450812086405980c50aae03c2062c0470812086406281dd00dd03c600b86af00de20643c4866703fe0144601821310090116062804708120864023806f10321e2434180450d661a1c25586e100b222ac19d838d01ab013c06a40c580de20643c480470a0a0f44010821903fe0314023806f26761a0c33381f30446005a062c06f10321e240ff856f2676038c33381f3042a005c386823081670f4402340a797be300c5c7409f898e011c29385430165021e091830e8103101c200914f0492449a038c6e903ca0fc40538087013e26ec0d78071053a020402d408f8d3a1eda038c3f10c3600dc04786e9014e027c1a582b503ca1edc1c1831b055236a41b1807106ba068a047c6e9014e00dc9cc83f10c36230c047875b00422a4c14a408f879a0fc40f28169053a023a048d29b0a15023e02d898103ca26ec0d780818d520af4379406b97ba086403540778cba1ef470140498cd620a201ec5c70ba21992009c00f195a153c67b92871831003e009803d001e495405b8048801f003c01e80810a320d7428a91e10afe09740d04049810200f428c8515197a003c3a8835d0afe156c2ae80c50026155c33d86b30dca033403b82f501e201246d6810f045a19ec4be847508d24e843638185167901de040803d0a32145400787510555003e04085190a2a00f48f093670afe031400985570dca01dc05b808f012248bc0074091a59a30e2047c0b7259a35c407882f5001f19ec35983eb0866003c8f2817103a501de04085190a2a00f43a8855b0aba03340098077069e0da413f40778102146428a8937018a000440d85a300ed00f601e80b70dca02040628d530ab619ec2ae84f90d662b7c21686cf0836072c5ce861f0d3a024409f810d0b42094c0e9403d810203146a9857f0ab615742ab80cd007a023c04e843e80ef04b40d9403d8c32050c8f283d3010224dc28a812d018a146400080130aae19ec35986e5044a10cc03b803d0c6205c6069897d07060bd20a1c0810a2a15fc2cd8091001d03ae9f693f0818b15ec04040c18b361992040c71701020eb420c40818e2e157433d86b30102166c00c408181021c5c9058013069e168c40d408183a6050c4b48d2d0e2e157407580130cf605c42c18bbd03c606e419b8885048a0314184800101824a249f88081071506e64b493c50b9a06e20b8c1d3028625a469680eb2416004c2ab86b30dca16342ea85bd00860ec42ee41438e2e18040a1408180fa020446941439a5a0c6418d80eb2416004c00082f50286091417a80c50b0e17e40b841b988ea08ec97740eb8b4e1c5a009c0eb0e2e169c00941b78492074a075c57b01d505a61a68cee81d71464075855b1a9d03ae00985150a3200040b4834d025a03aa0b4c6b30b7503ae2d381b2812319ec359855d0031004e2ab8013012202e407780e701d618743af881a81d705a428c80910172353c0b485190002004c048851501de03ac05a86b30dca478444b88ab027e003c0d9c1b100ed003e34e800e82d3004c04880ef01d64f7a048c01309f2024490582fa8123004c2ad85190a2a13e4048801b005a0f5c45682fa812313e406689350fc5004e33d8091054e004c2ab855d0531004e17580b9016a02dc2ab866d002612840b4871701220a9c05b80b5017234b40d980ed0cf606dc31c8968836f1acc18d8129008506ce33d86e50c5606cc36d831903721a020d9c67b0d6625a42e185cd1815004e0b48091002505a62bf80910af603c2048c16905d61b940d980910aba156c06681b708360b6427941b78d3a1b3c56f81ca836705a428c8515009232f430d84970b2a11d40c2c69d073505a6372816902ef1acc4554169a4161b942e282a50b19004e38b80130c020002009c3fb0aae19ec2ae855b054e004c05b8d4f0e2e34b435986e502d20f2c00c81850b9a1b6c0bb8336830b25a418c90b082d30fec2ad82a71a9e497c12281d282c3005c35a80f682bb155c00b41559de642ac0a3905a81f30f1401a40ab8cfe1a8200bc0ab002e03e437392c1092a04ee2d191a8824f3c841648f3081f303e461b4123878a10ea07cc0f91765046e286800082173e5c0e9410986aa07f207cc10916ae02ac085867f03f21b9400b88930cb603e428a844900da4da491284df19b903e600b803701f2340c66e811b180e00dc30d834d0d560d540e381fc82371ae43ab92870e4d042e67c810b00020f34660870b19b9042e00b810916ae00dc64c8811002e04240558b57006e33e464c84890a9609d4335836f19b9042607c8d0304ee0dc413281d3043e26a460340f98d9609d4055c0170156340403788190f1200dc010821904ae2eca055cb571a0201bc40c878903a60a0c5d9406b82120582031c60100a719fc387401794f22ecc08d8017040203e461b81d10072301a00bc06b1a0229e45d9811b0216)) (q (ReplayFast.packedGroup 6 0x26e81c809681231ba41a493952732077c07892de811702cc04b89af01b900ee2a7843509a5007600e803b0361007608a81e506964dc4374801d01ce0e9419c8071022a07941a581a30dd24dc400e80e70c4a0e940da80a9011602e40e2929b063a0c4c31b8665121e08ac0b6401d822a07941a581a3023e00ec9b880cb0a4201c40e28091042a088c00e83c90135024604880ce81534c743c180ad015216dc30480a681970d2c0f293710dd20ce43db80ca819f033c19c803b00e20794374834b07420bdc08a81a3038a080c2e4848112860b3c165937126ba047c5b0852102761a1409c413b86960e849ae83370cc20b7c09cc0f1090a05540908138823f07941a581a316c2010a065c3a50d92039c15082a2807700ec08a826f26e2016c0678071248d00ee08f86e9022a073c11c819706e215bc2bd813b26ce2d8418d802f005200c4191831f1aba09cc0a6817b019600ec10082751e4505ee30181ff138100ee0a6831f06460454065820104ea3cbc75784531dc20384233817b035a00ec6a1427584b6164c0b84273937608042cd826984d242f4862823d1d7909a61348243048a3b02134ceb903c2430209dc115032e358437482390af613fc134870504de04ec4dd8141126504ee374813a84df073c07c426983c209141f142398b1a31940214197822a1c6425f8513023e4d9c021411f839e079407c40f58dbe4f144be80c71b7103be524823d032d03a61e883cd047217b423984a701de03a407a811e84cf01144d5425d814a463c06e4239847205c41e6825a847317b4133825d04b60f1c21082390e2e36da133c5ed04ba33b413385171929099e96087171a2e341461f81d70dfa3042132c04509b909761e685ed04ba03ce0e780f284bb05c412dc23703a5095e121916884a706fc6dc400187b60002124c3df000109161ff800084871004000423d880e000211bc5f3000108d62058000846313ec000422d87c20002115c5270ad908a629384c4844b149c22342238a4e2a4200bc53f002d05ae0b58016843b14dc00b42158aaa005a109c539002d0846261801684171ad400b4201839200620ffc65106e507f616a863883eb0d7c25441f3801e0b9a0eac4c703a9002e359800a83bf1ad414a41dd8d5e1e020ecc30908b507560dc80db0a860d2c0ea40058cd600120eacd21002d06e60ec83d103a9065e0dc81971f0e09e47c84197832e09f20ecc0bf0aa602ca0eac07d0aa202ca0e5d0b30d3a42fa0e3c6af02fe30ac29e8d8c837b158426241b9a1b63de413d90e483670dbc00041af89d24eea0b6c16d002d067641d878a800b00142cc418f800a10aa0c2c00506e905c60028d1482df00140de4169800a3a1a0abc00506d5050e0028bf6827300145d14125800a20ca087c005056d03e6002819c81e300141f340e3800a277a06ec00519e9035e0028baa818b001462140bf800a32aa059c0051511029e0028d1a814b001468540a3800a347a04fc00517c9025e0028c16810300145a6407d800a335a037c005285d0166090903880a300142c24047800a2daa022c4bb002d01067dd8bf080432d7c1708c3e800b0164010804501c601040bc840904320014040850500a212743d58c18800b005c0108409043200141e8806f10321e24255933b0cce07fc0f9404180de20643c48021000a01140718667182a0f4420480410a0a127410c84ab00a21eac4a0870d008d008603e806f1032008402880838f1203745f8407d800a014406d8dfe808f199c403880480430144022800501b6141405f8c1500de20643c480db0cce00dc010821903fe2012020c021043207fa005c0b90145001602083c9012e011c005804501c61a1c02c8603013e020c03e807924fa4a6c929800511cd027e02380410c321a1c02c86030a0a025c1e880e31bbe1bac32c84810249020e34380e3008e016403784850082180c40c87890c32141404b83d111f6086418881150106049204bc04107a201140058047262a074c333809700de20643c488050c961ab45b492f9177d025e10586b7262a2a2c0ec8cd8808f01040058045006e0f44282868719b22a2c6cf848480831a1c242806f10321e240108219001601146018c188017002c071877310321e240e9805100820c4410f94728083025c005804103620f4402340978016038c0288139254e0f442c540478d72038c355802108de05bc04b400b808e002c01082190c360d24690804101c61dcc40c87890d5607fc04bc0210432014444e8478808f010402880970d72027c023863f1bd62ff2023c0e30ee620646be878928720c0454280471471027e028804101c61dcc41187af103235f43c4809f014a029c393409780a20104071877310461ebc40c8d7d0f1219bc3558157012e027c2a980a517c6029e1e88bf0814b11dc3198c2a813f28bc23b8a66812f19bc35580e302ae1dcc40c8d7d0cce07645428a39145e40b474182e9206a1324303833e808305e402080970002008410c80e300a24c9c3b988190f1219bc35581ff17c6077c0ab8bf1010209ca04bc3cd0082008410c80e30a0a014499387271976481a020c3c902f200dc0288041002e0f4404b800101c61dcc40c87d30f12074ca048d191681025e06b809f17e101061e480810d0e025c30c86b501c61a1c28281250c1a120442580e30d0e016429080408103) (q (ReplayFast.packedGroup 6 0x22e0088b7e810700441c94077802225540df822a80b700140088c2b00ee3324007805b174101de03b87ed0ade32dc2af921c80ef020c5d0403980722fc2038c0110a45016e0d88cd90dde2fc202bc18b000d007600881b1011500460028339000a118c00281d301420044096920b0a3a00740fb8e748023001414380a100e2079406d81cd00b6025c5f8805b00e2073405081e501b6025c008800508c6015a008c0050cfe02841a586e7002233445a0826100ee200202dcc1900e207940e680a101b63364002805b0d6219ac90584e90dce0484040932f00d246a48f69440812f0014355805b241613a4373812101020594034809680af02a40028057014201c40f280db039a016c90584e91e16020466493b11901015e002920b00ae109c9604057800a01c40f2805680e3001404e80a12416026c038851c81370014373834b073e0e9404d809d248e482c1ae81a8813b118c002409b800a1b9c1a5839f074a482c008809b0386080c2e4809d1c5d026e002834b0dce0e7c1d282cd00224f3202dc00508c6001419c80050142016c096920b0a3a007473a8c8703ee2a949128aa3011f08b4804405b800a0284905851d011e0d2c0f2809f00b61edc826835d0135023e002920b011e0014057834b0dce2002057c00508c602bc1f58004815f074c5d481f717720014050920b0a3a0074096822d244a39e2053ce7504864022052c04d07d1028e002846b13a21a74797814720ed025604a8bb6813f0014905869d013d015e02b80a1800a0ce400280a106921edc71785a32581028600292c10cfe482c28b87b709aa074c050859b078a0f542d381f70cca23f49358bd68143001433f88e302460302047c08f013f4b04002406782f6019c8b0409b835202744a940978c2246a2045c1ed0c8a1102040c121034a076a03fc4fd16e901f627e8bf080eb4a1c606406f800a19f42fd899480cf07848ae4059800a482c0f68317008501461e684a28093001434f867d0111011e00286e5001e4f7c0c080ac800b011c04d86cb000a012401b810e80930014062809b009206e404b8355008e0d3436584850cd6001430d80a30102056c5b08905122a0d0c0a0814d20aa3a4a024c097013601bc242866b015d011e03e810b009201442428047016601d407340518216016402883cd02ad0146242810b00ce012402c866b079a0292024c005013e01240ca819116c2029a024c049013e05ac0ad810b00ce12140a1808b014202fc08a807f00a102fe03381a926f215aa050c04900b2022c04f818d28c60992045c09f00b20124105808b0d9202842c4818d04c9028602c80490116082c36480a10afa0992050c059013e136c5b0800506760282045c0590092027c36180bf04ca371c2c680e9011502fe2bf8059013e252c5b080050326029e19d88da813f0124085808180b201147d5801680ff020404f407b80f601fa024c05900920f440a140a381ba02fc25a80a28093042c065848502160374357804923ea029c24580be8147469c053409b8136028a057c6ab1052465c15f80dc812302bc23d9418810340e448a835502dd01f6062800580b201f402c8005008a082c040849301c62702045c26526d2168c0a4400581220074002848500e2022a002c04700b20f4405f85450c2e1abc048801d000a1212078c06b0355027e606854b013d02960a181b9014603740d980a48123042c04080590b260f342518157078a0f5457a8627008a2cb448c408180b2020404883cd02e2180c12d92250216047206bc5a70111020602c83cd013605c4301825b02220be40789103244a05c412d860303a6461411680d7043e0202088c17104b6180c91783f503a604440fb8f22823b128c0ab917d022308b406e410b87a2016204dc05900fb0f44033406b818e483202cc05900d6121403e8619012e075494380dc80b301f405f854f0136121402c809680d71214035816900fa06e404d852a81f30d5435586bb023a1e443ce828080d7026c03e80c50216028c03380f9090a025c035810b0146121403e80f901362f742428075008d042e24280c50d9601f404d8097031e042c05f854f00b1042e04b86690216011a07cc0db0a86057204dc0dd012e01f435c928709090236088822880a3014404d4067811a15bc03380db012e1214180807d23960372033c0dd090a019c07c809700ce06e4037903880cf02fc046854b00ce0d2c27b856f012e01bc242866b207204540ee946304cd019e046856f012e1ac40378485030a19ac37a87d502ee01f406e8067271905de0bb808d0ade121404b818500de1ac41809203022a19ac06281af04c905de046856f090a025c0c2806f0d6219ac41491f5017e097421880a6811b02fc052815d0a8a121433580970d6201bc8e68177008e1214046809682ef02943708177014a057405f8545012e121403780f9207106d6363939e835b186c10887251c3905d66dc81750c4d068e05c80b51b71065e52d8ebd03163ae20bdc17b047a0914785417b84ae3c3a0b6d0f3046a3b220aace7d204208f480c413ba0c6459c0a58f0a827308d4783412b8c263102092c7af1721047e45e88f311da097c48940e78cd6011c05f85530286039c2fb8289003a0492073c6ab0d5e057405140cf8d0625e2065c545017d01fe03f8016815b04ac115407980f22fba054c1f703a5) (ReplayFast.packedGroup 6 0x8ac3ac82648023028c00840078eba001c098802280930c5401e401180220124034806c80230374018804b0452012403480a302fa2bd40749225039600160be84d90b4e01342d1859b07a20f14364866501fe0d340ca82ff060e23f418988f7026a005c1688fd3000a480c00840a38092037402593b4809300c4025822901ba2bd40bb8049014204b482780eb07ea0d7407e84d91002156401b819b033e1f84051813504b603bc5af40eb8062012c024811301ba02840bb904f06ba15640524049809603740188af5009103a62cd80ea809305dc02480e9045201342d1859b0332066c07f41cb9a96390c0988e3880d3012c0e9803102f6032c034808905b63cbc8c381311ac245f2034c031019607dc1d38f2c8097074c06e8069009503d61658c6d0481001607a8004823f072c00240118022047a0cbc1970009071e00881c682570044095400b8022002a007c00f0009095627c800480c7018c002402180220082009c013000902ae055800483f307e400240f381e600120f3c1e7000907060e0800484a70a3c002403f802200fa126c0110b3d092e008925280db01b4002424780221172122c011097908f61cc80048473125c00241f3800a00440f9422980221a22111c0110ae9059e0088166842b00442bb42118022161a107c0110fc5080e00882d684030efc0024025804a00120ffc459000907f6243800483e300441c341ed80224f8a0f4c0111249079600881e883c300444aa41df912600120eec7670009076e21e800483ab28f400241cf90fe00120e1d377000905ce0b98004837734b400241b98e1e00120dbc011280506ce9f78004835f00449f241a9a78a00120d2d3bf0009066682680048327479400241918e2e00120c7c01125f50636008920e830b25a400241818a3200120bec69f000905ee34c800482f31b7c00241778dca00120b8c695000905be33f800482d719f400241698cf600120aec5170009056e0088c3c82af004461541558022309a0a9c0111471054600882fa829b00440f8414b802207b20a4c0111881051e0088c3e828717ec002413b8bfe001209ac01105e904760088ac0822f004456141138d3a0012088c6a50009043e3518004821b00445934107802230ea071c0111889032e34d800481431454002408580222f3a025c0050c020f3404280a1040a2bd47978add020e04140258e4124ad028600880051e5e3b341288efd05960bd40b3912b092e1cb2042c0050c0202140508ecc810b0014008860101960bd404240cb95ea00140888601021e02167978edd04963bf2034c0dd00d2042c04280cb03a6038c086810f02230f34096410f853a0d341e6800500220a7c826857519dd043605090cf049a43fa071c01105ea032e0718085221a042c065914e810b001408580e300d20374018810f0cfe0c7c18c870f20be04348a481470d36145c856812d033206341d181790d92374c7ca9093250244bc04290e90c36370a087c06901ba00c418a810f09b23902087c4d9165504368a6814b20bd042e300800481d34f7c00240e3836e0f3407140e7841e0c82071c00501c600c40e98255049e43fc867869d21fa0c7c0a5904681c703740e982dd00d2095402585a7224d012e00282051b8616841e0804b0cfa045c9f6834d07e623d2025c005040a012c190867f27d9037600280e70c02004406e902105ea03a206ed02101d2004400280e701c61b7c06e8775193619f4087902100120a440b38fd702020d340d4410180221912071c011000a039c06e8c9b0201024e1a680f703521b2404982fc81bb004481080e303a6037480087e3000a004408780e7006204342b540e3800a042c0879021001219ec36f80e320020a4427f410b800a043c085902101ce363c01881c902224064029856b0cf61b7c18f831b16c23fb480986dd1f8a16cc08981fd20023fe406e83608227001400884f902ce39f42ba817d034209344f8405380a60012088c3b907f1043e00890210aee03a2085c0050022039c018810b021b1a2438740e381c64082085c0110d960406810806b14960bec074c0e32001039e00280e72042112c0749019026239f2074d2250022039c8108e7d0ba63fb46a78577036e4002073c0e701c6400400885771a9d039e2f6815481c7074c06ec2551cf9032e12681d280b7016c53340c580b6297205fc0110e3d02ce28184f7172d02be0088c3081531cd42bc40a181424ca489340a1848e4c8204fc00500623cbc34e8f2c80cf02a444b40319c4a3c2c04f8031022604ec0508b01112e019c054c0050d260cba050c0a1216a00c409d857f0022028485a809f0062044c09d851d03da4bec26b818d04a6005a018c011000a028485a81bb1e16027c7129361027e4034018810d061219fc0a8866522ce02a428a92fb239e166c03340a9800a19fc71283090cca027c28e859b08b102867858153029a27448b380fd2019027e00280111e16028485a8153029a27448b3900d0a32145c0808d63234a4f0404f833522ae43c47cd81790fc64504127852c8143001400880a103763c2c5b09361201a05448b3851903da00140088f0b201a05448b38519084a0aec05540a19e16418c0a59167084a00140088f0b20c6052c8b385190aea450409a9168813f004478581ed025a42d40a6900c813b1384002409b841622aa04bc23119d9)))) (q (q (ReplayFast.packedGroup 6 0xc411c81c3011a02d496b801a806b003c10a820f1b7100ce00a800f02de088c0df80d3063200c2014c0150226074c004800d001e147400783c9079e00a4069823d005e08e40e184d9042606d400d4029801e05e40b781350446092c03c861b225606b401782d300be012c080400d802a00240e98113001e05e435984d509b600bc06981350446024c0194009802a1acc0b7800909aa021c18780bb00f60c4c0184009801e14741e480088017003c111825502ce0682004c015001e147420b800b001a044c00481ad00ae00d406d821909d2071c3ab8a6128c21c9a004c01509b2044c0078029016202ec00481ed027e1e7c382400b802a013c0bc86b302de00bc00585a1078219940678313017900d600780db174212a425784e90069003610c800f0d6605bc06a8ddf24fa12bc33184d509b2003409b82090a3a04fc1a883c9002a044c09a81d301f6003c06d84e90a3602540e6803d0242055c588817f0c961bfa01ecb0b174200d65b991fc8037052c096801b048a237438340338202017a018c00f02f205d2017c0150d660c642ee8184803b01cc00e8b6d001e2d74180870316820f34039800f16ba1c0c5a0821109ee0f442518b3503ee08cc2a5809f0e9e094471d401d842200541148073003a2d740fc81f702ee08c40168b41014203cc03685ed004208b4093402d8cee0d541808f810339007627e821080370054096822904ee06c400d801d026a01cc0e9801f83f207dc739401d803606c4096807304ee04d40a581011f9d006e0e981b10116087c188878f0fae055c05792bb02a5005600a81930036109400f401b803e00540c9801b0846003c28e401b803600540078162803700b400d801f039e0f5a00ac01502ee1edc00e8201005e22ac0d8402f802a07fc2d381d302ee07f400e8201003e060409a82f90722322c09081f706ca091c77a401d803a005410081ff003e06040bb81fd0f6e22ac09682c9014e15ec018401d802a07fc00f817703fa1edc033813503fe007c0c08fff05920084047824c802b007c00e815d0029007601781430b2601bc3db80330121005600a801c806703243d88d4f0a5d00560c687b7005e00d4019806f002a1ec403480910b8e02ac36281f0802b05bc04e80c9027a00f400a82c10bd500f600f851d0f6e05bc193828b0a5e135401e409d8f6e01a404885c70bb214ba048c16f003101a60b7806880df007c0c680bf02de0cc4184801f112e236a019c035031a00bc0b7801f027600cc5b08331082e0342019c01f031a0574017813b015602fc362816f278600cc1848330806b007c01a842107c900d601780350d8a07f201ac18d012206cc1968035005e4d8c037801f02ba04ec01980aa812300d401787b7031a05bc00f85cd0bbe175c29781d902ba4fc40d74035838a06343db803502de060a034c015003100d6017823f1496120c43140338d8a0a5c424402f805e007c0ae842501561b1401980fd03d20072019c01f005e109405586c502ba00cc26c80d9003a247c1014033806a00cc2b5818f11b500d600f802f0f6e05bc0ae93f1020a0d5a019c02f003e109406387b702de083c22a8188805700ac0e9402f803e14740b7862700d6082c0228455031a089a015c1d71b2e07ac04087d9049e0492010c02103a5007e0b78111013a042c00f4025831e1c7200fc025005600c400f8088805700ac25183d1074d00ae01281bb149601ac015815122da074c01791350066038c01a91630c123472019c1bb149601ac0a8802b22da074c0179135228600cc170803522c618245b2816f021e2b4c91f9416806b06ec525847b01e2334a019c1bb005645b40a38621029100be92f9416805701ac31e401f803e0b2409c915e803f062c1218f0c800f165c019816f003e05f4361881d25aa00cc1fa8006803f00cc003814307e9002e0b581432631001e0348597000e09b49b580d6800f01a400581350b4e001a005c0690016007c2cb8033005e00ac01a88fd042e09ac0a8800680d3028c0058cbd0c3200cc015881d040a08340a1823b02a201a40bd8319015a18642c687ff03ca02440d5870919bd02b60518cbd0c3220740a1801f005e002c102820d04760544034812f063e010c0df814c80d30be40b7809d0062043c0e9816d15a60e446338397191601a413c850316b9028e0bc806d037605a4359800b006600bc015801f014608ec18c80e7035206f406640a3801606442d3800700f309540a84069806208d477a402380d2008c11a818b1e2501a678b9171026245d2011cf19048645ca005c00b003e00bc011812f016a04fc0214057812a015a011c01f006600ac47e816f0046002c05a802f00d205dc00781db036e02b40488337008a039a034c3d1003e00cc01588fd02de00bc48781a304162e641324057981a2edc2688cc88047050c011404d8bda065c11a8243023d012e05c80b5016e01e46d34023817200cc8e7849a801700cc05c91cf01da002c044849b001702e407680230b46007c015802f121e32f4072800b0066118412c80330056007c10e816f12f1008e02580b9016a01340f18022809b012c05c871c809706440a181910376003c00580b9016a02dc019802f0056007c48785a7019e052c26c804b1b720992003c1d3000e015c442404b803e00cc01588fd02f205a465e803704e24d1c18c897c8047) (q (ReplayFast.packedGroup 6 0x20340528bb8800f00040088157015e12c427881d3000e008c086400780020044003816f02ae02bc0bb808503ba4a1c105855103be054a003c0010022055c00a850301b6001c00d812b02aa00dc0a98119015d006e000801102ae005428180db021a074c10f8e52802b041c008c0010022036c00d801500ea3392008c1d3003600440b781b9086a009400e8b1d17fa087c258841c803b4cbc00e84b8804b05bc0dc81770049009e2a881d10101009600d8011004a009c1aa86ef0cd200b45384027803610d400886ab17fa00a435c81eb0432009a014c00703de150c0b08a2e804b000421a80250e4e32ec0034025a65e1e3c3eb803b005a323a00dc001002232dc33b8bf106aa4cbc3c391970f15005e0148b41043e26a45f8401580221c0c00081d70071004e00083a701b607dc04081590152016c39993b10f5a006c01b8c80802300040028cd90022001400a8177002e12c42788013004a306438992870416154407b8a8a804b074c5b68023843e107200bc00519ed005667b800101b613c40158d0c80230014071400782ca1924325928a8007016c000c005079a000c0b780150002001c3d18002800f00d4001862707a2011a001c20b008a000c01a8265000e005c09981950061001e0228035137e01ec105816f075e23f4060400382de05cc236800182de00cc0038045004a0104000817d0006136c0af8b6103924e5c00b4003808a013a000c003004a01046868bb7181a001c01a8265022a169c6b08011009a03840c6936900460d541ac80af023a07dc118842f1d363c8410d82210002092402a4025800e009401a802f04c900960b7803302e602fc0be400782de001c00ac1730c4d001e0218015004a001c01a802f244a137425f81bf027e08ac01f848308f6008c819925f0096014402c835500ae2aca02cc11700af07dc118839c80a3303c1aa815a809708b4024918322fe08d47924043802a0094003800302de00cc68681d3014205cc3ff802f244a17b40ed822b09ba00fc241847b206608bc92f80431a2607dc02540438142010c04b81f70739010e25a8679045a16442e087fb0fbe08c42714015804a01dc003816f006602bc6768015014205cc3ff802f244a17b40ed822b09ba00fc32d8023206608bc02181d317fe2eb4679828511562d3a021c0af06aa0df45fd4015800630345db80151a1900960208626802b19ac0578ae906aa3e5c5a38669069a322467185450c2603e2001c56f0c4e15bc0218015006a0094022804f04d2000c2b78100800700542b784db14960094028841303f6000c0d04051802a010c01a856f008a013c26d8025002e2d840af404f88fe2c0413140438ade11b200ac11b00a2005457e803302de05f4022826508f6005c0278030802b2bf4028803302de05f42b7804500f609944df806500d6098c9b483af11fa0cdc00a804280a315bc31340258ade0092027c103032a51aa020c03301421632019c3d10d7a01040bb8033079a0f14028804f2586022424d81d51381013e35e804102ee00cc1e683c500a2022406186cd06562702025c22d04623c82024c0490216012a024c1d3009208dc02b86210b5a187c6688365024207dc21a805904320c440278e810f1e15643eb803b195101660e981f719a2048411b85ad00c2016402f8ed080c333440e981f7024208dc2d68ed1030e017e740821f01ea04b44e48b6480b3034c10a83f680930124031805f00b22edc03f8ba880bf018c02b8049199201f465b405980c6012402b80db0b5a1b2c38087c0809718840e982370b5a012c678405781e6012431085ad0d9633c43e084fd182501260e985ad009208dc057804b845a08c40fb92250095012604583cd02de06e4057815701b64a1c042401580920052027c1e70029012e129801480870f7400a404182f6005201ec171002900d608980148067032c00a402f87a20f1404c802f0416089451b402f87a200bc0cd800700620a340444031802a05ec999402f802a001c0a581e1001e1c6c03b8089041605c409440078286001a00cc15700524aaa003c0070afe0062014c15700e62d0200dc157168201cc1bd401982d605f40bb818f03221c72006c1f71cfe39cc21a8070801710d411880c48013001466c4007804a0016002800d00120644007800b044606fc00384dd097e04fc2d38144800f002c0f980ed001e088c006800900322edc0e980070166003c3ae81a501bd001e00d800b03a607cc076800f04460034004819102f21acc07b8029110a377c08585a5000e0182014c019001e00240d287648033074c005800f0446036c0068009005202540908157003222143a78219008100a60078005001206940fb83a71cfd00660d2811a8017006c014801b000a0034004804316c2002c00c814f03a500a60e98005001a00240218b610016081c00cc16f039200240c886b30b3a006200dc01500360c6c004800f02960014021401b802a003400d802904120014004800f00b100a600a800d0d6605bc184829b066d006e004859b03210016002800903221acc0b780e8800b005400d86af0012045400781790d6605bc0368004803700240c8804502de1acc03d83cd07a2166c0918b98801b00540b7800903220c640c285cd02f20b644be4009802a044c007816f03a60024006851d005200cc1e483c1006a034c18c823d005e) (ReplayFast.packedGroup 4 0x44378008801f00040ab80490cea3f945f8400983a600240038143177100260048011002a2edc007801700922f0a00bc015176e003c2d6801703ee3ccc96e801b1e31005600a808b0cea01240eb86d516e9005e0038001021610d45d040118216001a004c035000f000400c8009000e004409081b1002e0d3401b801d0eae00040ab866b01f22fc200ec00102ee32042a2809a802f00040e9800700120044090801702ad006600080090d560044003812102ae19ac06d809503ae00749cd8018803b000400381b1002204840ab80db00121aac1a6861b006e2fc43ab81088013000400880070242002200dc0831785004600a80830002001c002801101b62edc5e18ba10a062ea42728141108100460088ba9000a2c4c5e1808b03a6409c33b8456802300540088ba8802b00145e1401180022e8433b878b09e2001c41d87d30022513c5c94011800220ec0bb81b10fa623240b0400780020044003800503a62f0c5d0808b0d562dd400a81f7086a006c0e881d7143a2edc0bb8ba903ea01742a7854302c22e4a00dc731282900560028bc3011605bc0dc8bb709fa2ea2008c001000e00445db8ba10116075c4b08ba88023014c00380051786022c5ba83550002001c0028bc3175219dc0458b1302de04d40e9807325fa007c0248c6d209e))) (q (ReplayFast.packedGroup 3 0x55c0e98011000e00f401a8009024207dc21a8e7f15fa03a2001c0010006003400880050b5a10d41d3800b03be322c246400b8002004400540038002074c0038035001a004400481f7002a2bf40ef812d1cfe0484001401583a6004400481f7000a16b400a8049000e00d417c8f32802b000406d801103ee34340eb808119b1003e21a81f7004d0036002800d16da002400681d3000a091c10f8001000e17b40d3831100221e340fb876a801b074c0078049001204840008007006a04d400885ad002a086421a81f7001a3ccc4428c6d27f500560008007006a04d4008843503ee00347678c6d1019003e0e98009001e) (q (ReplayFast.packedGroup 1 0x7dc0a38001086a003c5408afd03be008409a81c0800b001c0a180031a0a001c0a1800903a6000c0a380010242075c00940018002333a001c0010006) (ReplayFast.packedGroup 0 0x2200140038143006a17b400481d30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36361 : (runProg 6 (evenMask 217) (s36361,get4 s36361 0) p36361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h68 h76 h84 h90 h91 h93 h98 h107 h110 h111 h114 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s36361 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,Z7123,(R u1 Z4 1)⟩,⟨(R u1 Z828 1),Z4926,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1825,(R Z5559 u93 93),Z1825,Z1825⟩,⟨(R u114 Z2706 114),Z6452,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z247,(R (R Z4111 u56 56) u120 120),Z7298,Z247⟩,⟨Z1095,(R (R Z5048 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u71 Z2022 71),(R (R Z5714 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3055 121),(R Z6746 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4283 u90 90),Z7562,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z5183 u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R (R Z5835 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3337,(R Z6837 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z663,Z4528,Z7828,Z663⟩,⟨Z1635,(R Z5353 u90 90),Z1635,Z1635⟩,⟨(R u111 Z2488 111),Z6116,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3547,Z6959,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3863,Z7165,(R u65 Z23 65)⟩,⟨Z878,(R Z4968 u93 93),Z878,Z878⟩,⟨(R u98 Z1855 98),(R Z5599 u107 107),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2836,(R Z6544 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),(R Z4151 u84 84),Z7412,(R u7 Z304 7)⟩,⟨Z1118,(R (R Z5078 u84 84) u90 90),Z1118,Z1118⟩,⟨Z2074,(R Z5734 u117 117),Z2074,Z2074⟩,⟨(R Z3119 u122 122),(R Z6766 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4379 u93 93),Z7617,(R u12 Z456 12)⟩,⟨(R u91 Z1376 91),Z5239,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5878,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3386,(R Z6865 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R Z700 u110 110),Z4584,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1656,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1656,Z1656⟩,⟨(R u114 (R u98 Z2596 98) 114),(R Z6196 u28 28),(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩,⟨Z3610,Z7032,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,Z7203,(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z4995,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1919,Z1919⟩,⟨(R u57 Z2938 57),Z6672,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4199 u93 93),Z7472,(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z5120 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R (R Z5765 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),(R Z6791 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z547 12),Z4422,(R Z7692 u28 28),(R u12 Z547 12)⟩,⟨(R Z1469 u30 30),(R (R Z5274 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2351 62),(R Z5988 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z742 71),Z4642,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 (R u98 Z1741 98) 114),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨Z2637,Z6280,Z2637,Z2637⟩,⟨Z3661,Z7059,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4071,Z7244,(R u12 Z155 12)⟩,⟨Z1032,Z5014,Z1032,Z1032⟩,⟨(R Z1974 u110 110),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2962 121),(R Z6726 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4243 u56 56) u120 120),(R Z7512 u28 28),(R u7 Z343 7)⟩,⟨Z1193,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨Z2209,(R Z5797 u107 107),Z2209,Z2209⟩,⟨(R u126 Z3293 126),(R Z6816 u68 68),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z615,(R Z4478 u107 107),(R Z7752 u28 28),Z615⟩,⟨(R Z1579 u27 27),Z5305,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u111 Z2443 111),Z6048,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3501,Z6920,Z3501,Z3501⟩⟩,⟨⟨Z798,(R (R Z4726 u56 56) u120 120),Z798,Z798⟩,⟨Z1773,(R (R Z5538 u93 93) u117 117),Z1773,Z1773⟩,⟨Z2660,Z6356,Z2660,Z2660⟩,⟨Z3733,Z7084,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R Z7130 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4930,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1835,(R Z5565 u93 93),Z1835,Z1835⟩,⟨Z2735,Z6472,Z2735,Z2735⟩⟩,⟨⟨Z270,Z4120,Z7325,Z270⟩,⟨(R Z1102 u30 30),(R (R Z5054 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2041,(R Z5718 u107 107),Z2041,Z2041⟩,⟨(R Z3092 u64 64),(R Z6750 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7578 u28 28),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u12 Z2258 12),(R Z5849 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3355,(R (R Z6842 u28 28) u68 68),Z3355,Z3355⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4544 u56 56) u120 120),Z7848,(R Z676 u30 30)⟩,⟨Z1640,(R Z5363 u90 90),Z1640,Z1640⟩,⟨Z2499,Z6136,Z2499,Z2499⟩,⟨Z3564,Z6976,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,Z7184,(R u65 Z28 65)⟩,⟨(R u114 Z897 114),(R Z4972 u93 93),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1869 u68 68),(R Z5608 u107 107),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2848 u56 56),(R Z6564 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4171 u84 84),Z7428,(R u7 Z311 7)⟩,⟨Z1124,(R (R Z5086 u84 84) u90 90),Z1124,Z1124⟩,⟨(R Z2080 u120 120),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3124,(R Z6772 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4384 u93 93),(R Z7633 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1384 91),(R (R Z5255 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2304,Z5930,Z2304,Z2304⟩,⟨Z3425,(R Z6870 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R Z704 u110 110),(R Z4594 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 (R u98 Z2605 98) 114),Z6220,(R u114 (R u98 Z2605 98) 114),(R u114 (R u98 Z2605 98) 114)⟩,⟨Z3615,Z7041,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z3939 u107 107),Z7211,(R u98 (R u65 Z68 65) 98)⟩,⟨Z976,Z5001,Z976,Z976⟩,⟨(R Z1923 u117 117),Z5655,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2943 57),Z6700,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4210,Z7490,(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R Z5129 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2143,(R (R Z5771 u56 56) u120 120),Z2143,Z2143⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z6796 u28 28) u68 68),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u12 Z553 12),Z4439,Z7700,(R u12 Z553 12)⟩,⟨(R u126 Z1541 126),(R Z5280 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2360 62),(R Z6008 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3469,Z6894,Z3469,Z3469⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4664 u56 56) u120 120),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R (R Z5512 u93 93) u107 107),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨Z2644,Z6300,Z2644,Z2644⟩,⟨Z3675,Z7068,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z160,Z4079,Z7258,Z160⟩,⟨Z1049,Z5019,Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R (R Z5684 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6732 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4258 u90 90) u93 93),Z7517,(R u71 Z364 71)⟩,⟨(R Z1205 u56 56),(R (R Z5158 u84 84) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2242,(R Z5801 u107 107),Z2242,Z2242⟩,⟨(R u126 Z3306 126),(R Z6820 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z625,Z4486,(R Z7761 u28 28),Z625⟩,⟨Z1588,(R Z5309 u117 117),Z1588,Z1588⟩,⟨(R u111 Z2451 111),(R Z6064 u28 28),(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3508,Z6932,Z3508,Z3508⟩⟩,⟨⟨(R Z805 u76 76),(R Z4910 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1790,(R (R Z5542 u93 93) u107 107),Z1790,Z1790⟩,⟨Z2664,Z6380,Z2664,Z2664⟩,⟨Z3741,Z7093,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R Z7135 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z4938 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1842 u34 34),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2772,(R Z6496 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z289,(R (R Z4126 u84 84) u90 90),Z7337,Z289⟩,⟨Z1107,(R (R Z5064 u84 84) u107 107),Z1107,Z1107⟩,⟨(R Z2055 u56 56),(R Z5724 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3102,(R (R Z6754 u28 28) u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z431 65),(R Z4311 u90 90),Z7586,(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5204 u90 90) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u12 Z2262 12),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3373,(R (R Z6847 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z681,Z4559,Z681,Z681⟩,⟨Z1646,(R (R Z5369 u90 90) u117 117),Z1646,Z1646⟩,⟨(R u57 Z2518 57),Z6155,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z6985,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R Z7192 u28 28),(R u65 Z32 65)⟩,⟨Z921,Z4980,Z921,Z921⟩,⟨Z1879,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1879,Z1879⟩,⟨Z2868,Z6584,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7442,(R u71 Z318 71)⟩,⟨Z1128,(R (R Z5107 u84 84) u93 93),Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z5753 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6779 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4392 u93 93),Z7639,(R Z491 u90 90)⟩,⟨(R u91 Z1390 91),Z5260,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2319 u47 47),(R Z5959 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3434,(R Z6879 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z713 7),(R Z4614 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5393 u90 90) u117 117),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2620,Z6244,Z2620,Z2620⟩,⟨Z3620,Z7048,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z4054,Z7223,Z88⟩,⟨Z983,Z5005,Z983,Z983⟩,⟨(R Z1946 u34 34),Z5662,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u121 Z2954 121),(R Z6715 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4219 u107 107),Z7497,(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5140 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2161 u34 34),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z3233 u64 64),(R Z6804 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z561 12),Z4450,Z7728,(R u12 Z561 12)⟩,⟨Z1553,Z5285,Z1553,Z1553⟩,⟨(R u62 Z2367 62),(R Z6024 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3473,Z6899,Z3473,Z3473⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4700 u56 56) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u114 (R u98 Z1755 98) 114),(R Z5522 u93 93),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2648,Z6316,Z2648,Z2648⟩,⟨Z3696,(R Z7072 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4087 u107 107),Z7274,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z6736 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4263 u90 90),(R Z7526 u28 28),(R Z386 u68 68)⟩,⟨Z1222,(R (R Z5164 u84 84) u107 107),Z1222,Z1222⟩,⟨(R u12 Z2246 12),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3319,(R Z6827 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z647,(R (R Z4504 u56 56) u120 120),Z7777,Z647⟩,⟨Z1606,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1606,Z1606⟩,⟨Z2472,Z6084,Z2472,Z2472⟩,⟨Z3519,Z6939,Z3519,Z3519⟩⟩,⟨⟨(R Z809 u76 76),(R Z4916 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1813 u107 107),(R (R (R Z5548 u56 56) u93 93) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2675,Z6408,Z2675,Z2675⟩,⟨Z3762,Z7105,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7153,(R u65 Z19 65)⟩,⟨Z864,(R Z4947 u90 90),Z864,Z864⟩,⟨(R u98 Z1847 98),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6516,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z295,(R Z4142 u84 84),Z7398,Z295⟩,⟨Z1112,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1112,Z1112⟩,⟨Z2061,(R (R Z5729 u56 56) u120 120),Z2061,Z2061⟩,⟨Z3115,(R Z6759 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z446,(R Z4372 u93 93),Z7612,Z446⟩,⟨(R u91 Z1372 91),(R Z5225 u93 93),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2285,Z5868,Z2285,Z2285⟩,⟨Z3380,(R Z6852 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z689,(R (R Z4578 u56 56) u120 120),Z689,Z689⟩,⟨Z1652,(R Z5374 u90 90),Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6180,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z6990,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,Z7198,(R u1 Z36 1)⟩,⟨(R Z943 u27 27),(R (R Z4988 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1894,(R Z5634 u117 117),Z1894,Z1894⟩,⟨(R (R Z2874 u117 117) u120 120),Z6635,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4190 u90 90),(R Z7451 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z5113 u84 84) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),(R Z5759 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 Z3191 62),(R Z6786 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z500 12),(R (R (R Z4411 u56 56) u93 93) u120 120),Z7672,(R u12 Z500 12)⟩,⟨(R u91 Z1427 91),(R Z5268 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u111 Z2334 111),(R Z5972 u68 68),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3445,Z6885,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),Z4624,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6260,Z2632,Z2632⟩,⟨Z3647,Z7055,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4059 u90 90),Z7234,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z996 u28 28),Z5010,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u98 Z1957 98),(R (R Z5669 u56 56) u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2958 121),(R Z6719 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4228,Z7503,(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R Z5148 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u98 Z2171 98),(R (R Z5787 u56 56) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u111 Z3247 111),(R (R Z6808 u28 28) u68 68),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4460 u56 56) u120 120),(R Z7737 u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1568,Z5290,Z1568,Z1568⟩,⟨(R u111 Z2431 111),Z6032,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3491,Z6906,Z3491,Z3491⟩⟩,⟨⟨Z782,(R Z4716 u117 117),Z782,Z782⟩,⟨Z1765,(R Z5532 u93 93),Z1765,Z1765⟩,⟨Z2655,Z6332,Z2655,Z2655⟩,⟨Z3715,Z7078,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4094,Z7288,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R Z5033 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z5709,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),(R Z6741 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4275 u90 90),Z7547,(R u1 Z396 1)⟩,⟨(R Z1232 u120 120),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2250,(R (R Z5820 u56 56) u120 120),Z2250,Z2250⟩,⟨Z3325,(R Z6832 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z652,(R Z4520 u107 107),Z7822,Z652⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5343 u90 90) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2480 u64 64),Z6104,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3530,Z6952,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z817 1),(R Z4921 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),(R (R Z5554 u93 93) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2691 u56 56),Z6428,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3789,Z7113,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,Z7124,(R u1 Z5 1)⟩,⟨(R u1 Z830 1),Z4927,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1826,(R Z5561 u93 93),Z1826,Z1826⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6456 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4112 u56 56) u120 120),Z7300,Z267⟩,⟨(R Z1097 u30 30),Z5050,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5715,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6747 u68 68),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4286 u90 90),Z7566,(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u12 Z2255 12),(R (R Z5836 u56 56) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3341,(R Z6838 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z667,(R Z4540 u117 117),Z7829,Z667⟩,⟨Z1637,(R Z5356 u90 90),Z1637,Z1637⟩,⟨(R u111 Z2489 111),Z6120,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3550,Z6964,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,Z7168,(R u65 Z25 65)⟩,⟨Z885,(R Z4969 u93 93),Z885,Z885⟩,⟨(R u98 Z1856 98),Z5603,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2837,(R Z6548 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4154 u84 84) u107 107),Z7418,(R u7 Z305 7)⟩,⟨Z1119,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1119,Z1119⟩,⟨(R Z2077 u120 120),(R (R Z5735 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3120 u122 122),(R Z6768 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z459,(R Z4380 u93 93),Z7622,Z459⟩,⟨(R u91 Z1377 91),Z5240,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5898,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3388,(R Z6867 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R Z701 u110 110),Z4587,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1657,(R Z5380 u90 90),Z1657,Z1657⟩,⟨(R u114 (R u98 Z2598 98) 114),Z6200,(R u114 (R u98 Z2598 98) 114),(R u114 (R u98 Z2598 98) 114)⟩,⟨Z3611,Z7037,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,Z7204,(R u1 Z43 1)⟩,⟨Z971,(R Z4998 u117 117),Z971,Z971⟩,⟨(R Z1920 u117 117),(R (R Z5650 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),Z6675,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4200 u93 93),Z7479,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z5122 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z5766,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R Z6793 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4428,(R Z7693 u28 28),(R u12 Z548 12)⟩,⟨(R Z1470 u30 30),Z5275,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2354 62),(R (R Z5992 u28 28) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3454,Z6890,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),Z4654,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 (R u98 Z1744 98) 114),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2640,Z6288,Z2640,Z2640⟩,⟨Z3663,Z7061,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4072,(R Z7252 u28 28),(R u12 Z156 12)⟩,⟨Z1044,Z5016,Z1044,Z1044⟩,⟨Z1977,(R Z5678 u107 107),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z6727 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4244 u56 56) u120 120),Z7513,(R u7 Z344 7)⟩,⟨Z1196,(R Z5155 u84 84),Z1196,Z1196⟩,⟨(R Z2210 u47 47),(R (R Z5798 u107 107) u117 117),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 Z3294 126),(R Z6817 u68 68),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z620,(R Z4480 u107 107),(R Z7755 u28 28),Z620⟩,⟨(R u91 Z1584 91),Z5306,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z6052,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3503,Z6923,Z3503,Z3503⟩⟩,⟨⟨Z799,(R (R Z4727 u56 56) u120 120),Z799,Z799⟩,⟨Z1779,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1779,Z1779⟩,⟨Z2661,Z6360,Z2661,Z2661⟩,⟨Z3735,(R Z7085 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R Z7131 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4932,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,(R (R Z5568 u93 93) u117 117),Z1836,Z1836⟩,⟨Z2740,Z6476,Z2740,Z2740⟩⟩,⟨⟨Z284,(R Z4122 u84 84),Z7332,Z284⟩,⟨Z1103,(R (R Z5055 u56 56) u120 120),Z1103,Z1103⟩,⟨Z2052,(R Z5720 u107 107),Z2052,Z2052⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6751 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7581,(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5197 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,(R (R Z5850 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3357,(R (R Z6843 u28 28) u68 68),Z3357,Z3357⟩⟩,⟨⟨(R Z677 u30 30),Z4546,Z7851,(R Z677 u30 30)⟩,⟨Z1641,(R Z5365 u90 90),Z1641,Z1641⟩,⟨Z2500,Z6144,Z2500,Z2500⟩,⟨Z3566,Z6978,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,Z7188,(R u65 Z29 65)⟩,⟨(R u114 Z909 114),(R Z4974 u93 93),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1871,(R (R Z5614 u56 56) u120 120),Z1871,Z1871⟩,⟨(R Z2849 u56 56),(R Z6568 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4172 u84 84),Z7433,(R u7 Z314 7)⟩,⟨Z1125,(R (R Z5087 u84 84) u90 90),Z1125,Z1125⟩,⟨(R Z2081 u120 120),(R (R Z5750 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6774 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4387 u93 93) u107 107),Z7634,(R Z488 u76 76)⟩,⟨(R u91 Z1385 91),Z5256,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2313,Z5950,Z2313,Z2313⟩,⟨Z3427,(R Z6872 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z705,(R (R (R Z4610 u56 56) u107 107) u120 120),Z705,Z705⟩,⟨(R u1 Z1674 1),(R (R Z5388 u90 90) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6232,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3616,Z7042,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3962 u56 56) u120 120),Z7216,(R u65 Z69 65)⟩,⟨Z977,Z5002,Z977,Z977⟩,⟨Z1924,Z5656,Z1924,Z1924⟩,⟨(R u57 Z2944 57),Z6712,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4214,(R Z7491 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2157 u34 34),Z5772,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3211,(R Z6799 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z555 12),Z4440,Z7716,(R u12 Z555 12)⟩,⟨(R u126 Z1542 126),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2362 62),(R Z6011 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3470,Z6895,Z3470,Z3470⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4666,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u98 Z1751 98),(R Z5513 u93 93),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2645,Z6304,Z2645,Z2645⟩,⟨Z3689,Z7069,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4082,Z7261,(R u12 Z161 12)⟩,⟨Z1050,(R Z5021 u107 107),Z1050,Z1050⟩,⟨(R u7 Z1990 7),(R (R Z5690 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6733 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4259 u90 90) u93 93),Z7518,(R u71 Z368 71)⟩,⟨(R Z1206 u56 56),(R (R Z5160 u84 84) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2243,(R (R Z5807 u107 107) u117 117),Z2243,Z2243⟩,⟨(R Z3315 u120 120),(R Z6822 u68 68),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z629,Z4494,(R Z7764 u28 28),Z629⟩,⟨(R u91 Z1597 91),(R (R Z5310 u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u111 (R Z2452 u107 107) 111),Z6068,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3512,Z6934,Z3512,Z3512⟩⟩,⟨⟨(R Z806 u76 76),(R Z4911 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1791,(R Z5543 u93 93),Z1791,Z1791⟩,⟨Z2665,Z6384,Z2665,Z2665⟩,⟨Z3756,Z7096,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,Z7140,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z4941 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1844 u34 34),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u62 Z2780 62),Z6500,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z290,(R (R Z4128 u84 84) u90 90),Z7348,Z290⟩,⟨Z1108,(R Z5066 u84 84),Z1108,Z1108⟩,⟨(R Z2056 u56 56),Z5725,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3105,(R Z6755 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z436,(R Z4312 u90 90),(R Z7590 u28 28),Z436⟩,⟨(R u91 Z1368 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2279,(R Z5865 u117 117),Z2279,Z2279⟩,⟨Z3375,(R Z6849 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z683,Z4562,Z683,Z683⟩,⟨Z1649,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1649,Z1649⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6168,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3589,Z6986,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,Z7193,(R u65 Z33 65)⟩,⟨(R Z938 u27 27),Z4981,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1885,(R Z5623 u107 107),Z1885,Z1885⟩,⟨Z2869,Z6596,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7446 u28 28),(R u71 Z319 71)⟩,⟨Z1129,(R (R Z5110 u84 84) u93 93),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z5754 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6780 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4405 u93 93) u117 117),Z7641,(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1391 91),Z5261,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2320,(R Z5960 u68 68),Z2320,Z2320⟩,⟨Z3437,(R Z6880 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),(R Z4616 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2623,Z6248,Z2623,Z2623⟩,⟨Z3642,Z7049,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,Z7227,(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z5007,Z986,Z986⟩,⟨(R u98 Z1951 98),(R Z5663 u107 107),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2955 121),(R Z6716 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4220 u107 107),Z7499,(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z5141 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u34 34),(R Z5784 u117 117),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6805 u68 68),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4456 u117 117),Z7732,(R u12 Z564 12)⟩,⟨Z1556,Z5287,Z1556,Z1556⟩,⟨(R u62 Z2368 62),(R Z6028 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3475,Z6900,Z3475,Z3475⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u114 (R u98 Z1757 98) 114),(R (R Z5523 u93 93) u107 107),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨Z2649,Z6324,Z2649,Z2649⟩,⟨Z3708,Z7073,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4088 u107 107),Z7276,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5029,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R Z5704 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R Z6737 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R Z4264 u90 90),(R Z7527 u28 28),Z387⟩,⟨(R Z1229 u84 84),(R Z5165 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2247,(R (R Z5813 u107 107) u117 117),Z2247,Z2247⟩,⟨Z3320,(R Z6828 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z649 u93 93),Z4506,Z7778,(R Z649 u93 93)⟩,⟨Z1614,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1614,Z1614⟩,⟨(R (R Z2475 u47 47) u64 64),Z6095,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3521,Z6941,Z3521,Z3521⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4917 u84 84) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1814,(R Z5549 u93 93),Z1814,Z1814⟩,⟨Z2676,(R Z6412 u28 28),Z2676,Z2676⟩,⟨Z3763,Z7107,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7154,(R u65 Z20 65)⟩,⟨Z866,(R (R Z4948 u90 90) u117 117),Z866,Z866⟩,⟨Z1849,Z5587,Z1849,Z1849⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6528,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z296,(R Z4146 u84 84),Z7400,Z296⟩,⟨Z1113,(R Z5071 u84 84),Z1113,Z1113⟩,⟨Z2067,Z5730,Z2067,Z2067⟩,⟨Z3116,(R Z6760 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u12 Z452 12),(R Z4374 u93 93),Z7613,(R u12 Z452 12)⟩,⟨(R u91 Z1373 91),(R (R Z5231 u93 93) u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2289 u107 107),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3382,(R Z6854 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z690,(R (R Z4579 u56 56) u120 120),Z690,Z690⟩,⟨Z1653,(R Z5375 u90 90),Z1653,Z1653⟩,⟨(R u114 (R u98 Z2589 98) 114),Z6184,(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩,⟨Z3595,(R Z6996 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,Z7200,(R u1 Z37 1)⟩,⟨(R u91 Z954 91),Z4991,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1895,(R (R Z5635 u56 56) u120 120),Z1895,Z1895⟩,⟨(R (R Z2875 u117 117) u120 120),Z6636,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4191 u90 90),Z7459,(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R (R Z5114 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R Z5760 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6787 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4412 u56 56) u93 93) u120 120),Z7674,(R Z519 u27 27)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5269,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u111 Z2336 111),(R Z5976 u68 68),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3446,Z6886,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),(R Z4636 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2633,Z6268,Z2633,Z2633⟩,⟨Z3649,Z7056,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4060 u90 90),Z7237,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z5011,Z1023,Z1023⟩,⟨(R u98 Z1962 98),Z5670,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2959 121),(R Z6720 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4239 u117 117),Z7505,(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5149 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u98 Z2177 98),(R (R Z5792 u107 107) u117 117),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u111 Z3257 111),(R Z6811 u68 68),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z599,Z4462,(R Z7739 u28 28),Z599⟩,⟨Z1569,(R Z5294 u117 117),Z1569,Z1569⟩,⟨(R u111 Z2435 111),Z6036,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3495,Z6910,Z3495,Z3495⟩⟩,⟨⟨Z787,(R (R Z4722 u56 56) u120 120),Z787,Z787⟩,⟨Z1767,(R Z5534 u93 93),Z1767,Z1767⟩,⟨Z2656,Z6336,Z2656,Z2656⟩,⟨Z3716,Z7080,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4095,Z7293,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z5035,Z1079,Z1079⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5710,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z3045 121),(R Z6742 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4276 u90 90),Z7548,(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5170 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u12 Z2251 12),(R Z5828 u117 117),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3326,(R Z6833 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z653,Z4523,Z7823,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5344 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2485 111),Z6107,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3531,Z6953,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),(R Z4923 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1818,Z1818⟩,⟨(R u114 Z2694 114),Z6432,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3791,Z7114,Z3791,Z3791⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,Z7126,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4928 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R (R Z5562 u93 93) u117 117),Z1827,Z1827⟩,⟨Z2723,Z6460,Z2723,Z2723⟩⟩,⟨⟨Z268,Z4113,Z7302,Z268⟩,⟨(R Z1098 u30 30),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,Z5716,Z2030,Z2030⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6748 u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4294 u90 90),Z7571,(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2256,(R (R Z5844 u56 56) u120 120),Z2256,Z2256⟩,⟨Z3351,(R (R Z6839 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4542 u56 56) u120 120),Z7832,(R Z673 u30 30)⟩,⟨Z1638,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1638,Z1638⟩,⟨(R u111 Z2490 111),Z6124,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3551,Z6973,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,Z7172,(R u65 Z26 65)⟩,⟨(R Z887 u50 50),(R (R Z4970 u93 93) u107 107),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u98 Z1858 98),(R Z5604 u117 117),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2839,(R Z6552 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z306 7),(R Z4162 u84 84),Z7419,(R u7 Z306 7)⟩,⟨Z1121,(R (R Z5083 u84 84) u90 90),Z1121,Z1121⟩,⟨Z2078,(R (R Z5744 u56 56) u120 120),Z2078,Z2078⟩,⟨(R Z3121 u122 122),(R (R Z6769 u28 28) u68 68),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z473,(R Z4382 u93 93),Z7623,Z473⟩,⟨(R u91 Z1378 91),(R Z5243 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2294 u76 76),Z5902,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3390,(R Z6868 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R Z702 u110 110),(R Z4591 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1658,(R (R Z5382 u90 90) u107 107),Z1658,Z1658⟩,⟨(R u114 Z2599 114),Z6208,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3613,Z7038,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3903 u84 84),Z7208,(R u65 Z66 65)⟩,⟨Z973,(R (R Z4999 u56 56) u120 120),Z973,Z973⟩,⟨(R Z1921 u117 117),(R (R Z5651 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2940 57),Z6688,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4204,Z7481,(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u107 107),Z5767,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3203 126),(R Z6794 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z550 12),Z4430,(R Z7695 u28 28),(R u12 Z550 12)⟩,⟨(R Z1471 u30 30),Z5276,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2356 62),(R Z5996 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3456,(R Z6891 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4662 u56 56) u120 120),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u114 (R u98 Z1746 98) 114),(R Z5510 u93 93),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨Z2642,Z6292,Z2642,Z2642⟩,⟨Z3668,Z7063,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4073,(R Z7253 u28 28),(R u12 Z158 12)⟩,⟨Z1046,(R Z5017 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5679 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6729 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z4248,Z7515,(R u71 Z362 71)⟩,⟨Z1199,(R Z5156 u84 84),Z1199,Z1199⟩,⟨(R Z2212 u47 47),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3302 126),(R Z6818 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z621,Z4483,(R Z7757 u28 28),Z621⟩,⟨(R u91 Z1585 91),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6056,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3505,Z6925,Z3505,Z3505⟩⟩,⟨⟨Z800,(R Z4904 u84 84),Z800,Z800⟩,⟨Z1787,(R Z5540 u93 93),Z1787,Z1787⟩,⟨Z2662,(R Z6364 u28 28),Z2662,Z2662⟩,⟨Z3737,Z7090,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,(R Z7132 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4933 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1837,Z1837⟩,⟨Z2741,Z6488,Z2741,Z2741⟩⟩,⟨⟨Z287,(R Z4123 u84 84),(R Z7333 u28 28),Z287⟩,⟨Z1105,(R (R Z5057 u84 84) u90 90),Z1105,Z1105⟩,⟨(R Z2053 u56 56),(R (R Z5721 u107 107) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6752 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4306 u90 90),Z7583,(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5198 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u12 Z2260 12),(R (R Z5851 u56 56) u120 120),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3359,(R (R Z6844 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨Z679,Z4548,Z679,Z679⟩,⟨Z1643,(R Z5366 u90 90),Z1643,Z1643⟩,⟨(R Z2506 u110 110),Z6148,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3568,Z6980,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7189,(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4975 u93 93) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,Z5615,Z1873,Z1873⟩,⟨(R Z2850 u56 56),Z6576,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4176 u84 84) u117 117),Z7439,(R u7 Z315 7)⟩,⟨Z1126,(R (R Z5104 u84 84) u93 93),Z1126,Z1126⟩,⟨(R Z2082 u120 120),(R (R Z5751 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6775 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4388 u93 93) u107 107),Z7636,(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1388 91),Z5257,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2316 u47 47),(R Z5956 u68 68),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3428,(R Z6874 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5389 u90 90) u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2613,Z6236,Z2613,Z2613⟩,⟨Z3618,(R Z7043 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z3963 u56 56) u120 120),Z7220,(R u98 (R u65 Z70 65) 98)⟩,⟨Z980,(R Z5003 u107 107),Z980,Z980⟩,⟨Z1927,(R Z5659 u117 117),Z1927,Z1927⟩,⟨(R u57 Z2947 57),(R Z6713 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4215,Z7494,(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,Z5773,Z2159,Z2159⟩,⟨Z3229,(R Z6801 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u12 Z557 12),Z4442,Z7723,(R u12 Z557 12)⟩,⟨(R u126 Z1546 126),(R Z5283 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2364 62),(R Z6012 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3471,Z6896,Z3471,Z3471⟩⟩,⟨⟨Z758,Z4671,Z758,Z758⟩,⟨(R u114 (R u98 Z1752 98) 114),(R (R Z5517 u93 93) u117 117),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2646,Z6308,Z2646,Z2646⟩,⟨Z3690,Z7070,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z164,Z4083,Z7272,Z164⟩,⟨(R Z1070 u93 93),(R Z5024 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),Z5691,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z6734 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4260 u90 90) u93 93),Z7520,(R u71 Z369 71)⟩,⟨(R Z1207 u56 56),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2244,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2244,Z2244⟩,⟨Z3317,(R Z6823 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z632,(R Z4500 u117 117),(R Z7765 u28 28),Z632⟩,⟨(R u91 Z1598 91),(R (R Z5311 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u111 (R Z2453 u107 107) 111),Z6076,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3515,Z6935,Z3515,Z3515⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4912 u84 84) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1794,(R Z5544 u93 93),Z1794,Z1794⟩,⟨Z2666,Z6400,Z2666,Z2666⟩,⟨Z3759,Z7102,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7141,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z4944 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1845 98),(R (R Z5583 u93 93) u117 117),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u62 Z2781 62),Z6508,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z293,(R (R Z4136 u84 84) u93 93),(R Z7360 u28 28),Z293⟩,⟨Z1109,(R Z5068 u84 84),Z1109,Z1109⟩,⟨Z2057,Z5727,Z2057,Z2057⟩,⟨Z3106,(R Z6757 u68 68),Z3106,Z3106⟩⟩,⟨⟨Z440,(R Z4370 u93 93),(R Z7593 u28 28),Z440⟩,⟨(R u91 Z1369 91),(R Z5206 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2280,(R (R Z5866 u56 56) u120 120),Z2280,Z2280⟩,⟨Z3376,(R Z6850 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z684,Z4570,Z684,Z684⟩,⟨Z1650,(R Z5371 u90 90),Z1650,Z1650⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6172,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3591,Z6987,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,Z7195,(R u65 Z34 65)⟩,⟨Z940,(R Z4982 u107 107),Z940,Z940⟩,⟨Z1888,(R Z5628 u117 117),Z1888,Z1888⟩,⟨(R (R Z2872 u117 117) u120 120),Z6600,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4182 u84 84),(R Z7448 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R Z5756 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6782 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4408 u93 93) u117 117),(R Z7648 u28 28),Z493⟩,⟨(R u91 Z1392 91),(R (R Z5265 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2321 u47 47),(R Z5964 u68 68),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3439,(R Z6883 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z719 7),(R Z4618 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z5395 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z6252,Z2629,Z2629⟩,⟨Z3644,Z7051,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,Z7231,(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R Z5008 u117 117),Z989,Z989⟩,⟨Z1954,Z5664,Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R Z6717 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4223,Z7501,(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z5144 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u98 Z2164 98),(R Z5785 u117 117),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3237 u47 47),(R Z6806 u68 68),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4458 u56 56) u120 120),(R Z7734 u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1557,(R Z5288 u117 117),Z1557,Z1557⟩,⟨(R u111 Z2429 111),Z6029,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3488,Z6903,Z3488,Z3488⟩⟩,⟨⟨Z774,(R (R (R Z4711 u56 56) u117 117) u120 120),Z774,Z774⟩,⟨(R u114 (R u98 Z1758 98) 114),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨Z2651,Z6328,Z2651,Z2651⟩,⟨Z3710,Z7075,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4091,Z7283,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5031,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5705 u56 56) u120 120),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z3029 57),(R (R Z6738 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4266 u90 90),(R Z7529 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5167 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2248,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2248,Z2248⟩,⟨Z3321,(R (R Z6829 u28 28) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z650 u93 93),Z4516,Z7787,(R Z650 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6100,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3522,Z6948,Z3522,Z3522⟩⟩,⟨⟨Z811,(R (R (R Z4918 u56 56) u84 84) u120 120),Z811,Z811⟩,⟨(R Z1815 u107 107),(R (R Z5551 u93 93) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2686,Z6416,Z2686,Z2686⟩,⟨Z3764,(R Z7108 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z7156,(R u65 Z21 65)⟩,⟨Z869,(R (R (R Z4949 u56 56) u90 90) u120 120),Z869,Z869⟩,⟨Z1850,(R (R Z5595 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u126 Z2818 126),Z6532,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z297,(R Z4148 u84 84),Z7407,Z297⟩,⟨Z1114,(R Z5072 u84 84),Z1114,Z1114⟩,⟨Z2069,Z5731,Z2069,Z2069⟩,⟨Z3117,(R Z6762 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u12 Z453 12),(R Z4376 u93 93),Z7614,(R u12 Z453 12)⟩,⟨(R u91 Z1374 91),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R (R Z5870 u56 56) u117 117) u120 120),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3384,(R Z6863 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z692,(R (R Z4580 u56 56) u120 120),Z692,Z692⟩,⟨Z1654,(R Z5377 u90 90),Z1654,Z1654⟩,⟨(R u114 Z2590 114),Z6188,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3596,(R Z6997 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,Z7201,(R u1 Z38 1)⟩,⟨(R u91 Z958 91),(R Z4993 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1897,(R Z5643 u117 117),Z1897,Z1897⟩,⟨(R Z2876 u120 120),Z6652,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4192 u90 90),Z7469,(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5116 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z5761,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3195 126),(R Z6788 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4414 u93 93),Z7683,(R u91 Z531 91)⟩,⟨Z1461,Z5270,Z1461,Z1461⟩,⟨Z2339,(R Z5980 u68 68),Z2339,Z2339⟩,⟨Z3447,Z6887,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4637 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,Z6272,Z2634,Z2634⟩,⟨Z3651,Z7057,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4067 u93 93),Z7241,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R Z5012 u107 107),Z1025,Z1025⟩,⟨(R u98 Z1963 98),(R Z5672 u107 107),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2960 121),(R Z6724 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4240 u117 117),Z7508,(R u7 Z341 7)⟩,⟨Z1182,(R Z5150 u84 84),Z1182,Z1182⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5793 u56 56) u107 107) u120 120),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3259,(R Z6813 u68 68),Z3259,Z3259⟩⟩,⟨⟨Z606,Z4467,(R Z7749 u28 28),Z606⟩,⟨(R Z1574 u27 27),(R (R Z5295 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u111 Z2437 111),Z6040,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3498,Z6912,Z3498,Z3498⟩⟩,⟨⟨Z788,(R (R Z4723 u56 56) u120 120),Z788,Z788⟩,⟨Z1768,(R Z5535 u93 93),Z1768,Z1768⟩,⟨Z2657,Z6348,Z2657,Z2657⟩,⟨Z3718,Z7082,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4096,Z7295,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z5038 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z5712,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z6743 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4278 u90 90) u107 107),Z7557,(R u1 Z401 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5171 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2252 12),(R (R Z5829 u56 56) u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3328,(R Z6834 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z654,Z4524,Z7825,Z654⟩,⟨Z1633,(R (R Z5348 u90 90) u117 117),Z1633,Z1633⟩,⟨(R u111 Z2486 111),Z6108,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3545,Z6955,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z825 1),Z4924,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1823,(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),Z1823,Z1823⟩,⟨(R u114 Z2695 114),Z6436,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3799,Z7116,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R Z7128 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4929,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1828,Z1828⟩,⟨Z2732,Z6468,Z2732,Z2732⟩⟩,⟨⟨Z269,Z4114,Z7309,Z269⟩,⟨(R Z1101 u30 30),(R Z5053 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2031,(R Z5717 u107 107),Z2031,Z2031⟩,⟨Z3071,(R Z6749 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7577,(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u12 Z2257 12),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3353,(R (R Z6841 u28 28) u68 68),Z3353,Z3353⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4543 u56 56) u120 120),Z7844,(R Z675 u30 30)⟩,⟨Z1639,(R Z5361 u90 90),Z1639,Z1639⟩,⟨Z2498,(R Z6132 u28 28),Z2498,Z2498⟩,⟨Z3563,Z6975,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,Z7181,(R u65 Z27 65)⟩,⟨(R Z889 u50 50),(R Z4971 u93 93),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1861,(R (R Z5605 u56 56) u120 120),Z1861,Z1861⟩,⟨(R Z2847 u56 56),(R Z6555 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4170 u84 84),Z7421,(R u7 Z308 7)⟩,⟨Z1123,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1123,Z1123⟩,⟨(R Z2079 u120 120),Z5746,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3123 u122 122),(R Z6770 u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z484,(R Z4383 u93 93),Z7625,Z484⟩,⟨(R u91 Z1381 91),(R (R Z5244 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2295,Z5918,Z2295,Z2295⟩,⟨Z3424,(R Z6869 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R Z703 u110 110),(R Z4592 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1659,(R (R Z5385 u90 90) u107 107),Z1659,Z1659⟩,⟨(R u114 (R u98 Z2602 98) 114),Z6212,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,⟨Z3614,Z7040,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,Z7210,(R u65 Z67 65)⟩,⟨Z974,Z5000,Z974,Z974⟩,⟨(R Z1922 u117 117),Z5653,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2941 57),Z6695,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4208,Z7484,(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z5128 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z5769,Z2136,Z2136⟩,⟨(R u126 Z3208 126),(R Z6795 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4434 u107 107),(R Z7696 u28 28),(R u12 Z551 12)⟩,⟨(R Z1472 u30 30),(R Z5278 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2358 62),(R Z6004 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3458,Z6892,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4663 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1749 98),(R Z5511 u93 93),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2643,Z6296,Z2643,Z2643⟩,⟨Z3670,Z7064,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4076,(R Z7255 u28 28),(R u12 Z159 12)⟩,⟨Z1047,(R (R Z5018 u56 56) u120 120),Z1047,Z1047⟩,⟨(R u7 Z1984 7),(R Z5683 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6731 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4252,Z7516,(R u71 Z363 71)⟩,⟨Z1203,(R (R Z5157 u84 84) u107 107),Z1203,Z1203⟩,⟨(R Z2214 u47 47),(R Z5800 u107 107),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u126 Z3303 126),(R (R Z6819 u28 28) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z623,Z4484,(R Z7759 u28 28),Z623⟩,⟨(R u91 Z1586 91),(R Z5308 u117 117),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u111 (R Z2450 u107 107) 111),Z6060,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3506,Z6927,Z3506,Z3506⟩⟩,⟨⟨Z804,(R (R Z4905 u84 84) u90 90),Z804,Z804⟩,⟨Z1788,(R Z5541 u93 93),Z1788,Z1788⟩,⟨Z2663,Z6376,Z2663,Z2663⟩,⟨Z3739,Z7091,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R Z7133 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,(R (R Z5577 u93 93) u117 117),Z1838,Z1838⟩,⟨Z2745,Z6492,Z2745,Z2745⟩⟩,⟨⟨Z288,(R Z4124 u84 84),Z7334,Z288⟩,⟨Z1106,(R (R Z5059 u84 84) u93 93),Z1106,Z1106⟩,⟨(R Z2054 u56 56),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6753 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4308 u90 90),Z7584,(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),(R (R Z5199 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u12 Z2261 12),Z5852,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3372,(R (R Z6846 u28 28) u68 68),Z3372,Z3372⟩⟩,⟨⟨Z680,(R Z4554 u107 107),Z680,Z680⟩,⟨Z1644,(R Z5368 u90 90),Z1644,Z1644⟩,⟨Z2507,Z6152,Z2507,Z2507⟩,⟨Z3569,Z6983,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,Z7191,(R u65 Z31 65)⟩,⟨Z917,(R (R (R Z4976 u56 56) u93 93) u120 120),Z917,Z917⟩,⟨Z1876,(R Z5617 u107 107),Z1876,Z1876⟩,⟨Z2851,Z6580,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7440,(R u7 Z317 7)⟩,⟨Z1127,(R (R Z5105 u84 84) u93 93),Z1127,Z1127⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6777 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4391 u93 93),Z7638,(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1389 91),Z5258,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2318 u47 47),(R Z5957 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3433,(R Z6876 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5390 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2619,Z6240,Z2619,Z2619⟩,⟨Z3619,Z7046,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4052 u84 84),Z7222,(R u98 (R u65 Z71 65) 98)⟩,⟨Z982,Z5004,Z982,Z982⟩,⟨Z1928,(R (R Z5660 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2948 57),(R Z6714 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,Z4216,Z7496,Z334⟩,⟨(R u71 Z1165 71),(R Z5138 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u34 34),(R (R Z5780 u56 56) u120 120),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6802 u68 68),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),Z4443,Z7725,(R u12 Z559 12)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5284 u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 Z2365 62),(R Z6016 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3472,Z6897,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4699 u56 56) u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u114 (R u98 Z1754 98) 114),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z2647,(R Z6312 u28 28),Z2647,Z2647⟩,⟨Z3691,Z7071,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z194,Z4084,Z7273,Z194⟩,⟨(R Z1072 u117 117),(R (R Z5025 u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R Z6735 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4262 u90 90),Z7521,(R u71 Z370 71)⟩,⟨Z1210,(R (R Z5163 u84 84) u107 107),Z1210,Z1210⟩,⟨Z2245,(R Z5810 u107 107),Z2245,Z2245⟩,⟨Z3318,(R Z6825 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4502 u56 56) u120 120),(R Z7768 u28 28),(R Z646 u93 93)⟩,⟨(R Z1603 u93 93),(R (R Z5330 u90 90) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨Z3517,Z6937,Z3517,Z3517⟩⟩,⟨⟨Z808,(R Z4913 u84 84),Z808,Z808⟩,⟨Z1797,(R (R Z5547 u93 93) u117 117),Z1797,Z1797⟩,⟨Z2674,Z6404,Z2674,Z2674⟩,⟨Z3760,Z7103,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,Z7143,(R u1 Z18 1)⟩,⟨Z859,(R Z4945 u90 90),Z859,Z859⟩,⟨(R u98 Z1846 98),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u62 Z2792 62),Z6512,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z294,(R Z4138 u84 84),Z7393,Z294⟩,⟨Z1110,(R (R Z5069 u84 84) u117 117),Z1110,Z1110⟩,⟨Z2058,(R Z5728 u117 117),Z2058,Z2058⟩,⟨Z3107,(R Z6758 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z443 12),(R Z4371 u93 93),(R Z7595 u28 28),(R u12 Z443 12)⟩,⟨(R u91 Z1370 91),(R Z5222 u93 93),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2282,(R (R Z5867 u56 56) u120 120),Z2282,Z2282⟩,⟨Z3378,(R Z6851 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z686,(R (R Z4577 u56 56) u120 120),Z686,Z686⟩,⟨Z1651,(R (R Z5373 u90 90) u107 107),Z1651,Z1651⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6176,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3593,Z6988,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z7197,Z35⟩,⟨(R Z942 u27 27),(R Z4987 u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1893,(R (R Z5629 u56 56) u120 120),Z1893,Z1893⟩,⟨(R (R Z2873 u117 117) u120 120),Z6632,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4184 u84 84),(R Z7449 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3182 62),(R (R Z6783 u28 28) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z497 12),(R (R (R Z4410 u56 56) u93 93) u120 120),(R Z7650 u28 28),(R u12 Z497 12)⟩,⟨(R u91 Z1393 91),Z5266,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 Z2332 111),(R Z5968 u68 68),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3443,Z6884,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),Z4623,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2630,(R Z6256 u28 28),Z2630,Z2630⟩,⟨Z3645,Z7054,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4058 u90 90),Z7232,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z991 u28 28),(R (R Z5009 u56 56) u120 120),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u98 Z1956 98),Z5665,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u121 Z2957 121),(R Z6718 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4226,(R Z7502 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,(R (R Z5786 u56 56) u120 120),Z2166,Z2166⟩,⟨Z3246,(R Z6807 u68 68),Z3246,Z3246⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4459 u56 56) u120 120),(R Z7736 u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1563,(R (R Z5289 u56 56) u120 120),Z1563,Z1563⟩,⟨(R u111 Z2430 111),Z6031,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3489,Z6905,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u98 Z1760 98),(R Z5530 u93 93),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2652,Z6331,Z2652,Z2652⟩,⟨Z3713,Z7077,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4092,Z7285,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5032 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2013 71),(R (R Z5706 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3030 57),(R Z6739 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4274 u90 90),(R Z7530 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5168 u84 84) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u12 Z2249 12),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3322,(R Z6830 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R Z651 u93 93),(R Z4519 u107 107),Z7792,(R Z651 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5338 u90 90) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6103,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3524,Z6950,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R Z4920 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),(R (R Z5552 u93 93) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2689 u50 50) u56 56),Z6424,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩,⟨Z3784,Z7112,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,Z7163,(R u65 Z22 65)⟩,⟨Z875,(R Z4950 u90 90),Z875,Z875⟩,⟨Z1852,Z5598,Z1852,Z1852⟩,⟨Z2825,(R Z6536 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z298,(R Z4150 u84 84),Z7409,Z298⟩,⟨Z1115,(R (R Z5077 u84 84) u90 90),Z1115,Z1115⟩,⟨Z2071,Z5733,Z2071,Z2071⟩,⟨(R Z3118 u122 122),(R Z6764 u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4378 u93 93),Z7616,(R u12 Z454 12)⟩,⟨(R u91 Z1375 91),(R Z5233 u93 93),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5872 u56 56) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3385,(R Z6864 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z695,Z4582,Z695,Z695⟩,⟨Z1655,(R (R Z5378 u90 90) u117 117),Z1655,Z1655⟩,⟨(R u114 (R u98 Z2592 98) 114),Z6192,(R u114 (R u98 Z2592 98) 114),(R u114 (R u98 Z2592 98) 114)⟩,⟨Z3609,(R Z6999 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,Z7202,(R u1 Z40 1)⟩,⟨(R u91 Z961 91),Z4994,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1898,(R (R Z5644 u56 56) u120 120),Z1898,Z1898⟩,⟨(R Z2877 u117 117),Z6656,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4198 u93 93),Z7470,(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z5119 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z5764 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3197 126),(R Z6789 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4416 u93 93),(R Z7690 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1464,(R Z5273 u117 117),Z1464,Z1464⟩,⟨(R Z2346 u110 110),(R Z5984 u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3451,Z6888,Z3451,Z3451⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4640 u56 56) u120 120),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u98 Z1740 98),(R (R Z5414 u90 90) u117 117),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2635,Z6276,Z2635,Z2635⟩,⟨Z3656,(R Z7058 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4068 u93 93),Z7243,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1030,Z5013,Z1030,Z1030⟩,⟨(R u98 Z1969 98),(R Z5673 u107 107),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z2961 121),(R Z6725 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4242 u56 56) u120 120),Z7510,(R u7 Z342 7)⟩,⟨Z1184,(R (R Z5153 u84 84) u117 117),Z1184,Z1184⟩,⟨Z2198,(R Z5795 u107 107),Z2198,Z2198⟩,⟨(R u126 Z3291 126),(R Z6814 u68 68),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z609,Z4472,(R Z7750 u28 28),Z609⟩,⟨(R Z1578 u27 27),(R (R Z5304 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u111 Z2441 111),Z6044,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3500,Z6913,Z3500,Z3500⟩⟩,⟨⟨Z794,(R (R Z4724 u56 56) u120 120),Z794,Z794⟩,⟨Z1770,(R Z5537 u93 93),Z1770,Z1770⟩,⟨Z2658,Z6352,Z2658,Z2658⟩,⟨Z3722,Z7083,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4104,Z7296,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z5039 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5713 u117 117),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6744 u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4279 u90 90) u107 107),Z7559,(R u1 Z402 1)⟩,⟨Z1235,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1235,Z1235⟩,⟨Z2253,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2253,Z2253⟩,⟨Z3333,(R Z6835 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z657,Z4526,Z7826,Z657⟩,⟨Z1634,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1634,Z1634⟩,⟨(R u111 Z2487 111),Z6112,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3546,Z6957,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z827 1),Z4925,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1824,(R (R Z5558 u93 93) u107 107),Z1824,Z1824⟩,⟨Z2700,Z6448,Z2700,Z2700⟩,⟨Z3800,(R Z7118 u28 28),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36361 ok36361)
