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
private def s20052 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 112161729380396) (lf 548869) (lf 548869)) (node (lf 96218878664867) (lf 6125057704176870785044) (lf 96218878664867) (lf 96218878664867)) (lf 53332287332425) (lf 3424597)) (node (node (lf 1187979) (lf 8265060189303468556360) (lf 1187979) (lf 1187979)) (node (lf 12819308711) (lf 7010528444612839030810) (lf 12819308711) (lf 12819308711)) (lf 141302345441489) (lf 105557411561483)) (node (node (lf 86871553228934) (lf 81372115009544) (lf 86871553228934) (lf 86871553228934)) (node (lf 5033746499) (lf 972888582535184458) (lf 5033746499) (lf 5033746499)) (lf 16510501042) (lf 12885426187)) (node (node (lf 12819095703) (lf 1044926379994693640) (lf 12819095703) (lf 12819095703)) (lf 14027432077) (lf 3178761) (lf 8043735265026314502172))) (node (node (node (lf 1597603) (lf 954873077803057204) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 7969885233938512265236) (lf 97318390243469) (lf 97318390243469)) (lf 136354476007636) (lf 3539297)) (node (node (lf 3288473613) (lf 9372062992111659581512) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 972878685319921696) (lf 34638576050203) (lf 34638576050203)) (lf 135805324288167) (lf 954857684640038923)) (node (node (lf 50031738724379) (lf 747678904554258440) (lf 50031738724379) (lf 50031738724379)) (lf 1679493) (lf 2023655) (lf 14228185172)) (node (node (lf 123708011454609) (lf 936853181466918920) (lf 123708011454609) (lf 123708011454609)) (lf 53331750395977) (lf 3522841) (lf 123151745187880))) (node (node (node (lf 319495) (lf 17046683700) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 6125057705276382412822) (lf 16040468655) (lf 16040468655)) (lf 6241869909) (lf 3441021)) (node (node (lf 5570207763) (lf 8265123246295321624660) (lf 5570207763) (lf 5570207763)) (node (lf 17114341567) (lf 8560081973902582349860) (lf 17114341567) (lf 17114341567)) (lf 16712016103) (lf 123154362794036)) (node (node (lf 10477894764999764770828) (lf 101165136265224) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1646665) (lf 1153058409375531192) (lf 16644104312)) (node (node (lf 1351717) (lf 7305586270103599759372) (lf 1351717) (lf 1351717)) (lf 6107619411) (lf 3457321) (lf 13422362664))) (node (node (node (lf 1663115) (lf 15435874362) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 972878684648833046) (lf 864788446912544912) (lf 864788446912544912)) (lf 123159933730974) (lf 85765799510027)) (node (node (lf 5704491029) (lf 15435874390) (lf 5704491029) (lf 5704491029)) (node (lf 141300197744825) (lf 7969930279830390702118) (lf 141300197744825) (lf 141300197744825)) (lf 16040911055) (lf 9328836666)) (node (node (lf 846764701413228684) (lf 972865486348091400) (lf 846764701413228684) (lf 846764701413228684)) (lf 15638077641) (lf 1153061708850118846) (lf 954848888547131420)) (node (node (lf 1035923583015338118) (lf 6124994653782087483412) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14564368533) (lf 3440955) (lf 1144034160575987752)))) (node (node (node (node (lf 1138821) (lf 119858310889516) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 6494001592850987663380) (lf 1417261) (lf 1417261)) (lf 5973385289) (lf 3490135)) (node (node (lf 1695889) (lf 116561655005256) (lf 1695889) (lf 1695889)) (node (lf 16577405079) (lf 6125057710773940551712) (lf 16577405079) (lf 16577405079)) (lf 1153045214162190496) (lf 116553870016523)) (node (node (lf 2214780937) (lf 720652908340805640) (lf 2214780937) (lf 2214780937)) (node (lf 13624729795) (lf 7674737351848366751806) (lf 13624729795) (lf 13624729795)) (lf 2023543) (lf 1008916276754251848)) (node (node (lf 4362346527) (lf 101166881308680) (lf 4362346527) (lf 4362346527)) (lf 7449747535) (lf 3195149) (lf 10469687324))) (node (node (node (lf 1409392645) (lf 1144026463994478644) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 8560262109091584475156) (lf 846771849111306380) (lf 846771849111306380)) (lf 1794139) (lf 3252619)) (node (node (lf 3288604689) (lf 1008918473160179788) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 7969930276531855818784) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 131407143297191) (lf 1008900883591462956)) (node (node (lf 87421711769747) (lf 891794094777597960) (lf 87421711769747) (lf 87421711769747)) (lf 56629748359235) (lf 1693419988264583256) (lf 1106006)) (node (node (lf 1008911880453079184) (lf 1044943972181000200) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 123709085556937) (lf 3375389) (lf 116553870164008))) (node (node (node (lf 1630343) (lf 12885426234) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 7674584207470803320854) (lf 12819226791) (lf 12819226791)) (lf 6510321741) (lf 3383707)) (node (node (lf 10134659219) (lf 123159530176596) (lf 10134659219) (lf 10134659219)) (node (lf 1144019871287591070) (lf 7969885242734605287460) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 136355080093896) (lf 1138740)) (node (node (lf 10478164982626875768844) (lf 972859988789870600) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 57730333745223) (lf 1007709) (lf 85765396955164)) (node (node (lf 10773096719422698307588) (lf 828747003226963980) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14698569923) (lf 3457325) (lf 13690830888))) (node (node (node (lf 81000833945388945089052676) (lf 7822338327135587500096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 7969885235038023893014) (lf 3959857203) (lf 3959857203)) (lf 139652608147614) (lf 85767678558219)) (node (node (lf 117108525670533) (lf 123159932829786) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557171361) (lf 891813893100847152) (lf 106115557171361) (lf 106115557171361)) (lf 140203773452463) (lf 1138746)) (node (node (lf 2214846487) (lf 792723697592205320) (lf 2214846487) (lf 2214846487)) (lf 1663051) (lf 17249018081) (lf 7822284264148849655836)) (node (node (lf 26940786663433) (lf 7674521155976508391444) (lf 26940786663433) (lf 26940786663433)) (lf 12618104419557713788950) (lf 3375425) (lf 1144040757645852712)))) (node (node (node (node (lf 1204359) (lf 139649520484396) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 828759098391920660) (lf 26941055082509) (lf 26941055082509)) (lf 8120967257) (lf 3490139)) (node (node (lf 1302663) (lf 1117002666804428872) (lf 1302663) (lf 1302663)) (node (lf 855785096216887446) (lf 7674593220167616217120) (lf 855785096216887446) (lf 855785096216887446)) (lf 61029942616135) (lf 1105960)) (node (node (lf 5972959253) (lf 792710503452475400) (lf 5972959253) (lf 5972959253)) (node (lf 1646787) (lf 8560226107782356140102) (lf 1646787) (lf 1646787)) (lf 8523800679) (lf 1117002667811340360)) (node (node (lf 4362346513) (lf 936845484885409800) (lf 4362346513) (lf 4362346513)) (lf 16040730831) (lf 3211535) (lf 126454307012636))) (node (node (node (lf 11074117765) (lf 14227767348) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 6493974572352735019030) (lf 4228259887) (lf 4228259887)) (lf 104576584816600607743361050) (lf 3449251)) (node (node (lf 11879456909) (lf 123158993305676) (lf 11879456909) (lf 11879456909)) (node (lf 105565801250972) (lf 828753601907441700) (lf 105565801250972) (lf 105565801250972)) (lf 1071984270166769830) (lf 9060171828)) (node (node (lf 711654513434574986) (lf 1044916484389896200) (lf 711654513434574986) (lf 711654513434574986)) (lf 98531217785703672605851654) (lf 136905775325369) (lf 139647037456470)) (node (node (lf 2886000675) (lf 1044953867785797640) (lf 2886000675) (lf 2886000675)) (lf 8265082710607389065360) (lf 3522845) (lf 136347495383080))) (node (node (node (lf 79791760605864921497911300) (lf 116554004594746) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416605737) (lf 7674593214670058078230) (lf 35737416605737) (lf 35737416605737)) (lf 6241755165) (lf 3539327)) (node (node (lf 10403111059) (lf 136353669906516) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028256) (lf 7969786164642314584102) (lf 175926223028256) (lf 175926223028256)) (lf 15973564586) (lf 105557411708939)) (node (node (lf 103914386186389) (lf 972862187813158920) (lf 103914386186389) (lf 103914386186389)) (lf 48933703852041) (lf 2097340) (lf 981870486713860124)) (node (node (lf 1368103) (lf 7969714092754625363980) (lf 1368103) (lf 1368103)) (lf 12544308438262711230546) (lf 3375413) (lf 1144030862041055272))) (node (node (node (lf 112711552868493) (lf 12885606464) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 8560262110191096102934) (lf 1466515) (lf 1466515)) (lf 1585320401054597152) (lf 1008892084880637963)) (node (node (lf 116558232961156) (lf 126458870415456) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197695649) (lf 8560181059691454447664) (lf 141300197695649) (lf 141300197695649)) (lf 974899) (lf 954868683179196480)) (node (node (lf 4228112407) (lf 972867685371379720) (lf 4228112407) (lf 4228112407)) (lf 14698520779) (lf 3162371) (lf 109961632350236)) (node (node (lf 57727649128485) (lf 7969687075554907602964) (lf 57727649128485) (lf 57727649128485)) (lf 66526426882133) (lf 3522881) (lf 954857684640104492)))) (node (node (node (node (lf 1335435) (lf 475188) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 891813891221798932) (lf 103915460059301) (lf 103915460059301)) (lf 136903762026697) (lf 3408225)) (node (node (lf 1695903) (lf 9371954905720602493000) (lf 1695903) (lf 1695903)) (node (lf 1107989974287171734) (lf 7969786161343779700768) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 61029808136231) (lf 94567060111404)) (node (node (lf 1261056276323024916) (lf 675621309442588680) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 1679561) (lf 16712130791) (lf 116557292945492)) (node (node (lf 123705863954589) (lf 114361557975048) (lf 123705863954589) (lf 123705863954589)) (lf 1695943) (lf 3227927) (lf 1116987273641295912))) (node (node (node (lf 1351813) (lf 15033172020) (lf 1351813) (lf 1351813)) (node (lf 7449600047) (lf 7674566193072293806102) (lf 7449600047) (lf 7449600047)) (lf 14698504347) (lf 3219847)) (node (node (lf 14027202705) (lf 1008922871206690900) (lf 14027202705) (lf 14027202705)) (node (lf 69823216705567) (lf 7969759141945038684196) (lf 69823216705567) (lf 69823216705567)) (lf 66527500755017) (lf 116557292929076)) (node (node (lf 18143888236565) (lf 738672804676943880) (lf 18143888236565) (lf 18143888236565)) (lf 927851487757353094) (lf 1153058410315186392) (lf 15033491552)) (node (node (lf 11476983971) (lf 7969660049559096819724) (lf 11476983971) (lf 11476983971)) (lf 1008921229187940496) (lf 3162407) (lf 1008911876090232872))) (node (node (node (lf 614411) (lf 14630469690) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 7305703369191469744150) (lf 106114751766673) (lf 106114751766673)) (lf 17114603679) (lf 1105931)) (node (node (lf 14161240211) (lf 1144034160575987798) (lf 14161240211) (lf 14161240211)) (node (lf 106115691421873) (lf 1044936279760633894) (lf 106115691421873) (lf 106115691421873)) (lf 1957999) (lf 116557292929082)) (node (node (lf 103914654638221) (lf 101165807435784) (lf 103914654638221) (lf 103914654638221)) (lf 14027399367) (lf 1720444884832141374) (lf 7822194192156302082076)) (node (node (lf 10847144907794593103878) (lf 7969786150348663422988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12544308438262711230484) (lf 3506485) (lf 704552))) (node (node (node (lf 7526974222789667537028) (lf 136352327729216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387172460461588500) (lf 7969714100451206758426) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15101272225) (lf 1116978478555529244)) (node (node (lf 5838659603) (lf 136354877866086) (lf 5838659603) (lf 5838659603)) (node (lf 9445602264933595545760) (lf 972881985465417790) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 111830139851395718072385586) (lf 1008911878707740736)) (node (node (lf 1319071) (lf 101166210138120) (lf 1319071) (lf 1319071)) (lf 59928820162635) (lf 3318163) (lf 8265060165114212745244)) (node (node (lf 10920940888539839889416) (lf 7305631310497920057364) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 6510288983) (lf 3457353) (lf 11543199788))))) (node (node (node (node (node (lf 548883) (lf 8043735273822407524396) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 6493992585651732906004) (lf 11745468587) (lf 11745468587)) (lf 66526963769429) (lf 3490133)) (node (node (lf 1187975) (lf 112163608428616) (lf 1187975) (lf 1187975)) (node (lf 12819308695) (lf 7453250302382673575962) (lf 12819308695) (lf 12819308695)) (lf 123709622460577) (lf 109960223064104)) (node (node (lf 2214780949) (lf 972858891627593748) (lf 2214780949) (lf 2214780949)) (node (lf 1630403) (lf 972891881070067792) (lf 1630403) (lf 1630403)) (lf 991349) (lf 1116998269764829248)) (node (node (lf 1302679) (lf 1071947978161569800) (lf 1302679) (lf 1302679)) (lf 114362968260748) (lf 3227913) (lf 8265096193911231774748))) (node (node (node (lf 7158066364012550996100) (lf 1008916274136809524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846773498580123812) (lf 8560181044298291658772) (lf 846773498580123812) (lf 846773498580123812)) (lf 136354006204616) (lf 3285391)) (node (node (lf 5435957261) (lf 8043735291414593568844) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909034) (lf 7674737335355692335136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 128108608413863) (lf 94563771711499)) (node (node (lf 85231410240267290920763402) (lf 792714901499052040) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1745029) (lf 2039929) (lf 1117009264881107028)) (node (node (lf 864779649745649808) (lf 972881979022753800) (lf 864779649745649808) (lf 864779649745649808)) (lf 101553310987325458780586000) (lf 3244315) (lf 426024))) (node (node (node (lf 581639) (lf 918839882200645690) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 6272631657866327261206) (lf 11745452199) (lf 11745452199)) (lf 6241869901) (lf 3506557)) (node (node (lf 1812127763) (lf 119860995244116) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117039) (lf 936849888569327652) (lf 140200686117039) (lf 140200686117039)) (lf 15638257865) (lf 126452897726516)) (node (node (lf 10478164982626875818004) (lf 891795194289242120) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 48933703852103) (lf 1040507) (lf 16643981323)) (node (node (lf 29139809902627) (lf 7674521151578461880332) (lf 29139809902627) (lf 29139809902627)) (lf 14698586323) (lf 3522857) (lf 954875276826345512))) (node (node (node (lf 1155085) (lf 16643981370) (lf 1155085) (lf 1155085)) (node (lf 105564995960976) (lf 7305766419586253045782) (lf 105564995960976) (lf 105564995960976)) (lf 139653010899102) (lf 864776894657298443)) (node (node (lf 5704687637) (lf 1144040757645852758) (lf 5704687637) (lf 5704687637)) (node (lf 106115691323553) (lf 8560226090190170095654) (lf 106115691323553) (lf 106115691323553)) (lf 16040911023) (lf 119852807700491)) (node (node (lf 846763051944411276) (lf 1044923081459761160) (lf 846763051944411276) (lf 846763051944411276)) (lf 15638143177) (lf 17249067257) (lf 85767678803996)) (node (node (lf 26940786663461) (lf 6493929535256949604372) (lf 26940786663461) (lf 26940786663461)) (lf 118761551708308) (lf 3506491) (lf 15033172008)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 7674593213570546450452) (lf 26941055131685) (lf 26941055131685)) (lf 8120901717) (lf 3359067)) (node (node (lf 1302667) (lf 9371900862525073948744) (lf 1302667) (lf 1302667)) (node (lf 12819259559) (lf 6493992592248802672672) (lf 12819259559) (lf 12819259559)) (lf 1908901) (lf 9060401192)) (node (node (lf 5972959255) (lf 738667307118723080) (lf 5972959255) (lf 5972959255)) (node (lf 14161600707) (lf 7969885257028256448574) (lf 14161600707) (lf 14161600707)) (lf 8523817079) (lf 1035937874518523976)) (node (node (lf 4362346525) (lf 855780690384781320) (lf 4362346525) (lf 4362346525)) (lf 5302214727) (lf 3244301) (lf 8265123215508996046876))) (node (node (node (lf 2483134469) (lf 116554004594740) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580074636) (lf 7305604289999667413014) (lf 846773498580074636) (lf 846773498580074636)) (lf 12765696388745191374922) (lf 3375481)) (node (node (lf 5436088337) (lf 13690912844) (lf 5436088337) (lf 5436088337)) (node (lf 12953559213) (lf 8560226086891635212320) (lf 12953559213) (lf 12953559213)) (lf 135805189808295) (lf 11543830572)) (node (node (lf 120407194837147) (lf 909808493555515400) (lf 120407194837147) (lf 120407194837147)) (lf 47834058006599) (lf 1693419988130267224) (lf 704523)) (node (node (lf 1008911880453062800) (lf 1071965570347876360) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 123709085556881) (lf 3391773) (lf 119852807700520))) (node (node (node (lf 4899020805) (lf 13422362682) (lf 4899020805) (lf 4899020805)) (node (lf 16040452263) (lf 7969732112650693017622) (lf 16040452263) (lf 16040452263)) (lf 6510321693) (lf 3408255)) (node (node (lf 10403094675) (lf 9150593983432754987092) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 7969930278730879074340) (lf 1581121) (lf 1581121)) (lf 16040681643) (lf 136348502523956)) (node (node (lf 88521223397525) (lf 1044917583901540360) (lf 88521223397525) (lf 88521223397525)) (lf 48933166964745) (lf 893021) (lf 918820090991149084)) (node (node (lf 11611185315) (lf 7453178237092054122508) (lf 11611185315) (lf 11611185315)) (lf 14698569875) (lf 3178801) (lf 116554004594728))) (node (node (node (lf 81000834017446539126980612) (lf 112163071557696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 8560181045397803286550) (lf 3557187619) (lf 3557187619)) (lf 1843297) (lf 85771235803164)) (node (node (lf 85771907383428) (lf 126458467762266) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557105825) (lf 936849889374634032) (lf 106115557105825) (lf 106115557105825)) (lf 1144045712428351662) (lf 136348502523962)) (node (node (lf 4228128799) (lf 101166075904008) (lf 4228128799) (lf 4228128799)) (lf 12175202411205714526218) (lf 17249018049) (lf 864776896133988380)) (node (node (lf 57727649128487) (lf 7969669061156398088212) (lf 57727649128487) (lf 57727649128487)) (lf 1777753) (lf 3408193) (lf 16643981352)))) (node (node (node (node (lf 1335431) (lf 116553870164020) (lf 1335431) (lf 1335431)) (node (lf 11068532859376786292772) (lf 7674638249566820237332) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 8120901705) (lf 3539291)) (node (node (lf 1433735) (lf 119860189937736) (lf 1433735) (lf 1433735)) (node (lf 1107989974287270054) (lf 7969741125347505913888) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 61029942616103) (lf 327691)) (node (node (lf 5972860937) (lf 891789696731021320) (lf 5972860937) (lf 5972860937)) (node (lf 1679555) (lf 8560262136579375169606) (lf 1679555) (lf 1679555)) (lf 8523800663) (lf 1008918475777507404)) (node (node (lf 6509830161) (lf 972874282441244680) (lf 6509830161) (lf 6509830161)) (lf 13893198023) (lf 3244303) (lf 136349911810076))) (node (node (node (lf 1155205) (lf 1144030862041055284) (lf 1155205) (lf 1155205)) (node (lf 3154468903) (lf 828750302432985110) (lf 3154468903) (lf 3154468903)) (lf 12765696388194831515674) (lf 3506553)) (node (node (lf 14026940557) (lf 136353133035596) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 7305658340891777351716) (lf 1564735) (lf 1564735)) (lf 1108013067185733798) (lf 105562176487476)) (node (node (lf 8043492070650799079562) (lf 1071938082556772360) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 98531217821735768159698950) (lf 141303956185273) (lf 1008926169741606923)) (node (node (lf 11208532131) (lf 1071975465952673800) (lf 11208532131) (lf 11208532131)) (lf 941365585509941392) (lf 3178789) (lf 139646432919592))) (node (node (node (lf 106507) (lf 14227767354) (lf 106507) (lf 106507)) (node (lf 35737416572945) (lf 7969741119849947774998) (lf 35737416572945) (lf 35737416572945)) (lf 17114603739) (lf 9060024331)) (node (node (lf 12013723795) (lf 139652204838996) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047604256) (lf 8560081975002093977638) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1654954) (lf 109960223064122)) (node (node (lf 103914386186381) (lf 738678302235164680) (lf 103914386186381) (lf 103914386186381)) (lf 57729796874249) (lf 2089087) (lf 1008892084880736284)) (node (node (lf 10846892702916925472774) (lf 7969732107153134878732) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 102762974726248130400632852) (lf 3391797) (lf 119852807929896))) (node (node (node (lf 95118293049477) (lf 119859653066816) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 6272613645666841002010) (lf 29140480991253) (lf 29140480991253)) (lf 12986944727638820388896) (lf 10469212167)) (node (node (lf 954848892909928580) (lf 136354475212896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197630113) (lf 7969930285327948841008) (lf 141300197630113) (lf 141300197630113)) (lf 1007699) (lf 954868679756480523)) (node (node (lf 10805829787) (lf 1044925280483049480) (lf 10805829787) (lf 10805829787)) (lf 14698504387) (lf 3187075) (lf 7822338307344378200092)) (node (node (lf 57727112224777) (lf 6125039689778361270292) (lf 57727112224777) (lf 57727112224777)) (lf 5973401685) (lf 3547567) (lf 11543150636)))) (node (node (node (node (lf 1597579) (lf 139646432919604) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 936849887495585812) (lf 95119232770189) (lf 95119232770189)) (lf 136904298930377) (lf 3440993)) (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (node (lf 1107989973884518550) (lf 8560081971703559094304) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 65427854647335) (lf 94567060160556)) (node (node (lf 1261056276323024904) (lf 693635708220506120) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 1745097) (lf 2040055) (lf 981901273039798283)) (node (node (lf 106113677893777) (lf 118759604551688) (lf 106113677893777) (lf 106113677893777)) (lf 16040714439) (lf 3408153) (lf 1144008871808172072))) (node (node (node (lf 1105927) (lf 1144037459110920244) (lf 1105927) (lf 1105927)) (node (lf 11879702699) (lf 7969714098252183502870) (lf 11879702699) (lf 11879702699)) (lf 120410684874907) (lf 3375485)) (node (node (lf 936845490254913676) (lf 1035944469373567060) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11732417495893935505438) (lf 828759099465662500) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 66527500754985) (lf 9060401204)) (node (node (lf 18143888236557) (lf 747680004065902600) (lf 18143888236557) (lf 18143888236557)) (lf 8486430125394151096454) (lf 1153058410315186360) (lf 15033171979)) (node (node (lf 12013854883) (lf 6051207673089068548108) (lf 12013854883) (lf 12013854883)) (lf 1728595) (lf 3211559) (lf 12885426216))) (node (node (node (lf 1155211) (lf 1144034160575987770) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 7674638250666331865110) (lf 864788446912544912) (lf 864788446912544912)) (lf 17114554575) (lf 774704906874748956)) (node (node (lf 7748434236364146507923) (lf 1035951066443415638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691421857) (lf 7674737338654227218470) (lf 106115691421857) (lf 106115691421857)) (lf 69826438291535) (lf 116553870163979)) (node (node (lf 103914386137229) (lf 891800691847462920) (lf 103914386137229) (lf 103914386137229)) (lf 14564270279) (lf 14093884496544902529086) (lf 8043555121041219354652)) (node (node (lf 11745419427) (lf 936849886958714892) (lf 11745419427) (lf 11745419427)) (lf 14564368595) (lf 3522869) (lf 136347495612456))) (node (node (node (lf 7527046280383705464964) (lf 139650862661696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819308723) (lf 7453223280784909303834) (lf 12819308723) (lf 12819308723)) (lf 17248821457) (lf 94567060045864)) (node (node (lf 5838725143) (lf 9372063008604333998182) (lf 5838725143) (lf 5838725143)) (node (lf 9445602264933595480224) (lf 936857586492899398) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023635) (lf 1008911876090232843)) (node (node (lf 10671579287) (lf 891803990382395400) (lf 10671579287) (lf 10671579287)) (lf 44535388921869) (lf 3449251) (lf 112160655638556)) (node (node (lf 10920940892388331913224) (lf 7674566191972782178324) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 66526426882121) (lf 3162443) (lf 1116987273641410604))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116559775957036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 7674584206371291693076) (lf 11611234467) (lf 11611234467)) (lf 6510288981) (lf 3539285)) (node (node (lf 1302673) (lf 954873077937373256) (lf 1302673) (lf 1302673)) (node (lf 12416508055) (lf 7453277323980437848090) (lf 12416508055) (lf 12416508055)) (lf 141302345441441) (lf 112159246352424)) (node (node (lf 1543675913) (lf 666609712007053320) (lf 1543675913) (lf 1543675913)) (node (lf 1663171) (lf 1044949475108126800) (lf 1663171) (lf 1663171)) (lf 958549) (lf 1144019866924613643)) (node (node (lf 1564831) (lf 792726996127137800) (lf 1564831) (lf 1564831)) (lf 5436465227) (lf 3293449) (lf 116558702215196))) (node (node (node (lf 1409359877) (lf 13422362676) (lf 1409359877) (lf 1409359877)) (node (lf 792728653582860428) (lf 7969930269934786052116) (lf 792728653582860428) (lf 792728653582860428)) (lf 136354476007624) (lf 3482023)) (node (node (lf 3288473609) (lf 8265096220299510841420) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909018) (lf 7969885240535582031904) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 135805726941383) (lf 94567328825388)) (node (node (lf 85232590831888008332066826) (lf 101165002031112) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 954875284611940484) (lf 13872496543863466164312) (lf 1144030862041055243)) (node (node (lf 1008894837821505680) (lf 936857579513495560) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 123709085573325) (lf 3277083) (lf 136347495333928))) (node (node (node (lf 1237127) (lf 954868679756480570) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 6493992586751244533782) (lf 12819226795) (lf 12819226795)) (lf 6241869853) (lf 3539325)) (node (node (lf 3422740499) (lf 9371927890719907987540) (lf 3422740499) (lf 3422740499)) (node (lf 17114325167) (lf 972878685588357156) (lf 17114325167) (lf 17114325167)) (lf 136904835915977) (lf 1105972)) (node (node (lf 10478164982626875817996) (lf 909809593067159560) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 57729796874311) (lf 1007707) (lf 16644137080)) (node (node (lf 29140078370853) (lf 7969669056758351577100) (lf 29140078370853) (lf 29140078370853)) (lf 14295916739) (lf 3162411) (lf 981896874993221672))) (node (node (node (lf 42334217805837) (lf 17046683706) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995944592) (lf 7453376400973216923670) (lf 105564995944592) (lf 105564995944592)) (lf 1144037465285836958) (lf 954848891969896476)) (node (node (lf 46732801187861) (lf 16643981398) (lf 46732801187861) (lf 46732801187861)) (node (lf 141300197744817) (lf 7969786166841337839658) (lf 141300197744817) (lf 141300197744817)) (lf 17114718415) (lf 475143)) (node (node (lf 846764701413179532) (lf 747687700647411720) (lf 846764701413179532) (lf 846764701413179532)) (lf 128107668971721) (lf 17249067233) (lf 10469457948)) (node (node (lf 22542605918217) (lf 828744804740546580) (lf 22542605918217) (lf 22542605918217)) (lf 48934106488855) (lf 3522875) (lf 1144037459110920232)))) (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 8560036929110215540756) (lf 26941055131661) (lf 26941055131661)) (lf 66526963769417) (lf 3391835)) (node (node (lf 1433739) (lf 1008916274136924232) (lf 1433739) (lf 1433739)) (node (lf 12013854871) (lf 7969732118148251156512) (lf 12013854871) (lf 12013854871)) (lf 1900708) (lf 123154362794024)) (node (node (lf 5972877321) (lf 747674506507681800) (lf 5972877321) (lf 5972877321)) (node (lf 14161633475) (lf 7969930293024530235454) (lf 14161633475) (lf 14161633475)) (lf 8121147495) (lf 13422878792)) (node (node (lf 6509830173) (lf 891809487940616200) (lf 6509830173) (lf 6509830173)) (lf 14027448519) (lf 3293453) (lf 119857237147676))) (node (node (node (lf 2483200005) (lf 981901273039798324) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 6051252714582900473878) (lf 3288719403) (lf 3288719403)) (lf 12765696388745191374874) (lf 3408249)) (node (node (lf 5436219409) (lf 8265123241897275113548) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 8560262115688654241824) (lf 12953559197) (lf 12953559197)) (lf 1108016365787996358) (lf 11543085067)) (node (node (lf 120407060603027) (lf 936830091722391560) (lf 120407060603027) (lf 120407060603027)) (lf 56630687899719) (lf 136905775456473) (lf 1138774)) (node (node (lf 2617548835) (lf 972891874627551240) (lf 2617548835) (lf 2617548835)) (lf 123709085524113) (lf 3440925) (lf 123151745237032))) (node (node (node (lf 4899086345) (lf 954875276826345530) (lf 4899086345) (lf 4899086345)) (node (lf 16040583343) (lf 6494001593950499291158) (lf 16040583343) (lf 16040583343)) (lf 6241820749) (lf 3441023)) (node (node (lf 12013707411) (lf 9371954912317672259668) (lf 12013707411) (lf 12013707411)) (node (lf 35738356162593) (lf 828759099599880230) (lf 35738356162593) (lf 35738356162593)) (lf 1949898) (lf 139646432870411)) (node (node (lf 88521223397517) (lf 720660604922314760) (lf 88521223397517) (lf 88521223397517)) (lf 57729259986953) (lf 1711434936395595868) (lf 954848888546983964)) (node (node (lf 11611185285) (lf 7969687071156861091852) (lf 11611185285) (lf 11611185285)) (lf 981901281160872082) (lf 3211569) (lf 1008922871206674472))) (node (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557187603) (lf 7969930271034297679894) (lf 3557187603) (lf 3557187603)) (lf 1585320401323098192) (lf 981870486713761803)) (node (node (lf 954848892909928580) (lf 136354072559706) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288670369) (lf 972878686393663536) (lf 106115288670369) (lf 106115288670369)) (lf 1007735) (lf 900825487650652224)) (node (node (lf 2080595991) (lf 891802890870751240) (lf 2080595991) (lf 2080595991)) (lf 13893214411) (lf 17248821441) (lf 105563585773596)) (node (node (lf 57727112241161) (lf 8559964871516177481748) (lf 57727112241161) (lf 57727112241161)) (lf 53332287348821) (lf 3440961) (lf 17046683688)))) (node (node (node (node (lf 1597575) (lf 5771837492) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 7969786154746709934100) (lf 97318390292645) (lf 97318390292645)) (lf 123709622493385) (lf 3318163)) (node (node (lf 1695879) (lf 123158724870216) (lf 1695879) (lf 1695879)) (node (lf 1107989974287270038) (lf 8560036935707285307424) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 57731273252903) (lf 1138728)) (node (node (lf 5972959241) (lf 909804095508938760) (lf 5972959241) (lf 5972959241)) (node (lf 1745091) (lf 8560262142076933308496) (lf 1745091) (lf 1745091)) (lf 7986798679) (lf 13691314252)) (node (node (lf 6510092321) (lf 1044931877552914440) (lf 6510092321) (lf 6510092321)) (lf 1695947) (lf 3260687) (lf 139648446742556))) (node (node (node (lf 11074183301) (lf 704564) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 7010483406417541988374) (lf 4228243495) (lf 4228243495)) (lf 14698569931) (lf 3539321)) (node (node (lf 11879587985) (lf 139651667968076) (lf 11879587985) (lf 11879587985)) (node (lf 69823350956091) (lf 7969741127546529169444) (lf 69823350956091) (lf 69823350956091)) (lf 1108016365720617126) (lf 105557411659787)) (node (node (lf 981871590588432522) (lf 693636807732150280) (lf 981871590588432522) (lf 981871590588432522)) (lf 127007083520195) (lf 141303956054201) (lf 14630469639)) (node (node (lf 11476967587) (lf 1071984262045827080) (lf 11476967587) (lf 11476967587)) (lf 1008921229322190992) (lf 3227941) (lf 954868679756480552))) (node (node (node (lf 221195) (lf 1144030862041055290) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 6494019608349008805910) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15101288607) (lf 94567060045835)) (node (node (lf 14161207443) (lf 9372062998708729348180) (lf 14161207443) (lf 14161207443)) (node (lf 175926222913568) (lf 891813892429758502) (lf 175926222913568) (lf 175926222913568)) (lf 15973564586) (lf 112159246352442)) (node (node (lf 88521223348365) (lf 747685501624123400) (lf 88521223348365) (lf 88521223348365)) (lf 57730333745161) (lf 1720444884832141422) (lf 10469310492)) (node (node (lf 88859811084653856798556166) (lf 6272640659568023879692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12544308436063486623764) (lf 3424565) (lf 123151745466408))) (node (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387172460461703204) (lf 828750302701420570) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15101272273) (lf 10469212171)) (node (node (lf 116558702747780) (lf 139653010145376) (lf 116558702747780) (lf 116558702747780)) (node (lf 7121298999747529801888) (lf 891817192172601406) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1007667) (lf 105562176667712)) (node (node (lf 10805829783) (lf 765703198936973320) (lf 10805829783) (lf 10805829783)) (lf 8043708269824413548682) (lf 3195139) (lf 918820091662532636)) (node (node (lf 57727649128457) (lf 6493974571253223391252) (lf 57727649128457) (lf 57727649128457)) (lf 53332287348809) (lf 3227975) (lf 864785690750566444)))) (node (node (node (node (lf 1335443) (lf 105558888153140) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 972878684514615316) (lf 103915460059277) (lf 103915460059277)) (lf 1117015867454554312) (lf 3490145)) (node (node (lf 7600842271574581133446) (lf 136352864600136) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711688377) (lf 891813892027105312) (lf 16711688377) (lf 16711688377)) (lf 131407277777095) (lf 94561892663307)) (node (node (lf 1261056276323008520) (lf 720657306387382280) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 1646725) (lf 17114783975) (lf 1008922873824018516)) (node (node (lf 123705863938193) (lf 127555697704968) (lf 123705863938193) (lf 123705863938193)) (lf 1958095) (lf 3424537) (lf 116553870114856))) (node (node (node (lf 73735) (lf 15435874356) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 8560009908611962896406) (lf 11879702695) (lf 11879702695)) (lf 120410617757850) (lf 3391869)) (node (node (lf 1543675923) (lf 14227783764) (lf 1543675923) (lf 1543675923)) (node (lf 12953575599) (lf 7305703376888051138596) (lf 12953575599) (lf 12953575599)) (lf 57731273269289) (lf 5771788299)) (node (node (lf 15944730714125) (lf 765694402843820040) (lf 15944730714125) (lf 15944730714125)) (lf 1035937878814244998) (lf 1153058410315055288) (lf 1117015861950873696)) (node (node (lf 12013887651) (lf 6272568601973985820684) (lf 12013887651) (lf 12013887651)) (lf 5839167571) (lf 3227943) (lf 954873077803057192))) (node (node (node (lf 1269899) (lf 15033172026) (lf 1269899) (lf 1269899)) (node (lf 105564995961004) (lf 7969786155846221561878) (lf 105564995961004) (lf 105564995961004)) (lf 17114554527) (lf 85770967089180)) (node (node (lf 1220629) (lf 15033172054) (lf 1220629) (lf 1220629)) (node (lf 106115691389105) (lf 7969885243834116915238) (lf 106115691389105) (lf 106115691389105)) (lf 69826438291503) (lf 116557561364538)) (node (node (lf 720662262378037388) (lf 909815090625380360) (lf 720662262378037388) (lf 720662262378037388)) (lf 15638012103) (lf 17114783983) (lf 981870486713958428)) (node (node (lf 15503515811) (lf 972878683977744396) (lf 15503515811) (lf 15503515811)) (lf 119311307530389) (lf 3359035) (lf 1008926169741606952))) (node (node (node (lf 7527046286980775231620) (lf 7822338331533634011208) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416606375) (lf 7453232287984164061210) (lf 12416606375) (lf 12416606375)) (lf 15101206689) (lf 9060122664)) (node (node (lf 10256777031044682629126) (lf 139654620758136) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9445602264933327044768) (lf 972886383511928902) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2023603) (lf 1035933476472012864)) (node (node (lf 12819095707) (lf 936839987327189000) (lf 12819095707) (lf 12819095707)) (lf 14027432139) (lf 3514795) (lf 9150503880653881835548)) (node (node (lf 1400875) (lf 7969714097152671875092) (lf 1400875) (lf 1400875)) (lf 5973401673) (lf 3244369) (lf 105564659515436))))) (node (node (node (node (node (lf 1106053) (lf 11543429164) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 7969732111551181389844) (lf 783720904639398026) (lf 783720904639398026)) (lf 66526426865737) (lf 3359063)) (node (node (lf 1433745) (lf 8265096218100487585864) (lf 1433745) (lf 1433745)) (node (lf 16577405095) (lf 7453340374375221149722) (lf 16577405095) (lf 16577405095)) (lf 141302345375905) (lf 116557292929064)) (node (node (lf 5972877333) (lf 675616911396012040) (lf 5972877333) (lf 5972877333)) (node (lf 1728707) (lf 1044953873154637912) (lf 1728707) (lf 1728707)) (lf 958517) (lf 109960223178824)) (node (node (lf 1318945) (lf 972870983906312200) (lf 1318945) (lf 1318945)) (lf 5436465223) (lf 3178765) (lf 981870486714236956))) (node (node (node (lf 2483101701) (lf 13690830900) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580123788) (lf 8560226080294565445652) (lf 846773498580123788) (lf 846773498580123788)) (lf 1117015867454554312) (lf 3359091)) (node (node (lf 5435957257) (lf 116561923440716) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957843482) (lf 8560181050895361425440) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 135805726941351) (lf 981879282806915083)) (node (node (lf 85232590957989897410068490) (lf 855765297221763080) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 47833655337027) (lf 1693419988264583272) (lf 123154362794070)) (node (node (lf 1008911880453079196) (lf 972886377069330440) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 123709085573321) (lf 3293467) (lf 112155286781992))) (node (node (node (lf 1368199) (lf 105558888153146) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 7305649325995941199894) (lf 16040452267) (lf 16040452267)) (lf 6510321749) (lf 3359103)) (node (node (lf 5570224147) (lf 8486511196778003169364) (lf 5570224147) (lf 5570224147)) (node (lf 17114325151) (lf 7674737337554715590692) (lf 17114325151) (lf 17114325151)) (lf 16712016073) (lf 425995)) (node (node (lf 10478164980977407000588) (lf 936831191234035720) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 44535120453641) (lf 1007675) (lf 17046683659)) (node (node (lf 29139809902597) (lf 6272586616372495335436) (lf 29139809902597) (lf 29139809902597)) (lf 14295916691) (lf 3195179) (lf 1008918473160097832))) (node (node (node (lf 80999653353768227677749252) (lf 109964048269376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 7674737329858134196246) (lf 1466419) (lf 1466419)) (lf 139653010800798) (lf 954848888546885643)) (node (node (lf 117108525670547) (lf 17046683734) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115557171377) (lf 972878685991010346) (lf 106115557171377) (lf 106115557171377)) (lf 17114718383) (lf 475147)) (node (node (lf 2214846491) (lf 765702099425329160) (lf 2214846491) (lf 2214846491)) (lf 1044953874766045382) (lf 17249067201) (lf 7527136358968959959068)) (node (node (lf 57727112241189) (lf 7305586274501646270484) (lf 57727112241189) (lf 57727112241189)) (lf 12618104419557713788998) (lf 3309887) (lf 15435874344)))) (node (node (node (node (lf 1597573) (lf 136350985551916) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 7969759133148945661972) (lf 24741897609229) (lf 24741897609229)) (lf 6510288969) (lf 3440987)) (node (node (lf 1695883) (lf 13422477384) (lf 1695883) (lf 1695883)) (node (lf 12819161239) (lf 6494001599448057430048) (lf 12819161239) (lf 12819161239)) (lf 1892455) (lf 126452897726504)) (node (node (lf 2214764553) (lf 765688905285599240) (lf 2214764553) (lf 2214764553)) (node (lf 14295834819) (lf 7969930297422576746566) (lf 14295834819) (lf 14295834819)) (lf 8121147479) (lf 13422911560)) (node (node (lf 53330676293661) (lf 909823886718533640) (lf 53330676293661) (lf 53330676293661)) (lf 1712335) (lf 3162383) (lf 123155772080156))) (node (node (node (lf 10000375941) (lf 1008922871206674484) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 6125039690877872898070) (lf 3288719399) (lf 3288719399)) (lf 12765696388745191309338) (lf 3424633)) (node (node (lf 10805715085) (lf 119860458373196) (lf 10805715085) (lf 10805715085)) (node (lf 12684992669) (lf 6494001601647080685604) (lf 12684992669) (lf 12684992669)) (lf 1108016365787996326) (lf 11543863340)) (node (node (lf 120407194820755) (lf 972858889278226440) (lf 120407194820755) (lf 120407194820755)) (lf 56630687883331) (lf 136905775456441) (lf 136348502523990)) (node (node (lf 2885984291) (lf 1044949469739221000) (lf 2885984291) (lf 2885984291)) (lf 1008921229322191048) (lf 3490077) (lf 475176))) (node (node (node (lf 4899282953) (lf 13690830906) (lf 4899282953) (lf 4899282953)) (node (lf 1450033) (lf 7305658333195195957270) (lf 1450033) (lf 1450033)) (lf 6241820701) (lf 3506559)) (node (node (lf 14161191059) (lf 126458065109076) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 7305703377987562766374) (lf 175926223028272) (lf 175926223028272)) (lf 1949866) (lf 105562176487482)) (node (node (lf 103914654638235) (lf 792718200033984520) (lf 103914654638235) (lf 103914654638235)) (lf 57730333810761) (lf 2105533) (lf 85767678656540)) (node (node (lf 94569074278532) (lf 828750301761896460) (lf 94569074278532) (lf 94569074278532)) (lf 1744981) (lf 3309873) (lf 14227767336))) (node (node (node (lf 112710479126669) (lf 981890277923536960) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466531) (lf 8560226081394077073430) (lf 1466531) (lf 1466531)) (lf 1585320401323098144) (lf 1008892087498440732)) (node (node (lf 116558702747794) (lf 139652607492186) (lf 116558702747794) (lf 116558702747794)) (node (lf 141300197695665) (lf 1044936280431722544) (lf 141300197695665) (lf 141300197695665)) (lf 974931) (lf 918839882200645643)) (node (node (lf 4228112411) (lf 936838887815544840) (lf 4228112411) (lf 4228112411)) (lf 13758980291) (lf 1157564758855778496) (lf 8043681221830785957916)) (node (node (lf 26940786647049) (lf 828747003763834900) (lf 26940786647049) (lf 26940786647049)) (lf 48934106603593) (lf 3506497) (lf 1144050653250650152)))) (node (node (node (node (lf 1204363) (lf 119852807700532) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 8560081965106489327636) (lf 97318390292621) (lf 97318390292621)) (lf 136904298930389) (lf 3375457)) (node (node (lf 1433759) (lf 9150593976835685220424) (lf 1433759) (lf 1433759)) (node (lf 1107986675349635222) (lf 7305703374689027883040) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 56631493189671) (lf 136348502523944)) (node (node (lf 1261025489326342152) (lf 972854491231649800) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 14295867593) (lf 17114800375) (lf 1117004866834595916)) (node (node (lf 106113677910173) (lf 108863999754248) (lf 106113677910173) (lf 106113677910173)) (lf 16040714443) (lf 3293455) (lf 11543085096))) (node (node (node (lf 1220741) (lf 14630469684) (lf 1220741) (lf 1220741)) (node (lf 7449468967) (lf 7305631311597431685142) (lf 7449468967) (lf 7449468967)) (lf 14698569883) (lf 3187075)) (node (node (lf 14027071633) (lf 981901273039814740) (lf 14027071633) (lf 14027071633)) (node (lf 69823216705583) (lf 8560036937906308562980) (lf 69823216705583) (lf 69823216705583)) (lf 1908841) (lf 109960223064116)) (node (node (lf 1286173) (lf 720658405899026440) (lf 1286173) (lf 1286173)) (lf 127007486189767) (lf 136904835801273) (lf 1035951068658057312)) (node (node (lf 12013838499) (lf 828743704692031500) (lf 12013838499) (lf 12013838499)) (lf 1008921229322158224) (lf 3309861) (lf 981890277923356712))) (node (node (node (lf 352267) (lf 704570) (lf 352267) (lf 352267)) (node (lf 11215841098488869093392) (lf 7305676347593705472022) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 17114603727) (lf 9060401163)) (node (node (lf 12013756563) (lf 14630469718) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421881) (lf 972878685722574886) (lf 106115691421881) (lf 106115691421881)) (lf 7315497005) (lf 112159514787898)) (node (node (lf 103914654638229) (lf 792721498568917000) (lf 103914654638229) (lf 103914654638229)) (lf 12101532535098593320968) (lf 14093884496544902529086) (lf 774704901304713244)) (node (node (lf 10847144907794660253702) (lf 7969759128750899150860) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 12544308438262509879316) (lf 3473717) (lf 126450683002920))) (node (node (node (lf 6346382602072256233604) (lf 126456722931776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387172460461703188) (lf 7453205266386399789082) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 17248821465) (lf 10470121500)) (node (node (lf 1237015) (lf 9372063005305799114848) (lf 1237015) (lf 1237015)) (node (lf 9445602264933595545776) (lf 936853188446388286) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 679987) (lf 981890277923356683)) (node (node (lf 12819112095) (lf 792724797103849480) (lf 12819112095) (lf 12819112095)) (lf 1679437) (lf 3227907) (lf 8043699236229295472668)) (node (node (lf 10920940892388331929636) (lf 828750302298767380) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 66526963769431) (lf 3293511) (lf 954857684640153644)))) (node (node (node (node (lf 1597587) (lf 12885426228) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 7674737328758622568468) (lf 103915728511141) (lf 103915728511141)) (lf 123159866671304) (lf 3514795)) (node (node (lf 2214731789) (lf 139651399532616) (lf 2214731789) (lf 2214731789)) (node (lf 16644571321) (lf 936849888300892192) (lf 16644571321) (lf 16644571321)) (lf 131407277777063) (lf 918828891043889196)) (node (node (lf 1269787) (lf 738671705165299720) (lf 1269787) (lf 1269787)) (lf 1745101) (lf 2089207) (lf 1035944471588290644)) (node (node (lf 123708011454621) (lf 891817184522125320) (lf 123708011454621) (lf 123708011454621)) (lf 1712209) (lf 3490073) (lf 119852807651368))) (node (node (node (lf 188423) (lf 16643981364) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 8781370837496880168982) (lf 12819243183) (lf 12819243183)) (lf 6510321755) (lf 3416479)) (node (node (lf 1812111379) (lf 1117009263874195540) (lf 1812111379) (lf 1812111379)) (node (lf 12953575583) (lf 7969786163542802956324) (lf 12953575583) (lf 12953575583)) (lf 66527500509225) (lf 119852807651339)) (node (node (lf 18143888187405) (lf 792716001010696200) (lf 18143888187405) (lf 18143888187405)) (lf 1035941177349128326) (lf 1121531562716496056) (lf 1144037459110920203)) (node (node (lf 801734203301724323) (lf 6493929530858903093260) (lf 801734203301724323) (lf 801734203301724323)) (lf 6107603027) (lf 3309863) (lf 109956934729768))) (node (node (node (lf 1400971) (lf 1144037459110920250) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 936849887629803542) (lf 97318457409680) (lf 97318457409680)) (lf 139653010899150) (lf 85765396856843)) (node (node (lf 3557007381) (lf 1117015860944044118) (lf 3557007381) (lf 3557007381)) (node (lf 106115691389089) (lf 8560181054193896308774) (lf 106115691389089) (lf 106115691389089)) (lf 17114718439) (lf 5771837451)) (node (node (lf 846764701413228692) (lf 936836688792256520) (lf 846764701413228692) (lf 846764701413228692)) (lf 14564335817) (lf 17114718399) (lf 10469408796)) (node (node (lf 15503581351) (lf 5903633724897170210836) (lf 15503581351) (lf 15503581351)) (lf 14295916693) (lf 3391803) (lf 14630469672))) (node (node (node (lf 81605370723245044590002182) (lf 918844280918343752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606359) (lf 6494019610548032061466) (lf 12416606359) (lf 12416606359)) (lf 17248821409) (lf 105562176487464)) (node (node (lf 10671546515) (lf 81371712356360) (lf 10671546515) (lf 10671546515)) (node (lf 9445602263833815416992) (lf 1044943977549987910) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1728691) (lf 12886007872)) (node (node (lf 1302683) (lf 972868784883023880) (lf 1302683) (lf 1302683)) (lf 13758980237) (lf 3383707) (lf 954848888681562140)) (node (node (lf 10994466657705893576714) (lf 8560009907512451268628) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 8120901719) (lf 3391829) (lf 109962706092076))))))
set_option maxRecDepth 524288 in
private def p20052 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e41314bd188fa06a25e7c01d01d52f361738550979716240e945958482096a150c0450b29048e150816f02452f2601c83248c930e7432441ab885206aa5a7c1810b992cee1818b2587320ce2324c55f0c71191613482a28c8702bc0d142e185c21542320c303067118fe29b84228c730934275463788ea0eda2c1c58300a107fe02b820b035e07fa318c3070a0118a62b18b3a8c4f08bc0f18573814200ac10885728b9b032408042998a6e1322148c29109fa0a620ffc22d03fd15ce02985cc8087150c2b94001808600022dfc2350b7d18962a18b248c3f12dc5a7461d806a073a2abc5430aad0d3e1a8834e80a300f402844338a8a10ca217c545085d10ae2a2842a8247015409141d38082074a035c05300d5049602a8124824f0154093406780a6019a1b5c05906d50cce021833283b301040ec41d5808207520ebc04103ad03f601f80fc80d3014c03442778a0e09da13cc50704f10f5628283d487b314141ec43d78a0a0f5a1e9c50507a509d628382748a4f140c29345558a861552151c547054510c62a28430885b151421642a98a8e0aa2153c547054d0a962a382a48a57140c29543d18a0a0f422adc5430ab51676318859c8bf718fc31345ab8c7e16aa002c629000916d631485b48ae318dc2b845f38c6e17ea2f8c5f30be117962f985e48bb717cc2ed45c38be6170a2d8c5f30b6116862f985a08c2b187c30e46118c3e1842301c61f0c0516be30f85ae8bf318942fc44f98c9213e22dbc6150b6d15d631c85748a9b19142a6463d8c861532313c63d0a9915de320854c89f3189c27c40058aee00122bac575000915c62b880048b9f141c2e74b998a8a2e622acc5430ab12d6602f8b588433017c10c437580c20dd203ec05b00f901ee02d807a83c3011c0f0420780be081a594c05f16510cee024833a80f3016c03c407780b601da080c045020104ce02e813282630174098433d80920cf259fc309167d17162b2855083ff17140ff4bc787020eca2e4c6250b9106ae23e81aa978b120c0d34bc382f211e40d2433f80920cfa5e0c17908d12efe29b8424977b11e45ddc17908cd179e05b83b285fb18542f342f585fa153c17a4bb9845202c4131459582ea027203fc59500fd2ede12082628b7f05bc02a85be976b022404d825e976702241314bb189060eda5d7c3e1084d2e36002807f171a15d25d6c0c9175701140c18100974f01140648ba6975301145d3c17502010b7616e8262843700c410d8ba5836a073a2c8c59100fd2e8e5c582d4974302c412d4b9f85020bea5cec523053d2e6e01c81ce973310fc1e0842c9727025c5c946238a06188a5cbc25105a92e5615a82ce8bbf18fc2ef4b93810a098a5c8c0b504c50886058822104b52e2e30485ec969b1534316863f0c79191e2eb85c18c4a1702294c503077e102c22085288afb15f4301462f877211ba311c50b0a4d183631f860c8c1318c431745978b2e01fa2ffc6090c3e193a2fbc63f0bfd17a6283826904ed17162e28b4d04a917762f485dc8ab3144c2ac45cf84d209d20aac0af02a9171e324864716f516fe06185808b7b0e7423245b983fe01fc5c685c68b1318a42de45838c52160a2c0c03f00fe173c07e457f8c9217722bcc6390b1115ce2bf8558800316e42df85730af216042fb80008b27164c03f4001800201422fac6290be9173603382550b1218e42e645998c5216622e7c5990c52164a198c5790b9d0006000833082ab016c0aa8b8a8b4b188c2d24b8f8c6e16e25c6c6390b21172e2bc85be8b1f095403f85cb0c6e163a5c5c02f00ed2e261f080f08aaf142c2ab8b87964614925c1c04917052e160078021039d15fe323857f0c7718ec2a6413580ba04d2592c50b16492e0e181839906752e0604c82c896df2dbc2ee41bb837614025adc2ad16b514a61e986030a5215f62be863296ff112c0c6846e96fb04840a14b7b8a1617525afcb5f0bb92de631685d38c7e174a5bbc18505922dd604d846696e7146c2b5829d0a7917a62bf85e88bab150c2ac457b8baa0b442bd85ec96e3191c5b7c6490ba12db613b8b438a9a2d0c2ea4b6b8a0614a2300c6310c01182e30586490b512da628b856096cf02dc17f4b658bb204742cfc57d0b3d2d8e1fe89a696c319243054b5f8c9218aa303c6490c0d16b62d68b5d8c6217525adc19b00de05825acc245040d186e23683b98c5e18c430d43af875e02241dc4b578ac614ea5aac50507de0ef41e84b538016007c1924219836a08641034b3386122cca5a8c86109761eba5a7cb4f135a0d144d345418ad215025a7c34f135e0d244d24b4d8c6e172a5a5c085011211825a4c567168f0aac2a84b45811202640d2434f869e0d0c4d4433980920ce25a1c6310c812d060db8500967f01241c98338967b033c1e641ab871e05e423041a7835602140d34b3b8a2e14f259cc38f076d2cde05a82ed04c52cd612084ea966701841c98374890f121c2a84b3188f61542231c38f076e0214232445f88c6026422f4b2f855e1542596c2ad0aa12cae215854d0c16192431d4b298372081a1d3c3a7075a0272593c5030a16150c25984b5096e1364592c5270aae2c8e3158b218c92191a58fc5030a1e0ffc2944b1d963a23241f888dc963b0fdc20188bc96370f141e380229633140c29484f104e92c5e21f8545078210aa292c5030a49) (ReplayFast.packedGroup 6 0x326464d85630a722dcc0d48961098e27a265accad06ca2dcc0488083035232cc04880830352258439c81950dfd32ce0248045068e32c65348109154932be1de83d0995b0d94384839f0092131c1b34a4187ca2902654c049008e25ec559cab303de2b3a652c049008e0d0c1a8897a9943078c0f28992993b07a43484c9b812a024423343658122326c04181a919320d9402380450022001c6568ca9195e327408581111276251c48c8ca101e2252c0f58ca4993b32bc64c80950122257c6508c9d0a7132be0238045021a04545178a3903da328451e4cad80922a4c6568caf15522a946508aad190612540f6868e995f01140848c8b14da07b46508a70995b2a4c0498083135a25846508c8b136207ac1318992995707a40898a0299531a341fc868a994f24fc0838922994b025404980830e120c5c13183b513212a4e023804512fe294c0848a92994302540418ca09947011c0228ca31276044c4f04ca3808e043408389208e131c24393840f0e0d1c261fc83fd0e11326604a80911931328626383b699370a741b28c9a993f0f943944c9b812a024464d8c9d8ac6119a64dc095012214f464cc51708cd325e4cd810b12810d9604a809106ca119a649cc91192624940228c9582062502649c04512b232466488109021e2792648c9f7020a28ca341c04913f227fc3788682991f251c081892c991b024404181a9055a0692341c34d0d05322e34681950cfd32262f88650990b078c4ca4c1b855e306a548c5d304ed27a638481950dd92696084810f13d119f639381950de90d961b285370cfa0a7428b8c851522322c0248047032a1c240278c7d134a26bc644897c9917025404186ed009e0edc0248047134a26bc645897c9523024404181a9012a0edc5484c8b892a320c37e4c89892a320c39b4c858122020c0d480490d1a1a0c33f819518fa257c551834d155519f61b2853708320d7c33e4a1792aa07ac4ab49f38126020c131471d83da07d454746b18db2038c35846f1808e27fc4f981ed12391b0650b892303da2822359cc3f0bd119f604880830022001c14e81a901e219f454886b30e3a065437846b3808a1acc64286c08d6701140ca86b3190b038c4f4810912592a46023895f152207b4555467d8022001c0788091010606a434686870cfe19f40ca80e313f50d9628b8b5719120d946424c89812a020c1db8c8595363212643c96b03c6262255dc1e903ca2aea642c091010606a40228a5f1332042454f4c838092011c2594c818092265c0f48ae898ff12644c64c7d812a020c1db4a9b808e011416082908bfb038c60c458381ae03340af417b82f604021d1c3a30b0617f254aca9b03d22a5263dc099011206a263cc37f18ef0c141ba4c758a3e158221bc437026931ce0418081060a00dc0114c7182a203d2637c2af02c2059406581348e5b143c396845311ad31b618c84228e5b143c27884ef18da0b14163885705661cb4394856508ae157c04e84cd099e0da40fe82a30bc61844219842b023e048422184410f1222ac45e8bfd00de05741d583e1091131b628785090a1a238435cc56509be1582332c6b90cba038c33246b981c2037c35c4c6b808e078400c809c8c17182c0a24b478ada2d1a621c4ef09e2310a634c50b0a49086626982190999304624680391821319e10184ce98cb0db41c14227855e01d41134c6386220c74011407d806601f2628c50718a131862b5853a98bf018402d838298bb113c0708c4498b7309423743a9875212224f7c44d17d526de4fb89ef027626da62cc62d0ba617a262bc27718ab176c31a8b6a98a7016c02f822698a32d0c2e74c4f8c5a31362e985ce988f018402f84d2802f016c00b800900ba311a625c40518930efc1e94c4781e2058a61ec06100ba30f2622c3bd07e60f4a621c3d3188309dc61fc5db0c0930f61e1843c9877002400c81ce98730edc1c14c3784d22db261ac08d0102097a619cc0f07a1274609e89d09863090c0dc81e0985f00cc03d41bd837a1402616c60d0c3211ba615c0b9076915c602081ad0ae102a605080a9121130a605a81770139164605a832f82f2027210ac23b042a05b60da82068187030c0b6803f0b22164c2c085750b120cbc0ec45c78b8e18aa4eac22d045e2752613c03501e1309630a863c848b017c122809c9847035c09a4c218072008a1c9c5210a010c261c98308983f111c23682658c3217dc1ec425d84ca021c12e4c1d96ba17b260dc07502c92f961598be498330ef41f683d28c9f156423786150c9d305e2b5855081eb032c09840ef81ea002c0774219848e086260ac41718190cee1ce84ea86130c2419d4c1380660dfc608c3050649303e301863c981b0f0c1f142a7856a0a9a605c3f708dd30262468039060e0c92603c5e116ba17a2602c61908d9300e2858b6a9803300413b4be988962fa2600c4f116d52f862208be097ff2e2c1684bfd833a066404e4bfb878210ca5fcc0e5028d2fde1f88bea97eb0acc1684bf38afe16a25f8c54d09da2daa5f7cb4d0a492fb613482a897d72d345b54be980aa014c0c7814497cf2e645f1860e97cb061c17c4be38c122daa5f0c3bf08612f7e02d80af01392f7600581ce85fb00cc03c42bb85fa0aea5edc42908c12f661c78466894b1294280430b861614025ebc63106490bae17982eb0aa12f561df842a97a7)) (q (ReplayFast.packedGroup 6 0x11ec14f82558a2e14e2079c09118e20254079846907be10f2054c47d04aa02a40098b470c3909560248b3105ce26544c68349132508b61c0837d06ee08dc00182dd08fa02440248047008a122c1ab80a916620b5c1738c71131626344bb899312ae24fc4c78911129e0f941c5809f0b7d02a6165824f01520aac11540a9873e02a404980450026081c32a8581045a09542c6c93912e2042c4a94255808e0114015806b0b1a0cc412a81e312fe2554085893a845b011c117822d12e916060548049008e011401d89131212242c48a890d120e27540b481e30716163a1cfc0930026082410385cb1216082c4874357846e2cc41c0823700060b740498bd30026122c25b847d073e16042fc820706ae172c2fa45f98022001c15780ea86af1ca434d86990bd2175c1fe85f906ad17d602289171212042c48345cb841a08444b34581808a264c4ab810b127d03ce0498011000e004c07982af0937081c26943658882312216ec2dd00050cce62a85e885bb00440038b88846f0d9439c4235855e1aa20ebc049008e2b746528ada818f031c1a883531625031e58783551621000e0638003009224a41b281d6818f000c0248929018e287c1a88a21008a279c23c810913f1031e0248003125201144f380c508ea043451040c5868231f2001c341012a020c0018347069a0d2c0628a290c6e289a062c00306ca0d040628c7d018d07660f4868c818f0d1c06341d7809e1a32063c0c709162812063c0471416079434640c580060d2c1a38045018a289423c89a513f50316022847508fa27ac08489fc80070d0400180010e1210944974003808e24840228919124a025401d870b123a05a4085892f08ea24b40eb8387068a02ac29b8003065a03140ec80c700a6016402a89051256246c21c8c7883b3011c4908093010608d4117892705ba248a063c1690b2e172c0ec40c5808e24840d6848b123d000e48080471242011448c88ff0076195c39782370c4a08d42c985810bea000c06280c70666126c24b87308c4b24cc47f8624846f126411b85930bea0ccc00185808e63149427c862a8e1711e423e892f068624b2312c9270c4a157c39846878afa14921b2c46b06c91a1615680ea86cb000438580010dea0d941a0809501060edc21289ac88e332144c0436586ca1a1425b86f506821a1c1a589e90a5618cc30a8471012a020c02283b7145f042453649e98d0e0d2c34286f50682000404a8083008e0edc570848b1596079434b468780021c2c37a8341012a020c0248a348d0b1a1437a8341012a020c024868713d20d545178a35876e2c3a517c001175d27a61a080010e160124000842516251a1e1a5834d0d0a1bd41a08001012a020c5d783b716291a1637a8341012a020c3428687069a0edc51347418ba609e2343c6f50682025404180490d0d1a1637a8341012a020c02486850d0f0edc50f46858dea0d041a58c7d0d0a1a1a383c091010606a2342c047141612dc000831f091628140f286970d0a14ac224861a8d0f0d2c1a08c7d008e282c2458a0503ca307c343415b82b601da37ac6f500921c1c4cb835106ca2bf2383c09101061c1c39bcc8d03520bc42a843e789ee13c41f347078e0e0d441a08001084a32ca393c049008a28dc08289f88e43142c2aa471586e21332383c0010e0e1c2e20683f50e5d1c1e02486f506ca269a37ac00106860d143a0852b0c5a17dc37a8721088e2d5439446f587420c7c38a46f1856a2dea376c4fb09fe0a6a347c62d0d07174c13a467d98b214aa1b2c34104cb0004212425b8122020c0d48c9280030d946568a9b000214dc12d809301060124023826515aa1a441318c8084cb024c0418047068e25e4348848b04c6321a12dccad000214dc54d80910106011c0228011000e06a464980dd052203c415984190da61bb44f486b7043f15ec2f441d7809224c41a289288003024454d8083035232b410f8001021204140eb841907c21a0a0ebc00103ae087c082810901222a6c04181a9195a0fac008800704b6088407886f10d0d08861de83d50bee1864110425b8022001c07886f10d190886223846e83af087c0008105021219f465683eb0e0e1c9c20c8719088e0994237400186ca087c053867d01222a6c04181a9195a02540248047008a088451e8a37145e119c0f68387092a00040eb8237046a28fc2af8a348443011c0228011000e27a4087841901e227b44f081ed1915087e33e80911536020c0d48cad0126011c0228011000e1a3c4a5893b126e27a420c80f1191624640f581e70cca24fc49c825b043e08840b2468f8cfa024454d8083035232b437a8c9912c601244ad804712aa12542598011000e1c2c34784190e3e03c436180e30de11bd633e8a9b010632b404980470022001c4f48103083203c44988921191607ac13189228cfb2a6c1b28049008e3264259867c8cff0124022894b068a250a33ec091010606a4024867f0cfa1a2c3478c8b065a32d437e467d8122020c0d4804f0dfa065433e86f50e6d1bf60248963068a256a37ac049196d19fe024867f0dea1bf40278cb7897a0cb44d44cb586a62a9a5abc51716ad324e0228c92953732b463085371536326a630c51b053a3182656cb73196e32d4656851b0d2232e429c8563193532e604880830352024c54981e9098e27a41318a98996f32d465680910106) (ReplayFast.packedGroup 6 0x24c022801300ae014c49e8907043a081a012c015004a01144a3867f00ce122c49c4067808a0054012894702de013433f8537000608dc49f8345008e24ec1f5803b005a06b40f186970ca61a2c117832d064e143c0ea85250b7618ac2ba860701820fa2012c04d002a01140b7800301ba00941a3834d14de019c052c9a51471019e022848b090a29242fc8a5b014a01140238a5103ca0244041855105d2068c2fa813700ce270a00ac0bd0029030e1dd83d0802b04940b780c300060054091816f024a11e417142dd88820efc1e841238a6e0d0404a8083020a257c23a8427063e0ec2061c015024a05bc0268003017a0d0408280c30246109423c847512bd030e0618c830a62108a061c04701860b7c24a897d05ba255216fc71f01c61b0a091c4170001030e4d782dd12c502f60818002814715545918b6a802b000c081804d068e0d04092816f002a0b8c5df86fc802b0054026812502de028c23c812481470d1c04180071212028c03d8079055e11dc2a840a3868e0d0437e8537063e108a00ac04d068e049400180bd02de00a405182df002a030c23c86fd12ba0dec02389550916254c091823712ad030e06182e3991a095e194855081870d1c37e8537063e030c1714015824a01340b782df063e005412b432985e21c1a171c0630dfa122c11b89530456255c10886a907421a7a061c053068e011c64689550dfa122c198895312ae06b411781e3042207242d98b8f0ae20ca40ea4015809a04941a382e3024a11e4092804d02de0b7c20b8015012a0d1c1c283750916254c0268347008e25540d680a3000600a4029838702de0cc421c8957129a08bc0614385863e0b7a198c22d053d048e0d6822f03c6048c03542df868218fc1a382df05c711e437e42df8682109c29b85350dfa0b4e646855084cb3094239425784ae1bd4389425787421ce2099c43902650766240855083af0f3428041d3827e04e44e64125800604140928c9f00990496001810312c205bc04880830e6e000c0b7810312c204940a7c2f105d21542092c341009a000c0818961024a26b404880830346053c23f8550829f0e1c023897f0126004c0ac814f055e245c4a8820700a600a40518987046606c4061416f800605bc0e98105020e266a0e9c16f009a01144a0834b14c105be00180dd19260d04048808308f206a454d842480ff11e412d404d80fe0994024804d0b7e0d0404a808302de2bfc1a98bb115f505be2df807f08f2013402483410b7e011403f82dd15f612dc1f5804700021bd439e816f03a60acc14841d380922ba40c38af505c61be41698b8b0a5505be1328049009a0d042df807f05ba2bec37a804703b22b52092c47d18f90136026807f800609940828049008a044c534404d8682000c13285bf0bf20094024804505ba189424581d7020a013452c8a4703a6298c0b789c1024a01fc0a680bf145505be0228049008e041452780250106019c09b8bc280cf06b4117806702472f2c2c5407f808a01240238a4f045e0d0416e8a67010600ec0038125029a048c51585a70b4a01540b7833100fe0e1412b8a6504120dfc03d41258122020c00381a3034a2d1c03b4123808a01240238a4f045e0254049803b002604dc0a68a2b00aa05bc091812514ae10a463c820714ca08241c2858f059617d20e9c0450092011c527848b148e06b4117809101060b7c0d1813703a616ec2bc80670bea2702033c21100cd18960828049008a299c1a98a6a8bf30bb44f945f58122020c38381a3090a172e0ac85508b7f000c13285bf01ba1c9a2dfc003021e09922c9c46b0de9162637a866e8b03024400881530261075e0eb804919520e7e0f28abc86ab02540418bc6813f040c4a14069827e027c034426580060124022894304ca041c4d342658092099400180451286040c23c895a86931bd439c426580920d043848265134d01ae108806a85bb120c63e426192421264499423793e608b61778bcc82d315f4295415b924a28641a38a1a81e7143c5b540a986960d1c1a68b148007000c11b82dd0152056c07980930106004400385510bf21a14130415b800608dc16e80a902d20d2c1a4822d069a01140ad8aad021229c20adc003046e0b74054816906960d24023804506aa2974529848b03d2292c2fc815b138a084433d435580060b740548169069608b41aa810915310d5600182dd015205a41a5822d15263274054434981e615420b4c003046e0b7405480f3069208dc16e80a90092011423e8cb101520d5411b847d009205a45538045009204245354169846e000c16e80a901e6122c0b4869103af093c0f48ca882d3154400880070d0a012402289f3021a2962079c0f3068e0d2c022847f08f628bc55440f382d20124086810901e505a6024804514d20d4423d8a6681e711fc55240a985ba08dc00180490152187c0b481d71352122c4b683490ada27cc079898c82d3012430f839f135a26c41c3848b12e20d24023897f035a01144a4803b0ada11fc4f98961132605a4055822f03c6074c2c486590b250e7e0228343128e0d2423f810b12bd0d5e2e38622869312242a8822d8022001c0ab80ea815308dc16e804508fa02a44a0899b02162562054c341012a020c05483b282b7020c003815a81e7078c34840a9800608dc1be8b3101e60e04001823705ba08b41bb837d0152))) (q (q (ReplayFast.packedGroup 6 0x24c23b847b0cf60cfc1b38c1094a3122c51d4a4f808a0244164829088ab0abc5fe802308aa04b4036816094932ff404e806d18dd115622a809c8e23149c311871091c714344714a47886e219251fc075044e0dc41208263010a06746374a3b855e08a4111806d176d28de1cb806109f60f2c0118093190613aa51ac1eb03ea25e24f7c50307e227ba390c8270742209221bc4370e4128be20583ff117928ae285850f11cd2816080829f0521185e244845717f90efe1df861693cf1484257455b9912156a1d4c56908360ea21d2c3ab074a02722ffc19508dd0cc6281833087d317fc1f4465993ce2e62240c50b090119362ac86590c9927e6223883092bb0fdc4ae49f396c210ba216c42d0ba127a6474844111911f763e384430fb9279e08f815e93ab0fe421f8b99032a30b24e8c4471009250e22389428b43168431049cd983a09da4e2c39d0469270e1ca84609383038c620498f82be05844c5c02f01e10dee071837a911b10241f9888c930f131c11b497596d62c8c2ad495d8a1e2f9a411c409104510b65b0842c92a3065462d45b5801a16d24a7c3a110cd253645e83f51111251e1d0888885bf038c62082de84cb0e841324945922610f24a1c43f118524f600e802107991aa607186a8926f022423346878a1e1a1c5aa48b1889a22c249ac91b0066058a499c449114d24ae20585a4924f143c5fb48a5832a0b5237ac6f51149246e0af8163015e01ea460c00d00420c92452c8a5089210fc45148a5914a110c460491789de1b0a43ec87d0892221a46cc8d90bb609d427a84f117d5233630286030bb618cc58c488b919a103444548cb84a20b3a44bc05b00c202040478c388b6b007407843558b6a0d542088015117d16d646585b5112d232e45c88cb07f6221a258c3390961194e21f8652912f225c1f788de922b040414846538ca62e62489c39508cd241e48387a2921b05dc0af49098f4612fc4124907897620f21a4c503069124161ff841311192406001870c91ff141c5b648fb82be058c05781a891b318d45f848af863e22ba132c40f04c92246260853e90d3066c17d4783838a09d23a0c1dd0e7b12cc257873787360ce2398c3f700d11cbe5a081ce8e4f061c0af422187da088205fc0bf0a55050e0c681428e1713ec385471f8a062faa38ec3a108d91c4e285850f11b11c46286850f11c51c2e0ee84b48e13140c5f7470796d6070405f46fd8a36140230dc61b18d11a7e127869e8df3038c33f46f58882113422388ac8b4b038c2d2468b8a86142c3454265832a09922cec5ed0b3a0472061c0c30a011b0e2828c328d6f141431e860303a51aa662081d28d3f061c16a469b880603942d246998d2e1a643b984490f051a66225845111491a5e2268447089e1de2347c86908a21da2346c4030b4b310c2d243d78bb2176c301854d09e60f5a345c50717d51a1628c84b48cff02fc5b5467b80c22c6c1f1830501ce008a337c061060a008a1dcc46f0772149232cc50b17c5195e1558c168cab000c38843318a1e0cc2329c60d180918fe08f8bec8c6f007c00780f08c4b15a42a8461f97462daa294c0e30a51185e1de88d68bfb2dbc32245f98a8e141c61b45f5856a188c5af86448be717a45bc86228b7f147c1494437886e19322ddc4030b6b101c44a45b396e2156a2d3c3f1106916965b585938c5a0d3e2e985f7069d163e05b83b68b171a3c29543a38a860e8a2c4cc0f07ad161e29b8958817f1d0431640a9815202fa2c0cc1d05a915e65b086168aeb09641154571812e06a22aacbed16de173a240c5c716d511960498022886f182431143d38f26039446843a38bf618b4311439f8a8617ec3168c688717000c35b43858476098a1bdc3d906d730fc13c43558802100c1f68890869f0f4c27b827686932d34295433187ee2faa194c0a707450c0638e8a9480d700ac03542e3888e17f216fc4411895095e11f8c28805b05fc016413382fe04ca0bdc241166d0346068817a84ab111c60c41598ace056205ec17f017908de2b18254846b158c5b4422f84862ca210ec05500ae2fb20eac39d048e02720e9c0e3188905be20b853c82cf144c2aa4159858231d2092c37509a5048e27f829681eb1104227844d0eed031e0e989d114f1031628a850f0a2623ea060c521095902a6054861e817f02a44d7834f136102a605480c6817b036421b40a582fe03d203bc44516f901a62858b870aa9013655981e9073d00b61ca843908c900961b784cc802b0fcc1fc83ff1195000e02283410006013400a8025005a0d2c1a38a6d18fa01140128015009a000c016834b068e29b423e803b821e28ea016c04512920d0c4a380c5008a252423e8029822224da012c045002a05bc0268025005200b401d8257126d00ee1a0809501060edc1a3804504ae28e2016c003021e00540228025018a0d244a34029804a32340228015009a000c1a08095010601dc49b802d128e0ec41aa837706fa241c4a2802907160c0403485870be60daa016c015008a011c49d816f009a000c1c3867f0b2602ac2458939005a06b411b893f045e02944838581007624d415781390cdd02962c98003027e084411a858880ef323402280dd068e0314052402588ea0092033c58b0b6a072201dc0670106011401d80070b0201ec03b893506fe056405f8945126e0c040b38b8c80cf) (ReplayFast.packedGroup 6 0x26fa106c9bb041a291219fc33f0eb2038c3ab433f81be03843f840a1873602842548021067d226651a889886030c0450b89628d83259c04e44fd82f206a20f9c6c103e624c40f48a0c8463035c09841f389fa07ac49041e78462079c48889650462079c488896883cf08c40f881f303ce25da4b2c1eb12c904ee28789ee818f031c09d44fd83da07d450444ad89fa12b24e6c269139926ae1318c52930b023c0458c3d082e1182488c1ed03ea07cc55748978632225a24ac4951355191e32385ce921f016c02f890b921e2614485820b12212616106820f12d1259e047808b08cd243e487896704222612257c51d095d27f6131822493e3292c21e4079845202c403c455b856a156c56649cf9862133a4e4c54b07a10e061c082fc9373148414d497389be133a2c8c2c702010606149829703022a6c0804573814a10f2257c4df095911c64b7834b158d0fb61ce859087d3147426f84ae846308c42388972846308c40f481e5158108c655b81ef15a504fe16682310ae501ae1de85130ab20fb41f44067827e019c035413f827e01aa450c4fb114104f62b484170a7104ee4dc89f1027627f2035c9cf02722722033c13d14e900ae015821100ce01aa530ca61192d29765ef8115021229725efcbe3127d09565ef811504a92f8e085899297bf25c4085893894c304540848a60850f078414381ba97bb29440754bd3855a05820dec1bd040d2de61fd850f097e14945bc8782979b289c1a38a229233042c48c4bbf837a2d62589c08501320eca548c41716e5292e0bf8130862f0c5c5898922938f015c02a89c693c70abc31247398ad21222394c4c109191c5e47d817502bd11b61208bb316690a661b1829887130e24236470386e210f22d6c0e3152101de2d680768dd707740e7464d87ee193236cc0dd07c5155e26c85568dab0afc17a46d3807219ba367c569083614e232ac3f1171e300a1c5c05f0486027218bc10f0212278a169cbbf0bd50006000872884ab0424525403b8bd230fc12a40018122000439c82d3010606a45ee80450022001c1fc803b13d603c418b831b07150c5e1fc86cf0e061bac32a81950bd20c5c2ec87170c2a112423746cf87f2000c58f8bcd0c66185436786d3032a0c5c36a846e85a7326c5ef80010d8a1ce400182d30da61bac58f862d0bee0b8c18d86d885a7159c39c8bd305a6195418d872285a71ce41fc8045179a0b4c01d4bdf80022f762108425863610925e9c44713812f36287833297970044003841901e11a36223868c978f32245664bbf8bbe0a9236ac4490da92e660908b98854b09a41524bb7812200442a882ad02612ec622783d8975f04140818962974711346574b8f8c5a2e262fb8cae814312a4533406b814201aa5c3c54310b52df60f28caa8b0316042f44b7b888615da4e0c1d304d22702076c03716a603b25b8cb5314ad2dbe0848a6889d31474274856096db03942f44b55889a2d525b4c03706492d7e03b85ad0bd12d361348b3781be315a2c8c2410b2127364e68acc9663063c225846e965328744cd810514c1171e2e38c688aeb01b42ba49dd899e08bc25a462795da2b144ee862715ad2c8e11d825e963309a415a857a962b19bc21e4465811a1192589c10f020624fa253c4a70a0121f643e8447089a2202587c52109650cc6224833095f3072c2464571810e15c257ac1730269238e0b281610196309a062c0c511c516ce15a85b30b9d0a26144850095cb32444ac8c9512492aee1348af49573071455d481b8a8e206a42dc5450a8e216a4ecc54f02c9275e22387d093a7274c57289d9041e2afa4e9c9d3041608444eb49d393a6083455c4af5856a0a923d3c7a7089a1ea211dc23b0482133a577c23b040d29b6246803914d906de0db8b9a95d300745ee439f8a060e7a4f5c03b13fa24bc08489ea80772b9c01d894895cf040c0828960861b0c341ba457b8af609d256cc99b15da07a456b4ad584920782094c12902be05d406d4acd856a0b4255dc8cb183a173a559c37309992ac627d873c955b1484535850092f306545cb4265889209924b5c97912d62aec5584905882224120fbc1c503ed2aa60e285ce95370a5c54ac0d50a011f863e882dd0fc12a4e0438085059129e65768ac504162b9a537c34506a6265a536c4d3174a1232535c26f14d5293e0238093149d29665af852a92f325e452c445588aa133a535c27100450ec61c783b094cf092c0f049758a1625d2051c50b014528de51b88fa94cb2b5c56281e5133525e60f781e312f122664ce8aef03d22b62445cb1b0046039c1f144018802226444548f790aa173c41948d580ea0e0a450c4ff0525100645088d5080223da44cc40708062262531caf915da0b345504a5b856a0a8a4a6c405129929665668abb1311295e01b80f094a7146c51f4a51819a033c2804a3f84e20a4a51dc177059128d651a8acd03da262251bc17902bd19ee3e0889b097622722c1c5cf056a17f223dcc4f0c451156528848d039600e4269830508aa0e5c03082af08f628dc2a8856f0cf614642718c830a02008c066858301ae058c0bc8bde8cf71154269839709d6025c233447b860a0e5c03082af06ea31e4113824104c6020c05a80231836032c0b0445589a60e5c03082af0aa228ec0e581cd147e2944182837508f614842718c8308a911ee182839709d6)) (q (ReplayFast.packedGroup 6 0xb3c0fe824f044d0a9636184ef0e3d08a61568c16841f01d41144111895e2ccc2c840d384762e82049c5471095020e57a8164808f15145954045816a0e12003c1dd13cd000e06981008003001c001829d008a083c00040458002001c20b870c800f001c348401381c60cca003c007120100464be896f03c62642003c001008e004c00386ab1412073c049808304be079c00880450d9619e40718a4d0e450116008804506361992022c0dd008e004c00381cf0126020c12f81e7096e000c2b682ad033e0bec0af89530d8a0114159811f022210543588a59054900460238013000e073c049808304be079c008865b149a03c432e4a4d8006067c2b6841514070d84244465d8006067c156856d176e057a32dc013000e073c008865b01d619740e28a02808b011c4a9804514ba09544f581e319451aae3558a09968e000a355c0930106097c09b8011000e004c36281cf01d61aac06f8a028d571b140e286aa9407011c500891f03d2280a37fca0912460794501420f8006001c022894100221bfc107471988362dca386c00301060114008800701e200046498941033e2f0a37fc19f01d51aee1f98cae80ff24ec0f189388007240400186bb00fd042e4a98a5d022a042c12a81e312751aee263829e812b255c518810d153102460f28a4c8093242c4e9810d00c5000e03f80030e1a020c04a8049053e301428d83670d9e024214bc54516f5096e1fb862e83530abc03a822a81230c641da407f808a00440038091079e03c44a0807f15c9024637f8047008a00440038091035203c45728187052e1c620d4c091149e240437f81a9008a250406e8a61008e011412d86bb052f0a4458f82b317fd096e023801104b609dc133829684b7011c02285d30bd62fd2048ca4f1202096c39180910353105400040918122020c022820f128206a40d181570b892fd65fa829097970f8452b425b80061c3452786291796106c12d4c0588360002600c1ef12fd162626684d3048e06f21ebc3d704ee13d427b858897f306cc2464bf78a9e057a4e5c05300b2272a186c435072a0c325f8c81104a221ea5f7c251101d1dd63ba846097d7159427449278a021df61e583c9004512ae19a84ab00451dd623485650ac11dce3b9877d0eea03d44934be782f212225f1c813110d2f7e1ef8b3c97a3237c4318879107e2b0447e4bb18a3e14025c6c3e101dd2e2e10284ce81b70f2c06d41d580be075259cc08501320eda594cbab0535029605e80a507c52c561578792872f0e5c63b42d3823e0b4a417c48d10470c6426441af835e082a410c821104620ba40bc5450a8e205a410c40f080a2082573c4c3091917fe30c85fe8237153c26f8c750236133a169c2d305a12b4e1cb8374947b016c112481389c61332216caf918c50926090842d0bd1048e4dd82490245038606f80e1102501de2f4818b00ed17b616885eb0bda174c3048c008d671acc1b249ff93fe2ebc51e4ac791a6111c47a4ac18316273255bc27118c5285e50b8c029563214c3b280e510312abe09c8acc9537143c4474869855a21a254ac17917a115d61568574951f113c5fc4a8b88d61c4a2cac0b90b290e2e023838a818b148c06249c780a6271a1c0c0b30701249e2828926951309c454d48d98a0e23621ebc50507ad29d61e48ab09387041c57340c58a16031234dc26f072513ee227869a887302bc17e42e58872270a16cc2d905ca1542091c4fb024518be31780f294ab2ce41c7808508cd290e0ee81be946b32242ea4a33882e0f8a1d1c4170202032406a83e281f7140c1d140f981f603e45c64a1797162b324dec2c518e919562268654929b130463048b981ca2ec2098c4ff04de04c458a488d88b6117404e459189be133214bc51f0526164414b488789a6133412384ea910b104c1ff840b110916e64a6888d110e0ff445c420b80ae16e2031c063041626f2506c0b50351150614a829704921fc2151c4170a81046e15982a2807b00fc01e811a89030ad42404769989e300a38ec3f701e515e615a855887db112438e430b81be038c3b442f78ace0be417b821187da1582031c0630416290c1088a54806b0c2c19c402f82c200bc0af4031806a00c40b14069896a12cc26c84b700d111be2378579085527be2698229072e31e2012c021040e091c012495588061c224a9c95312aa255c0f28a8e92ab07bc0f1895492a72a2c4a981e915110a8e0fe82a2917f0abc0af4713917e1c4a4f2c4ed069122fe39688e8905b20b407080e30ebd20b63c280df10611d763ae878101be20b23aec0e101c61d7200ac015117e102c20888b8865f01841ca832e91bf1e4c06f883e917f005446f8015080a22fa4efca5f143604144cc49c382fe270a4dfc2ad02c9250659489bf13ca044c4a049bf821a041c49249bb89f613fc14a49b794ce133a0d6c0470359083e530820e92d30614233496586e2134a4acc083016e1b4c1c1491181de2b9217dc2ad05f516de275839709a516161b684cc83930dfc61741ad8366029a028c1e5035a009c02881c90b6e16123f8c1bb03c112ae06b80d9095515762ae8500895712ac280470b84de1c2c1c9428984e2035414440d381a62a52053c6311841014605380508eaf232c60e878280cf019c4db439b8fa20ad43d4420f954225640868a32841b0434089811513bd082e106820f0416) (q (ReplayFast.packedGroup 6 0xd52255c57318190fa65378999069a2bea19bc1c50f810a9611e82a485c30b7441b428f889e11343bd423d89e60f42063c0a10636031a088c3150cdd031e063851f01420cdc62384b70dd5036e26784d309ca0dd2053cc3104790286063851f0a4612dc17080a10582029c08880db066e114c2318af915aa1d4c0eac29f1511036e05380c701420b04170852301b60752145cab104f1075628f8c47170a073c33281b3053e0602088c1d50972031c05080a705c2036e25b8af90a3e311c2c884af07d21aac59f84ab051e0a2c528831901b6044225cc0c7163a029c17081c10a3e073c5a083bb0d16241c25c88cd07a21ae63e784bb119d1a2e17080a7039e06cc06384b707d10d9e079883481430b84063851f0a46311c25b80a1066e00e41b3856508a615842318af90d82299c345829288c72ba45c281cf079a2d021b3c0a103a906de28f8b288143031c28f86b90141029e01c82e081430b84063851f0a46311c25b80390d76028414f81b715f20d9c1c980a706f3035414a43678a46108458e829f05c2070462384b704e21b0433286ab1212118c1d783031602236458180a906f2220a0dbc1cf036e077414940a1896e311c28f856712de05643a08af905560bdc3b487530d820a244dc80a106cd1da65eb827d0f7d1d0657481cf036e1c1e0ee8b288d77147c62384b706321efc18981dd0d22073c01180d513761a2e5a4829e86cf108446383668b7b071440245b790322104485881e896715b459644a5894a24cc46444a5888e22c2063c0c70c6e031c62384b706360c543a089e6887716dc267417785ba1f4c3e2844d0d75031e06384bf087612dc24681c102ee234c45e83ff0ed2214a0bbca2b096e102c0718176887720944188841106a0c6432a882682ef1c1c24640c7818e1ef406282e103821f3c3d1833706322dac31685d30bee09d427b89c90f7a10ea063c2e10b7a00e462383110cca12dc063852302ee0a7c5a383110072148457481cf17f2001c25984a5079a121621a8a6c8347294406a894082ef0b842de8039188e1a2c30b81cf0f86311c18886650a42031c3488a5101aa0a544a08177090a15445a382af1526068a3e1c311188e14843488a5101aa2b92345cc47062200e43328521096e2fe40c045bd85c21a2c0e085bc819f033c52b47bd8f9e0fc43ec474b8f8611443a64749889a1d2a21dc43b0f451a2e3de84070f9d10ee3e487ed0f9e113434540c7818e0cdc18d80c703ab1f2c21d81d48c6f0c6c19b41d58fc61e8c0ea87ce8b7b1e8c3f687690f5d07560ea87d8847b078411e82228b4b14343f444b986b212ec467844711e110ee25d883d119e169447843598fc6111c3e74337866e1f0425d889a866f12fc25c87e6818f16f418d83590b7a311c18e83110cca12dc31b8521018e2be43e340c78a422c742918421188e0c74188866503020a7c25b848d06ce0cdc348831914da2ba41ba843b14ae08b416b89b9020205d4042802f185e031c3a4882d03e518de2de8521063a311c188866503ba1f1a2decc47096e16f457c8637071b0c541c64637896e1484291841d10fa18dc1818631096609f4146894090fb12dc2de848d039a2be42908c470cca1f1e365845e8e8307741c646eb86460c543a08a4c8b7b148425b82e1170a1cf40ee8b9a85c312dc24642d785ae0b82231c87d097e0ed63e387ce871b0c8c52643598a42311c25b838d0dd62be424681cd08c60c641ac86c1076a030436580850b79118e25b848d039a2be42908c47075e0c4c33286cb08c5231e1da80b718562e7c463438d871a0e4406048c798562d9c1da46eb918e148425b848d06b20c7437584b2918f12dc1d7837d14d91f561a6834512591f3661889b68ea7311c30b47498e9e1d4c3a681d50e911f2e3ea87cb07ee1f323eac40307e2236c25d87d4917707845338c668f9b231c25d87cc8f9722ec25d87ca90ab151c42a4a8d87b61402535c99b143a043c550430f861e19ba530c9bb0fe100be0cb82ad025600bc03d8bd285f3065c17c4573878615ca3e3c447089a1f1a52cc4430f0124de0428936949f0f0c28048299052112441d4a4d870a1a42524c0bd0a010b16162809c945b119c0bf843c9413297c084899893cf14843dfc73d06062c3a3dec7bf07e21ef24bac03707c50e9e0c2809c83430e9c0d0809c92df0e740ac4249888a09224a9c5cf124f30745ca490d83ba2c3a2d2c4470b49242e15a897492030afc04e40a387ee028a446c6650a01058603a81608027102c009488b8be21a7a3bec4e109c60272305c60b0861018e031810d12151c8e1ff888e8e3f000c1484717893e06022c6c0890132068a12ac2550b1a2a340868a2c8107020c0b1470d858a2faa34fcc1b0d3e06a2107c2af041d1b4e5dc82228afb034438b417d82fa24320eac2e30afa1c720d0c1a10911000600081d48d97000449344ab800212aa362c0010ef908460008210885b000421646c180022ada098c00102611ac6000888c85ef000417b432f80020cba053c001014d1aae00086d28d230004556467980021b02337c00111150e9600083a48ccb0004535465d8002292232dc0010cdd185e0008c62848b000412242578002095a277c00117f90276000809c874f00041d340238002008a1c2c0011635074e1b581d2866700042b28616843f062c06f821e859f) (ReplayFast.packedGroup 6 0x1a65a9800f188e1234291842714ae01a415584c90a4204cc2ba8551045a0bc4115815f00e6304c5eb84cd04fa1df446d812b076a18ba099c48d0a4601a426485210556003c21380c7045a08ac29582fd006618b40428bd70bee04c413e88db14b101a65a98a5711821d342908069055a15441788165185e00cc04383250cb60c1c0de4069845a1d34291800f018e1a642b9879713ca1c22007c48d001e0c8c62383150636148c03481a0801f28bc007848d0a4604cc0d0c323188e0c543328b4706361324290871713d904ce0078323062a0c6c623848d0a4601a626482d70cca1484526801d0e0d019e155822b08720bfa007cb470ada311c246806702b225bc22c8453001e139c1b181a080cf0b9c259856d091a031c152806706c61e8417588b480cf12cc06382a505ce01f4246852301da13244608b530a4224244ee84e3093e081c4b584d3120e04cc03480670f290ba6160851f05ed0b9e259856d091a031c29189ff05ce0ba43d084c90f3a29b415247a186c6280a3cec48d099215ce2908a3089c3148c246849b15ce031c490809b087608bc2b9449b899223044fe84e109c631dc24d4573952a15ca3b9c7a10ee61e72556c567165923163f184490f910b8631685f705c11f163e287970c5a17dc3048503118904461918110852f164c41b8297104d2a86429875b195e215a3bbc593104e1ddc4184a9990b20b744294a95899224841b18bb511b50b8617088308b271fcc26b882681cb039462185930a4913ce279834894db115c2c8845318ed22d6562899b03de2bb23d9c0fb0692151c3d9423184622512391c4130e451f466578a6c8abb0dc438a8965040a008c362843d01ae15721bac2051716134c27083748f3f2b1456b8b0300a2266a3a6c8b509190a96295862d0bee1e5c15245738a5618b42fb85730f9e0b7445c879e8ae71d4416e874c854b15cc15287d094db29b44554a7187a227c41cf88d294df0d8c20e423d847a17ea536c9f109ae201a007c8c116a627f4273800f040e196a531c48d0a4627a2369cc3103b61b4a443c20508a9127624e8b33099901b603680730efa221a52cc1770f9d28c624684231212236c24f89dc945712341b1825d11b628a661887cd0f6b076c21d45578aae133a1cdc39b0f6927fe2b6855093fb133c2668207013631da274c4e90ff127d649e82069237147c48d49d1840a1ef24d5c9d110151c9e39387ea8faf151c429408d8a1e14343eb4081810202344d5405b80be016c040808d13f9257616382c492370b1c07f829a8fbb01344bd81e313191c9e5f788788c5f1f8c3ee87d9023e1c9c31747dd8fbe1f644ae87e2806300c448d44e589ce139404e47c58f8a1f724f8c8a709ae2012274c4d7109d0b0e2b382c309d127be0fe836909a527b626689dd06362cfa3cbc79709ae1f224f4c31b09911f1621f84490f891c2629287090c5a151c27985f707a21ea214cc29911b5279e1b882188c6318c440743a5874a0e0a4e5c96914c527264aa809b124126e626984cd09ce05b24dbc51f17560a524d2c0db060a134a4c1c4170c5125f64d28c8e92af081c5ac80970136139c3ba400f801e003427384e5040e0492318c4d711650c5e18b89f512ae041451841d78c62075a443c4cf00be2acc0114803873a221a3acc759089e11144014431824210c23adc84f089a214a3acc75908821d6a4b0c85d088e214a4a1c94313d124c65e68930918b15dc15288c489270c4c01141098212124c49847878882113c3c34813902605b426949599236020c03d808502690dbe63d8bbc804b00941b7494b810e022427548c58a861514462407980f2088a29ec5690a7922b622588ac803f007c4a54955840e10ea4a5c37313e10dbe1b784d285e70bcc5e9467b8cf62c1a3a5ca290e9626c2499caab068e2a9a084c9ff021e04244f6492198ee221a48fc91f03c62482485c7e307421f22249cbaf12951246249897b0922260a32dc65b09a5242659f849d0999241e05a8b22848f091c10348db91b632844b881e9157d236e5688c01156912564b88acb068e2b22249c4930929236646c897d068625ea46cc34b06a22b6a463c97f15ba0d1c5704807995e201a0d2c087012e06923e8c39f0fa10fa61f488c6919b0c7c1d748c7933a2c141a38afe916f0e8445948a983ba060243fc5c103f516862d0811c8b0f258c2c389608f971f2c3c5c449088611443c547cb8a9621fc37587cb088a22b2321cbe70c851de622284430ef1220655d8aaf0bd103d62a580f490ff21fc20683fb115121fe43f83f7110122d629184c89163113445a48a381be09e40f7811c90fb062c1ef47e984a2201a022c1a9008a083a3e9c4c9160d1f2e22583488eef113415246eb8dd61dda1efc76d032a1e3a067c3df019d1f1e1838bde8f8702dc54a40f980aa272a01fc03f01f11ef64f784ce8ef701bc4ac413184e204c2237c43f08dd1dce22389548ed3151c628440b88160ffc428476789de057a3a7c5010c620f7c5b4474b820a29c23a4c77f088a22da3a0c421160d00be042802e8d8332bc3a740f581ea1b04228844511451bae21f87788d83152407a8a590ee51aee1ff88348d571f8c1fb87d88d1f1a3c3c2844b11911a3e223844f0f1d1a2e41c840310610a3e14788a708a21e12337c68f089e11343b345738e96113c3a444b98a46))))) (q (q (q (ReplayFast.packedGroup 6 0x5a407640518a5618b42fb84f314e1009e3a6831b014e148c0078027018e023405882af0e9a014414f874081631d3418d8027163a031c295862d0bee009c07684a50a060d2405887d6814f009c58e405184120d041b18361053e2b144cd8b0300a22b5c36980a6804f02340078523091a009c264851f188e12341b1836106220c7414f8453066619940c082431349009e246852313d2009a062c38f0911009e517808d01ea009c23f8b2e804f12340078523018e14ac316846b018a009c3a640f58a460234246800f0262082444380f506820d8c1b0829f11761e7a07acb5314ae03d2098c00f011a123429180c70a5618b423580c5004e23045a9842312aa295c043809b185e0ecc4ec8488818b03144f8892b0b25009e1a0836306c20d7414f8a2b15fa2b14581899b070e009c194844d0f9d03d615781651826200c26640c58a0603141cf88550bf503b62a587d113e10236531808c818b140c058862d0a4a13b448b40b18bee08f2046c0c5011a02c445e80ed07ee0fec4648c470a3e114c4d28889040a0c4418e86170cca1f3428080d501d20a6a076c0c5117a143c3c28831169a214a062c0b1018e148c062869708a603d2062c0c507e204c431685270a1a2382062c52b0c5a174c2fb8caf01d902c605880c5018e003c29386350be218b42ef85d311a621b43c288311102214a058c0b1018e0fc406285270c5a04c62e980ed906a215c5b68788816302c400780c5018e149c31685f70bbe234c4368aa10f0a20c450b8abb027217ca058c0c5018e003c293862d0bee02c41478cae816302c4473828f090203b2058c66f016104a652d82b503fa155a076c76301ca2052058c81d01ca1daa046c00f0a46123404681a701de1d341b1829f002a29aa046cc470e9a0c7418886650162023428f850101d30c3432484cc8163148c3a6800f053e311c18e83110cca023428f845900060a52046c74d145e0232056c09b1701023600780c714560a9203ec04d0fba25b203cca57137d002e00580e9010501a645888d280cf09bc5214033970602a2017ca3f17560a42007c00f005e0c6c482802f062a311c1918665063600cc0338521149a1d3c00e837503ba01e403482d9045a0a4a03cc2ad12b101a62468067001e00bc18d8315188e0c8c4848a4d0e16137c0198b870d220f6c0ee8375018e1f2c46d87970f65019e531802e806700bc18a8c47064619941e1839314c500be0078b1d188e00cc573831d0622199401782ab00ce15d4034807d13a2185c3e6807902b2246c272407980d200bc1558033091a2b9c033807d188e27443e6861706c6031c062852500f218b417085f714ca0a2417689eb01ba19f454c407d84760aac6238551169210ec10282170c2e04b41794069805e019c1558033063a311c1888665091a2b9c1b1800f018e088c1028c310c2e236c034808d00f3149431685f714b101a61da82ab188e1b14365812d169214244a28525025218b406e85f707b21f3a033c02f055600cc18e848d15ce0d8c00780c700f230c45a480c500ce236c1168a6480cf149431685f70d321e8c3e788b90d8100be017848d00662ed403482ad15ce0d8c00780c70aa208b42b380c5166a02b44e78a64805f00cc034831115ce003c01780670ace0b040ac80db05f621a40bc800080cf1bd424680c70a46248404d843b18622a543cb80ad073e1692017c069055a00cc2468ae706c6003c62380c70aa200bc2b380c500fa019c056c3b5026101f618e86170d8a04b44a2406980660c741888ae7001e01f4034823b120e097c04280ef1696311c33280ad003a040457240ad815a1b2a034c07d00660c7462383110cca2b9c058813305b603b40a6801d00d2147c0eb4069891a00cc573831d188e0c44332807d026602c416d80ed029a0d8c034414d8f9a16fc4e4413380fa00cc2468363001e03b42a88567029903b6007869900660c7462383110cca12345738363018e03b400e87cd0d96236c28481318f2e1c22076c033063a0c44623807d0cca123457383630c2e01a416089b6816301f4246803315ce0d8c17a82bd058201a44aa407d845a01f2056c51f12a901f603e8033063a311c188866509c2147c0ac80db0a02139c4fa407d829e311c01980ad0c2e01f4246836115ce0d8c05d806902b2139c3584069818e01a2056cc4706220c743328ae7091a031c00e87cd0d960a6428f82a480d30a94033c8db045e1ed2019cc47091a148c4608b5300d202b415584c90066019c05887bd042e0bac5a98a5702c902c615582eb14ae263c4df812b00d9019e2ba82ab188e08ac60984cd0efa065c36a4033891a148c05684c90a4201a40078c4700660964076852314de08ec5358b4505422502019c00f055608ac03382fd0066159c0428bd70262117a056cb53118202b4099823b120e097c05889bf15de31cc2694133891a148c099849a829b031c45a87c50a5504ce2468523001e29bc05682ad091a01a429184c9005e04dc5a988c1188e0b2c52b89350266066c0a6877d099e08bc3134133855a059417a803316b2196a056c0691182003c246852301da01f43a68521075e126c056823b04be0b645778085099e25cc24f88a104620a4a056c48d14de12341658133034a081c26789d3093e0cfc56c8a15144a281c50780ad03fd04ce62386d505ea02ec5ac877d099d) (ReplayFast.packedGroup 6 0xe1c18f848d02b2238c175819b032e089c101809d06da31940d884cc870f0c8462382af070e306c0b080cb0916083c1028492870f0bac24581a882b30c646238075055e0c4c18f848d11c60bac0cd8197044e0e1c0ac838b09610b4e5b685d116c215fc5f089ef17d90b3e16980dd0bd217442e9857f0bd60b3c32242d380ea0abc60d8163030e0b4a1cdc50507ad0e3e21f863d18b618440c38658870f311c3be437995c22bcc0f489ac809b013446d4375871e0e9a19fc00d179d07b60f6833f069a0d144af433f95460d4c4ad433791b2231a147c42908bd08ce189800e80cb2fcc547401f8a322242009c01f113a031c00f889d104a212c00981c10b9e176c31a8a9b0a4d004e425801f0026227c1198867104a01943b8889d001e0cdc14782af063e1714444889509721a3429580dd111618d219bc00f04d2173c2c585db0c6a0c7c293872d09710a3e3ff8337104908ce009889f00ca2ab43b84013904a007c44e86230c5a174c00981c10b9e212a009c825003e2274285800f10960c7c009888880cb209400f889d00ca003c0e0823301be1c8c05f4065803e227418f80648467007c063889c80cb031c00f889d1112113c03241f78bfa17a2032c88501c9016e28c8232803f2094425805b112a007c44480e300c9074e223814981c610141a785fe80cb00ec447401f80b6225400f87ff03a61dc4225818d01be2d7c2f488930bb20f0c2d781430292047c03287031105074e00f87ff04d2016c44a870f03a6227c3e087830ba617ac0eb897910cd075e14e828e83a7007c3ff826900b622540fb8867053a223c2b581d30aa625343e087830ba22c842ac82b31452075a00fc05b112a007c1b0889f165e15ac19f43618ac62cba19fc86703ef0654049888e803f016c44a8771031a037c5af88930a361c3c00f4093978e15e202dc88f01262224548805a81272094071826904ee176430185d10afe024c44f856907e6270462e86b3089a1dc4449888303ee2cb443341f784d2296c0fe896481272094071845311261acc1f9888e80b7219c44785690a3604f420b84b7104a0cfc44f845308b2130444983a311362e0c1e085150126016c3b8409384d2141c3e088670e1e024c597825d0ffe09443c18a5d0bae17442e084f9025607dc0ce8497152d0cfe41287c1056a2ae410f87ff13c61dc2194c0df031a2d7a18bc1c118990c3e24a847106a20d0c4b6430d901209443ef430788ae1164386809c860307340e5802285ff146c14f41ed9266258a0f5c1ed05fe26a40f5897a85ff07d40f48ade83db2bc44c681ed159d0bf6125828704fa129a17dc3df031a21f443a416d89a601b40b642f981de27da048c93d16810136048804d05f2078c3ee83e512750be64b683e51271013602681ef03d22902106c11316fa04344f0402993d6083417c89c300510be6106891912390b6e402825110d9024616d83e5148a024449f42f787f21f62085c10b11b50bd63ec82f38fd221c204dc09b17650bb6506809717210ba663d858e847f08fc11a42e78686264216dc7dd15790b6618b810903e60c040fa81eb020624ea16bc9fb12be041451c42c98a3614f20d8c39109d5010602081b08467130429d41b1836208cc10542c595aa299c11a42bf898e31820c0c3230709048e09181808557147c11e42a586f21402150c51b0ad214ea0b7c51b02dd0a6621a8460851f0ab417442738786097a076c0c70b8e03b44b282b3045e2282137c4d90e29097e01c872e803f293c00f825986461992124c1e1127a1fc2121c3130642199211ec32307b608ee18a888c846319442ac422d91e6111c468416f8ad205ba115c4df13b9010e289854318b62f94021422393f220e210bc875088e21b2075c4ff04de09c44ba83e3061e03aa103c51b14c20a420ffc01d04de26da0ebca531229074e15682bf05f106f647984491165069647988b7113903b638a89650e0624dc0bf8000814f1e2c07680a7115906864eb87e480e720ec2238832801701cc005408f811e0ce20c0c2c9137505de02f8a3c82d3153c47d4165840a083a0acc77d0b09053e064898e829b0dc425541338ebe113c4184131826210fc222878e826323a4225878c8257159422c84e518ea115c162412983fa296a07ac0e303a5007e1e1801e81db1e2c37540b184e2246a053c43f0ef10236222860a80db026c5f1405b81be0922028c40d07d9009e2038686801f003c013805100b6148c0368323062a1994290829f11520e32036c027001e148c0368ae716a629b42c8830516d2107414f835514d62ea44a0406d804e2b9c442800f0a46009c0288ae716a6123429080c70a5618b42fb829f14ae01b424e808d055e115404184231826085c26688b5093e1f840bb839b164d01b6013805115ce2d4c52b88c1001e016c291808d055e11542a882030ade01b404c812b0ecd01b6157806d02ca2e44115408d804e2b9c2918423004e148c007829f15ce2d4c52b882d1439014601380510a46003c14f8521188e0e3413788a880a3009c573802700a2148c0078a6d084e0ebc1aa825d053e2c0c45a890b0f8101460138ae7110a003c0138ae70a46031c295862d0ba617dc246808d00a214845b8829f014e177c12e88c1084624245188ac5143a27743d187a704e6138c094820714f21e6a053c75b0f761ddc55487fc811b)) (q (ReplayFast.packedGroup 6 0x65404940438ad60ab414e835900850d9614987e3062e1fac3d783290eaa0d5c1aa88c50f46151c28386950ac60d644a881d70f750d66597879686531e8c14983290fc50d5e1ab801306360baa1abc2930fc60fd43ec431786aa1ebc1ab87a3018e14ac3168317001d0d5e14986aa86ab0c7c175c293002e0bac3e7400b855e002a0cdc0b703350bde2208bd485df009c41f429797a21e4a149c7a3020a1d5417787bb0333037c17b41058f5e066430285db020a1f3c14b85e90f45066614987eb033204143e782c90fb20ef41f583d5052f038c3d14105820a1fac149c7d905de1eec14987ed07fe12043d742938d2a15941498355052e1f3c20a8489075a04aa14bc19906aa0a5c3f587a30e5a114c29487de86ab114c3ef801306aa1fac39683570f9e11042038b6b0c5a2e243ec435786aa1fac39680130fb20fec5b5862d0ba61fac3d182e90f5d0d5622987df0332260c3e7844105d71f641ac87a2852706640ce829305d611e431442eb88f21fac00984130d2a0c1c06387d2852706740c384530fbe15940cc82ef0f761a543ec82970fd61cb458f87a30c6a14a42f882d10f9e0acc20a851f03fe0c1c0758c7514ce0a4a14bc41b0c5106660cc87cf052e1e8c1ab87eb05d61fb407182ef0f761ebc13485e9139a17442ec81870afe180c1d48a5b002607f4204896506ca1f7a175c4530fbe110417542978f4606643e783550f9211343cb82970fb10d664e087ae86af0bbc5ce435593c60bbc14f419985de0a7c082c51b063e04f426087e7082e131c00987d907fa0cb41aa819907462e0c4d38a69020a28840ab862486ab105c2b4848917062c4c4d38aa507462dba177c4b305de0c4a175c2eb0f5d0bde3aa818b05ee1ebc4e68b5f0fda114c3ef42f78fc61ebc3aa844b0bd2174c17b85fe86271d543f587a301be031c18987e3082219f43d743138fd60c4c31686230a4e1cb43f643138f46174c2f487ae8287037c225814285df1d5454887cf0f5e1e8c22782eb93821f62174c5cf03820862170c32d16c50b4e5f887ec8587120c17442978d5213d435b426f943614dc5124245931214dc4ca422d9192005c07a422791fa0ad443c422386d60f5210cc31f001d085e1bb800e81af130406b421382a21c0a101c48d08c6068601c848c824b2e145d2812481e7048416940e5889e0392028c56f165d009e028802701e61a2c170836681e703cc0d041b38a4620bc00741b1818e149a0d0c0511062169c4208051004e0b8460141338632003a013c051004e04cc4208831104e195441a413388a620d4028868b107220c40138827089a0682013c051106204cc00b88350632031c01388248267114c09981b10e2a13642db41338632209441a8051106212cc09980c7004d06c60288831080e058e18c801281e720d4028883107e203cc316845302c620da028c1b3036220e418f8827018e103429586330c2a01420fdc51f047506ce18d801283631aec18f86c9036220dc0078039018e06cc42081fb086e136455984cf036a008c101820f903e0ad440c4203968e2ba20fdc1b301ce21020d9c1b108a620da0d8c1b11082300c0fd84b3036507ee0d8884118061824214831f0a0607ec5a3829683f71d7c0d88841103e062c50b881883630c7c41384430e5a20d41e081fb0ebe003c5b5862d0c1a06c42e241fb8aca1cb4214831f0a062dac3048b2f052d06ce3158b21103e1bc440c41b1843220641b4843082c711045c44075855e01d40b1820e83530d745c141a1971e1c720cdc47d0761065e516845e82e70e840094165809e004a0b0c3530025047e2cd811c81db03245e540d9885231da03cc1c10919005e111896106b2129400b81610a96071455485d70b92250c4b281fd0426094410b4073838a18b431a85d301b1005e2528197018e005c0b08523063201e403984010a5618b42e981a1155207140b24079832e031c311862d0bbe174c28581a906321a3c15689430aa2148400b896702c2082429185490a9601e43b981730bd211ec06e81c10642090c365835500ce07f45f680ed023e057e178815e80f301e44a181a9002e05841048b850632259c19081cf0d2206cc2458a74825b0dc40b640798d1e0ab44a1855103520c64290801712ce058410481970a460c8412186cb083a0d540ee80ed05de236a00bc1a90d1e250c161845b055a117400b809d03362d6c037812d00f106a61ac89610d1e2ab4563819702c206a447884bb0c4618b42e98aa9044506a63478943155a2b1c1378197088e1ae439888bc832f08b4114868e82e71eb422387a882cb23dc223885e82c30584252416382c607f431f41619356011434741598bd217442bf8269055e083c0d481fd049e0aa42c0811f030e0582073c0c706ad036613c82510be2170c5cb810f03f5035e28c8538815309140008774808b0abc02281611836032c06c404581ae03645288159036231ec0cb804501ce0c4c157855106320df424583390a360bfc213856f06aa02a428e867a81b30c4c1908c470602059401140d786260abc03a816302e6311c0d883210aa2056406b856f0aba020c61180d9176106c662382af02b201d42e2848708aa319410184ee81af0abc03a8163188e06c406c80d70df901160ac8044832f235405b8196836305641808044832f235418c83b682b32d2403a82af188e) (q (ReplayFast.packedGroup 6 0x14c01f41a380a6165a002c0530009068662384c30a420c4418e8665072606844868b0f0ea6077c06a82a514a2068c6308b5714762b920d1c311188e0c7433285210986068448686cb15ce030458781df07261d4c06a82a514a20c641cb81a306360c7426f84d3174a10845728b471475068614c84c30a420cd42548a89188e123418d81a106021a4424282028533130c0608007066a130c18c8c47099a068434886c51665078623281e0848f190404c8100812b297404a40a988ae02a2118c2310c8909164d3853713510876477821d043f253414e82c1036908760b187df009e087441b8873043e202412e830d038a235c1fe80f51186091447484171325091641b85ff0ba608be5548858843f058c47785630fbe013c41b88d707fa21641348b2f0f1a062c06f8b6504ed087610e88c3043e23a422488ae843f058c3ef804f043a230c47785630682105c06b88d711d62e0c170421d906e058c46b83bf10b20fbc13480e304ee176430183d483ff0c3443941998b9e21620b1c8ef02c623b40098199106e23a418d88c303a60afc43941b189f6230a0b1c163106e21640ff8a8b001e07042e785db0c6a06c20ffc859106e23a400781c10b9e176c31a871d11ad078e0e0800e80eb01d42ee869e836b145c0ff82c5005d0616122899282a7038c1a7414d8686004a0a3c899008505164c089a9093226d20a1c4530029041626d8436811b025c502405380a6023403240d3838a075a046c6e70c5a177c10e802700a5019606383170a5501660e2804280af0944021405581be09e2029c0d300b2015c08280530cda19c432f866902862c5a029c10500ae0cdc02980550e661bdc5f485a90afe019202ac3370e02041439d844500aa01645f489f30b51014e02a805900a61afc35a88390d7a063c1e0808c8287184c2f2821d0cc1041602b80d3020a05140a181470cda11043334147888a113c38d41458d7e111432f4143820a015c06981430cc2111437141438e86034c02a8059043a0dac2f180dd0c2228cc1dd843301be19b2082c05701a6015402c81050c2610bc33686bf0dc6037c1b5410581a60cdc02a80530b6217941cf8143043a041432f414380aa014c330810583160512032c21d0dc5015e02b874700ca114c42e810500ca0cdc22586df0da22fa42d583f90bfd041603280d30cc101960a380570e86041403281430e7e305406e83a68287114c41c836b08a6037c41c4065820a0154029814308a620e403288c88287015c02a80530e4a050c2f185af151e1b320a1c0570741041602b810517d216a42bf821d17d216c431086bd07f22cc2082c42901a60cdc02a82e70cc61ad410e85e30b5e050a02bc33700ae1c02032c0650439015e02a8057020a051c5f485a90afe0a9c373414781a619d2082c74301a60cdc02a8053020a198c37d86d10d6a08742f185af151e1bcc60a814d01ba1bbc2288146820b1b9c15a86c701a6087c33a40d38e860cdc08280d281f3038c46440d3870e03e4069838b00aa015c0a989c7030a06d453980af0ae20cba0dac05700aa2a0402a805704ba29fc1668700830b034c1c581530abe133a0a9c3950a2e132c11a818505322efa07cc2e501a713342af838b01f2158c02a805900ae08d40a98a83150e08bc1238a7d036a172c0698a7b14ee2a140f182cd0d01054e1c580f90ac6054c2a840f98a2e03e405e8588874f0dac36643a1843a1b321cfc6d1043a1ad21c5cb2f0ac60e1e02a80570e021d1c37382a7056a1cac118c5e5046104164f186c707160e1c082805500b21a8c34e821d06d6178c06e8611182a2fec35341058dce015402b8555038a04121c5c6c701c60dac373438780aa015c35086db0aaa0714344436b980e087219bc7430dce1b1c10e82690bc22d7432b86ad0f061a4a187c49f14cd0b9e37b870508a61bea005c3c707860f141b5800b00450af615e8900841b083441c42d792fa0b5a0f2c30f066e078c0f288db05ce01f21b5c02106d50dde02f836686d708141b3c4cf15a6134a109c21310710d962a688ff0bb609a413c87b1038a1fea019c03300250d761ae8b2486c3013c1fe892e86af0fcc1fc88c884af1024009418183020f8a108c25704210d561f4801286530bfc09e4317945e0c6c39142418f0e1d22106c5e910b9041e08388db0085041e021807f862e0834120810700fd0c5e37f891f03de07a45004241841a329a11fc241047d079e0f380428427173c42e414d882e15a42a88c150786084c0a6431392d6010a175c03717b90996043812a8333106c4c3404383ae06340cc8043171a2dca0ebc199062506360c681998f5e0a4c1aa88c5008603743d1854704d206643dd85e911fe17443cb857f03ae1fb4094845483af0c5c3f583550526231402180dd0f4609a42a388ff06c21e5a0ccc7a305260d543e4804301ba1f8c18b85e90fd617645b9861507d60afc1f68012831b1eec3aa81990f45010e17587a305261f8c1aa87c9062e1fac19487df181a106400983af0742010c3aa818d01be27ec0d3829d1435010e18b87eb05d60ca43ef8c0d0832004c3ec835706aa1f243d785470f46141c14987e300861eec0ca826501261e5c1b087ec80870a4c46287a30a0e1f8c34a81d700861fb2194c3170fd61ebc19487550fb20a4c3f1835706aa23143d1850706ca1fb402187bb06b3) (ReplayFast.packedGroup 6 0x3c0e0809111de031c23d8858809701d40ac403d898e00ae28d86ce800b1e3441b80df000a058c05388730316273442c4005826223b43c6883701be024c2358713082604e40c5867f0bda187c5b58b4d166e0704316862b0c6609ac13682170b56174c303859f114600f408e81190056012c0b88141024e168c2cc800501fa0c9c1f34139814e21ca098c78d043a024c09c815b014e04cc25b81310316154c0c7804f0b0e16345e0418f906e04c40c580df139a1eaa0adc3fd11ad04c6053815b02620ff44374131814e04c43db804f13360bfc175415b906e037c09880a710de0d843db4139808603bc41b80df0262013c4978409118504c605381310f1a062c43941318262013c0214131814e024c20b80ef106e067c09885310a6e0fac1a0811d0b36174c13b8267123a16345e2803501c904c64fb858d178a0d04320815a8127029c474887302621e340c7809311da096c46b409390b2029c439878d031e087404988d6814f20dc05381cb11da019431685d301cf202411781d6814f2d1c47481cb11da031c04888ef086e039c11c80a7041211ac03286330c2a18b42ef850b106e21643c6873511ae04c413485f308f60ae41fb861b07720e2409c80ab035e0aa2053c46b039623b4032862d0ba602440d8800f014e07040a18298836320dc18f81cb11da06c43c641cb8396087c22f41cb8e32004c5b98417053a010c077804f0eba24920cfc0df01c61e020a2c0e311a504ee0fa804280eb037403a413386520a8a095c721107104a60e680250a3e08640e583850475039649887d501c9009601280c380ca18b42e980310366070409d802680e720e4322885c804b04a4022812b004a311c03980650c5a18342e980170a3e009c06181c11372173c1b4837105ee2162061c0650c5a17dc10181330cca16ec061412b80ca18b42e98027100a036c42941298252019431685d300e6003c0e08213080617dc00b802704ea13dc1e8412980ca18b42e9852305de214c0f185ce81b72aa4021407380e6036c2b28b2e80e701940638453012204a4013812b028a01cc439414580ca031c220886d00e701cc021412b900a1104404412980ca18b406d84530a46140c09488170bf6164c623812b010e0eac6368332825304942298145025221620a2c0650c5a17dc094885710a60fc416e412980ca18b42e980db0a3e17a406e8321188e04ac012819d00de1994524815c81b7159404880db05621542092c1250c5a0192092c00f0382140c2e98275028613d42fd40db80ca18b406d852305de003c0e0819e81b7116422980910a46147c623812b010e01c41d28305006220bc12481d5060102465a480db01220514246409181b60c7c06d851f0252024419081ce81b704a428f800f024a02444ab80da824b25bc00781290646049206dcb8501b507761ce85608287164c2e784e88253159c596812908a6148c2108129105a031c0948523028603bc4818b4903da07740e08453002e0d2405f859283db07742b389e70aa10776246800f028b148c0188822825308641e180391692147c397410989220512033c0670025039650f892906a6288a070c4c70d9d034e32381f88163141c4a8409f858e02c40db406785ae04240f68353068a027c49440538696004a018c317004e019431685d30a46014c2e780d301ca00c407081dd008a019c220880480cf0394018802700ca18b402985d30b9e070407081dd002e09a42ef8321008a148435788090486114c36584b31022019c09487fc83bb00c401380650c5a174c02985cf01ca011407085f703ba201c40240538062039402287f900a6009c0eec52301a5014e01380e110a6019431685d300a500c601380650c5a174c018800f0382173c4274031804e019431685d3001e07042e780e1006217dc429885716aa004a072c0e1004e019431685d301ca003c0e0813a81cb0384018888501c2039442980e1004e019431685d3023720b42f440e580ca18b42fb822b038208cc1908027018e039412081dd01c2005c14582690bbe0a9c08d85c4854f03943ca424187a232bc1dd866b0d21077601380c701ca19dc063802701c208ac0e080e500ca18b42fb82dd05160a9c11581c1064208cc01380e10d22090c032862d0bbe0b040ee8240858308ac0e0824301c2005c0138269064200c411980650c5a177c3488b4703ba1d643b78b790ea1077629086cb0796077403381fd0c8a0acc59442a78f1a0c84121802700ca18b42e985e90a42031c365806703fa17d4185428b804e031c0728764845703840138065034318b40cfc5d30277173c14540e181c208640e5802700ca18b42e981c10b9e1ba41c640e18062009c10c852110262cfc11589dd09b2019431685d30382173c0638a4680630c6c0d082a70266130c18c802700ca18b42e981c10b9e0384205803081c3173c3fa88451086211c13a84d709ea04ea018c0650c5a174c0e080c715d209d461384f10df2070413a84f50b9e1fdc428884d09ae09e419880e111921d84156819f0062034408441a1804e019431685d3026607042e783190bee0c6c18b81a10dc21b745d186d683430c5c26183110266072c0e6831b03421a4421686c5167a0a240638523053e1d2c5a38420854f0b2c5ce81a08533019431680c70a0617ec07d885a839b0734101c321001d014e0718278807f)))) (q (q (ReplayFast.packedGroup 6 0x22920f2c125018e009c02181c503c907fe16f804e80ef2d1c04a82ef011a01ec05f8127015201da0b8c0250d361484191858902e229320f6c51f111907a6071804e83cf110c048406180c20012062c0c5031d064e0c9865282db05b40b8800482cf059c04041e58ed201ea0f1c44d04ae0f620ebc4b303ae20b20ecc1d915462aac0d2895e83b307640d781b112c507664ad8161154d075e2598a910151075601286d8839f0c6c46641cd804a0f8a099ca910265072e0d18042837b06bc58241b582f22f6a009c327002506ce195801283630d1400941af868e004a0d2c34d0025068e25e801283430d44009419f87fa004a0ccc32d0025064e1fa8012831f10a4234418d88520f32002c43d000905ee1b8800482ef10d4002417186e60012097c12f000905b61e4800482d70f2c00241638306000a0afc04909f905561e7815482b715141c7415984e20a920aac1430966005a007c507001d050e0aa831f0285055604884510119050e027844f0119050654e8537154904d622e83cc82630fac4a8412d8c961752007c00f06c904a60078226824b003c0de4119801e23e2082c00f07a503ee00781a4818f003c31840c3801e1c9a05fc00f052d02e60078b148153003c46f40a3801e1d12050c00f11c9025600788788123003c459408d801e1e4a043c00f0fdd020e00788f28103003c47e407b801e218a037c00f0f6101a600787da80cb003c3cc4055801e1e92027c00f11a100c607185f8804f003c407402587860012007c02700ca0154022800f038200c40378069004a18dc23d402580ca01540348b2f0a460094037804500622d4442786e510c2215c38886330c2a013c42e856f089204143268c0b01460b2c11c816b03260aec0d1404f80ca015402282af0062013a034c06f014201a402a8065008a003c0e0847b10a501be0328055008a003c0e080250171013e259831b1706013a034c0c7079e01540328045001e0704034892b004d0196032802500aa00c462381b3145205b403d812d06da2ba404082ad165a309c041806f04360af421d8097026a057c48a408180f60c8401881b315d200945148523174a133c21d824d011901ee01280310366070403280c701f601a6012875b004e11ec034406586460154032862d0ba6031c0128031043228a418f81c115d22e940a184cf087601d426c894b012e01ec04084b3165a084c48a841105e226fc06e8091014602fc41480868123019431685d3004e0ba442b40818a46009410c803115d228a45024025804a020428f8091043202545c28ba504e60d9a048c3230049020602a8091055e02040944055804e030c032862d0ba60f3c05480270232003c0e0805500c9046e626885282330c64018852309920c7c012848d0382010c00984bf004e00c40d0871080ab18b42e98054821720341288876809f003c00980430a460a7c209804f0232266a07dc0650c5a174c00781c10286031c09280868177174c08d88528173019431685d30b9e2192054c76505d21e1204ac31f0049002e1e183c506ee002a043c5030bf603ec40d404b8ed20704025407f8a0e18ea026c4a10a010126024804d0836105c46081310092106c20b804d16a62eac23c8087012a2e1403f4095979201fe05d848c809b01fc0268c5f04c901fe024804d18be11e422b845908a6145c04e807f00de02540ae8c23149102565288bca80ff01fc1908049082e021c229851708c6123203fc049082e11e405480ba80bf294452b404d88ea012611b804906060d72024c4590a2e000c0248b73010e0ac42e240498086017c11a8629046e116405c80870a2e025423e817b033a042c14d88db03ca0134138801300fe055452b804901d5042e11a89c5093e050204ac04300be08d431480b916e6021c22985690912165408580290f8e0bf202fc237098e0252024c05f00921a9204ac62905020a0c05c8b73010e004c12e829303ca097402682f30f8602520a0c2c503b631aa05cc48b046d021e05c82370916021a09cc1e9008503961308928817311d420d80b908ae190205cc087082e106c0098625055e03bc24580e48153145c22c8002810f145c2b480870152021405a80b9082e2cbc24680030175039641680e4817714dc48840b9810e02a405c80b50e7102a6043823f1692098a043c51702820894043845308b202a2043c1770112021404384530cba04e405d8085016e145c00182eb005104e605d8141027102ee23c814108ea02ea0a0c14102ee15a40ac807108b2115c04e815b137a092c0f3415b8a6e0c1c4ae81b482b3050420d841711821ca424682c50a6e0c4a0a0c569165e2dcc2b483810c86122209cc2370272131c00941398682115c32086290272137c11a82810d0904e61a08457044a190461881e5008504c628b89e308a6255c4d2412788a6001208cc1d909160fa2049c51b0a7501d61ce8638800b01d40028229012503f64d381a91361024e049887281cf0c5412c4093812620da06fc40f0025029e55c8042812701d40028093101208742a982cb08aa07f442c82b50462235a049c09311de082416581ff008607144a988588127154c10e8075800a01d447680650c5a174c022800f0382066441b4075901223b403280750c5a174c0c6822f106d01d603a88ed012223bc06386230c5a174c073883680eb23b441b8005008a) (ReplayFast.packedGroup 6 0x72e314800a836b1b3c00541a780c22a4a0d2ca530015064e0308a3682eb27140054171930e002a0b6c061129d05ae5ab800a82d308dc005416780c231ea0b0c06116ed056e11a800a82ab106c00541538a72002a0a5c5330015050e2b1800a827f15a4005413b8a5e002a09cc51b001504c628c800a825f145c00541298832002a093c06110d90496030886a824301843b6411f80c2098a08cc061034d04560308876822713040054111898a002a087c06104b9043603087b8820b14dc00540fb8a7e002a07cc0610ff9039e030887481b7018443d40d58a6a002a064c4170015031e03088488187131c00540bf83760782015c00b018e131c015409b80c20bea015c061144e00ac02180bf14262e4c00580610136031c01880d508cd00ae005802b0136311c28b85630186284c10882d68057002c04d80c7030600ac2338517000500ae015800a81370184513809b0191035617f86ce8187030c51340c98186284a063c00b018e289c13780c9143e014c49640c9970601840638a27125a128c5058641013604e450940c7818e030c509806101361902063c4b70431030e02180bf83ea24b203fc07f0f0902ee03f877e817301841b740a9880a0fe441540a780c221c2051c5a108e502860058031135e14dc4d64095814e2f2a018c999012a028c4ef821701422cfc5e58031014f002c2968a508143028454f80a3042e11e403080a1153e025405189df042e107c0d38c7b07ba052c0da80048147002c0508a9f02ea040406a82710df902864cc8115021e282458180ed1435025600580611332028454f8115021e28245818a1b083610640648b4f184e262c04a85cd15ee2b0c4ed813717262bac0f7813e8143002c03080a102ea26640688ba71436044c581841b034e002c03089991436044c581841b06c605a404940a19332297c0868b0306c6002c030899914be0434581841b05da2bac09d8b04812b01844cc81a701de2a7c0878a1a81230b24005408d80c2207a043c061041d01fe005806110da021c464804900fe20c2043c0870c3211ac45e835716fd021e05d883081072734429408180c20b6a03fc82d11a62b04429407b829a01f202ec061105a0172030c00b053a002c15f800b0086018403d80ef16e6107c0eb8165124901ee114800a80df066450c4069924a06bc50c406581f220e2030c00b0cae002c630851b16e610641ed804300c20c54191848b02ca14043328c35121d0186005851b0d5e039c2804031834a00c457f405d834e0bec17c405981c6054c08f405586b22062028c35910a5013e4e0885c808f002c28c84c10f7d00ee57181af15bd00c60b08afa804f002c5b981a704fe00a200ac31b075d003e005856900921ce458980c480170054018800b004e2cbc051800f0076154c22a820508ee0442018c027001e002c01d855300a1009e007803b0aa602fa005c027008e0054012804b00160c6c24681710991002e00a831b0382003c061825d0016003c14f803080970174030403182ca2622005c04b0016021c032806f00620152023c015008e0c7c06340478096079c177804b01420f042a2850700fe2c84005804702ce0da426c84cc807700ec04040318b9e17445908269056a1d5c2ac8068804f0254007c015006200540078025009e1a6c051838c801f01645a38027002a0c7c048844309ae151402c81d7001e0bba038c023065d01660278015062a0c8c147802512ce1a42027c015009e2d1c18d81190992072c5c1804b00b101b62458032809f005418d84c9091a04640e584c9170a0cf4021804f02ca26a202cc3af01f62c44027c1990141012e18f801480770054018c31f0015008e04b8b74802b0054177804f00f605544e080a0802b0bbc0118105009e050c00a839a80470054027809500620204005802305de01ec025803101020bbc0278023002a1da41778059004d00c617780950aa6013c00a807b025200ec048844d006100ee03d82cf014e009a011c0170882049a00ac0a100f6013c2a589c105dd0006190817b00da13342698205002a292c09783a500e2000200ac16d000a05ac011400b810611ac005801700f60bbc134804f0d520282005c0a105de002c054807b0016050c01d85f880170244041844900160ab41fc846b00f600ec17785070bf203740ad842503a9002e041846b00f6151c01d82ef024a141c2bb86010016013c0508015195d002e005808308d60bbc03d81250076151c13488ff01ba141c04a81310399002e041846b05de01ec092803b0a8e09a447f80dd0a0e18ec5b080a1173202340f280b902b60fac00a800b07c5020e0488083024e110c177850700f6151c01d8b430242009c17780db00f504860418565165e020c0938091088601ec177803b015217e2079c16b085a302203bc40505b900ee03d82ef024201dc0938083007603cc027412185de07a403b80f3804a0c8c0fd407780ee013c06382ef02421594597808d01e601ea090c2ef00f609a404181ff00ef031c191807700f60484046800b03f501de0508077018e0abc55685c5012a275404140778142031c18d8077010603ec0c941fb814607ea01dc03b014107765ed81dd051d06f6044808517b506c62c3895f029a256a0d2c1bd034a06c44cc41bd837a267210cc92d144e069450f421794be2c0c0868998842706844cb42038be2)) (q (ReplayFast.packedGroup 6 0x11e01b8049007205c44104037808600a4024820f002e007401c804700ca038c093803711b617fc0e0811a808f0124010803902e205942dc892e806f05c406f4029804200e4014813902c5009e0018027050600e40248119004200a2013c003003a00dc0db80210072012401340378006007409c827105120a6a010c0210272017a010c139006d0076001803902d204e4140815b061e06ec0678003027200e40b4828102b60c3c0dd81b900420074023818d02ee134a023c003027200e40b4828102b60c3c0dd804d017a06e40ba81cd008e05e4269815d06fe0362026c003007205a4140815b061e0cfc0248119050a00a201cc003020a1234001813900720f6c11e8a8d0116012c13d80468073012420f83190092107c02680390622311c0f6404d800601340828af909fe012420f835b027212bc62381ff01e6027c0748046809b0704024813904be2ba461d83bb09fe0f6c06781ad013e06dc20f810105660c640018105021e010c0f98049002e0fac16c8065030e0134071812713e202c427a857a809b164c41886c30a8e2062023c04902860772018c139188e08f2008c05700222044024880b04d2074c402831b00ae012440581d3100a081c1fc831f075e20040b28173089202842ff81f10d05004610380030422015c008880b01c2059409f819f00362014064813301ae12dc00f802f833203f200dc513056a09a42d6812c80230d64103400981c205944914003800605ac004836300210026008800300120aac024841e801300240018049112d002600d8009002207841924003800604fc017816f006200d6597882c8063000c0fd848b008604fc02d810f145225aa017c02f000605bc0fd801102aa04fc02d8b2f01de06a40348475006100be00181fb002204fc02d8095021e07ec0088155142206a400f806f0435000e0088003025200d2001c02f022601c40238002806b00d402e404781322ce43208354806b00bc023806300e200d459c8002806b04e4001809901fe00d412384b4806b004420f8139051a00d41aa83db0099000e09c800280e300440b080b902720a54138801117962b92031c04702c200bc09c80110222018c068829506b612b2031c01102c204a40178111012602e42a78139131e018c1388294808f0044023807106be05841c8813900220edc10c80b30aa205645e589d880e301c40174047805e011c038c54f00b5011e0b08073034a0a44038802f1752011c00881290222018c049407380e200bc0b081390022127c254835502b204a452b819280e305fc0b0807102721c7a038c02f03be24dc1ce867880c7153c0a78bf6805f00bc008812906c6024c2a7806301da07a402e4063802200bc1b180930a9e04a403180cf137601740be812280c701c4031846702ce2b92038c011005e04e40948a57019a1502031c02f00220d8c04b8139040a1fc40a3406180c2010a017c011083e04e41478023004a1fc40b0802e80c3065417180f500b218140f78202803f01840214011827203ec04880c3002100660b38bba8023007c00c8031002200ca00cc019075e0c7c2dc4019803e072c49b8023023e0064021806300ee072c49b839500e2272a031c1cb126e008c08f801900e6010c018828f01ce018c583807b024a030c0b6407b82f601de2688c3115b101ce0e589370046259c5ec8375030607d2031c4b7027203ea00cc0230675004600881a904262bf2008c14d035e266a006c021027200445fc873d00420cf4006401180420034089833c801b01cc006848d161e01b2006c073001a043c2458010801b01cc031800d0042007400c83010cca06fc100811f002101ce0398bf9022628a2039c14301ae072c09780630042007400c800d00e6076c14080bf02ea04d404e407380c605a424580110216047a029c05300e606840a6899e80a726845848053161901ce4d181af1615018e031800d003a01cc0788085020200a2039c00d00420064332813900e6018c042801d00ee04fc02481e5034e031414d8025017d01de18f800d004200643328139037a1d3c0e64073822601ca005c4b7036206840d7800a80e7022401083391219018e05b80af00c6003400c801d1182008409c86650a0206340bd838280c7018c044808500e6067403e407380c602245dd406382d2072c02480af016e02d40c38089010a008400c800d091607b408c83bb019e018c5ed81cc8023010c008807b11b5018e0068021003219940248017118201141c1836900e606fc142817b0856183c5ae860100c60194106406380ee11bc031880480e70da4024801703fa132c0bd815b056610ac30786130c0217c42f2807305a201dc093407d831e0cfc0e6401186f201f40298010828309f4026402b805600c4108805f006f033c01b83150a02311c332400b8282002a0d8c1b100150126024800a821708fc005403d807a002a030c0610215024e049800a81c3038400541338266002a0c2c18500150876122800a815b0184056421b80c20bd206bc0d70015086603082c2842f0184169415f801601840af421180c20bfa107c06105d9081e03082f2840b01845c9412380c2048a0b7c16f0015007e00f800a83ff0b1400541fb8542002a02dc05b001507d6103800a83d301842be41e780c216320f2c3a3001507864c2800a83af0184236413d827a002a0eac9e30015) (q (ReplayFast.packedGroup 6 0x21fa004c043001200bc00380e300060004031810f0022123c00781c104ae059401489b311b616d4533400f80060004031810f0022095c0b2802912e216d430e40098086001c00480030b7a001a004c003024e00bc28885b310a5001e02180070002044c41e4007800e004400488390092003c0178840801f002441c8049091e004c0b289b300ea003c4d14015830a075c4d9400980120234288802f032a156c40c40138002000c0618257106100460618000800f018c000c0030026000441681d50006010c0008011000e038c00a81268027000c000800701c6049c0328195001a214c03c804c8023000c003800101c60082007c0871081001e0048087000600040068007002e20e44208831080a20d403581030c9d001e0038835001a1fcc420808d0086232c2898a348013003442040078002000c09f80348003000c0038001001a010c4208831011a2064004816504ae003c0c581950ebe075441c400f8b3a2b32004c00d1082023409c81b510720d6441a4007800600040038839106202340ca82211069001e0018001011a1fcc09c810f0086015c00485b50c3a1232000c0030002049c05383bd07e6010c003801301f1001e0018001000e049c05380c71382113c0ea8120800f000c0008127000e101400b848d03820dea003c0e70003000c00080170032003c02788dc8003010c00c8007027206d412b800100221fe442b81c5077a088a008c5e90022249a000c019027206d412b8165003a001c00681d50eca000400d401d889e062c02c4001988e07543598000803717a42ec860303c6006c45540198006001c45e851310a60ad42f485d11642175200ac047100a07144a98852801f001c0e98003032a020a005c0030b72005c0b28059023a028c03f859f128e17bc01c8045114d001e001800d11a6001c006800b027e003c1de83f3002a21944e0844f165e1e5200ac0431022004e0e28222801f0034473400b91ce000c00b83f300c223d2003c00d01b5001603f8003801a0c6c0028139003a000c00381ab0009001e0318005051e0c7c0074005804a001c03181cd00160014052815100b5002e012806312ea012c09c83051119001e09c813d14aa000e09c80070032009401180150006054c00583e100ce03440c189130009002e01280308007000c011801511ea20e442e801900c6073406e848b167600ac00580ab02c22eb402982b5056e029c0868165033e09544a489a70386071c00981b3007d008e00c802300c600dc0e640238272001c09e80b902a5006609c8019003b04f4147401980320074031803707c60f1c0bc8101031e02b41ce83950dda30c426a4019802a0a3a001c46b051e11ac011800300c60064012803103b200b4235809a805b000c23583e1126e0064019802d117e07240ae40338006008c031846b004a00c41f08019000a0344033403187322cfc0cb402388d62952001c0330006001c09c8153004a07341ca80050062016a001c033000e04e40a9846b004a012c0e6897512d2008c0cb8bad060a199414d800300e100ce235828e803311ac00c4031819605445254015800e03242444007863e01bc09f805d06360c5400a80070e6e00cc4868c470719001e037813f00ba0c6c18a80150066001c060808f071900be017803b0062123c26c8043021e133c2668c31061205940cf821b18fe25da018c0c3006100ee01880c30062018c25b848f09b2010c0b284cf099a30c4184897f093201ca017c031008600bc0618164805f1364018802f00c6123c06184cd061200ec41a402f89b200c4031848f005e030c2668309014e00ee0cc819f134d00be01780dd188e13645c5803100c606040378034805f00c426d84dd0076010c0e1820900de2cbc01782b5158227340fb867303120644105402f80c612dc2478857018600ba01dcc4700860824018806f00d2018c25b84db007609e42eb85d90ba617042cf85eb03f2074401e8b2f0eca215c0c5811705a2047407b82b3033e03ac14d403d89b600c425b8043041200ec42984db006212dc0218209007600f409b81d5002e052403b403d806212dc02182790bae17040fc81d1091e136407780c3099a0c24072402f833e00ba01dc9530b062c64069825303120102018c043007a00c40d1848f09b2133c266848d186208541848c11021207ac1be8499007500f603d803d00a201b441c80551069014601e803100f6232402888bc80db00f403d8031002e052446e8079045900c618d8133091e00c424681cf00d901ee021848f00f6068c0538199033e05945c1807280f7023418d8139036a029c09380171382031a03bc76503aa2172001c141000501ce10e800280e30a1c001406f8296000a034c13b0005018e082800280bb03540014037863e00dc0ab801d00b6066c019405b8006052c2a84037800600740f385e7006604ec175401d822600dc00e404d824e20c458c88d2806f11e401b4047824e015c4024039824e201402b82d4806f04c40a9813f02ce05a45dd402982ca24bc49182570101009e12b819f0175008600688d2803b0064006c021003a00e40b480490052083c0bc800d07c60f1c080848b020d0036014815f016e0124107801d007200dc41c8043001a02a4024837902e204aa006c0270052010c0af80b70092083c00e803902d2050c597804711b62ba4061800d0ef5) (ReplayFast.packedGroup 3 0x440048001022612dc0038043000a059408a800304ae003c3c881d5003e043c0c240098002044c00288f10002044c0038043000a045400180e3032a002a001c003119d00160018005024e010c008800100d2018c00380e302ca095c02f892e800b000c0028009002216e40ea80030022009a002c0030086000403180090022001c0b2800d03aa03bc49780e3000900360218011000e0594006848f002600bc0008063096e00541278a290916236a009c003002e00440b288f5032a0164469400f84ae059400e4009801a002440880070012010c0068217038a000c00084b7028a09e400885d702ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20052 : (runProg 6 (evenMask 217) (s20052,get4 s20052 0) p20052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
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
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20052 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5265 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1050,Z7082,Z1050,Z1050⟩,Z2253,Z3710⟩,⟨⟨(R u71 Z318 71),Z5656,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1372 91),Z7334,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2497,(R Z4139 u84 84)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5959 u68 68),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1672 1),(R Z7755 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u71 Z748 71),(R Z6816 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u98 Z1963 98),Z3351,Z5013⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5353 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z7154,Z1114,Z1114⟩,(R (R Z2291 u76 76) u107 107),Z3764⟩,⟨⟨(R u7 Z337 7),Z5707,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,(R Z7449 u28 28),Z1461,Z1461⟩,Z2648,Z4215⟩,⟨⟨Z609,(R Z6735 u68 68),Z609,Z609⟩,(R u114 (R u98 Z1757 98) 114),(R u121 (R u91 Z3059 91) 121),(R (R Z4578 u56 56) u120 120)⟩,⟨⟨Z804,(R Z6851 u68 68),Z804,Z804⟩,Z2041,Z3439,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),Z7202,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2354 62),Z3876⟩,⟨⟨(R u1 Z396 1),Z5761,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1586 91),Z7520,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u114 Z2694 114),(R Z4286 u90 90)⟩,⟨⟨(R Z673 u30 30),(R (R Z6754 u28 28) u68 68),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1818,(R Z3123 u122 122),(R (R Z4722 u56 56) u120 120)⟩,⟨⟨Z864,Z6910,Z864,Z864⟩,(R u57 Z2095 57),Z3512,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1232 u120 120),(R Z7253 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u111 (R Z2449 u107 107) 111),(R Z4067 u93 93)⟩,⟨⟨(R u12 Z453 12),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1639,Z7623,Z1639,Z1639⟩,(R u117 Z2863 117),(R (R Z4388 u93 93) u107 107)⟩,⟨⟨(R Z702 u110 110),(R Z6789 u68 68),(R Z702 u110 110),(R Z702 u110 110)⟩,(R u98 Z1856 98),(R Z3259 u125 125),(R Z4969 u93 93)⟩,⟨⟨(R Z966 u84 84),Z7040,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u98 Z2177 98),Z3593,(R Z5171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5289 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z7096,Z1076,Z1076⟩,(R u12 Z2257 12),Z3722⟩,⟨⟨(R u71 Z322 71),(R (R Z5669 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1377 91),Z7398,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R Z2506 u110 110),(R Z4151 u84 84)⟩,⟨⟨(R u12 Z551 12),(R Z6716 u68 68),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1698 65),Z7777,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3018,Z4486⟩,⟨⟨(R u12 Z764 12),(R (R Z6829 u28 28) u68 68),(R u12 Z764 12),(R u12 Z764 12)⟩,(R u7 Z1987 7),Z3373,(R (R (R Z5026 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5372 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1127 u118 118),Z7168,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2295,Z3854⟩,⟨⟨(R u7 Z342 7),(R Z5718 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),Z7479,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2658,Z4226⟩,⟨⟨Z626,(R Z6741 u68 68),Z626,Z626⟩,Z1768,(R (R Z3094 u28 28) u64 64),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨(R Z809 u76 76),(R Z6867 u68 68),(R Z809 u76 76),(R Z809 u76 76)⟩,Z2067,Z3451,(R (R Z5105 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),Z7210,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2362 62),Z3881⟩,⟨⟨(R u65 Z415 65),(R (R Z5771 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1603 u93 93),Z7548,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R (R Z2717 u84 84) u120 120),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z678 u30 30),(R Z6760 u68 68),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1826,(R u62 Z3182 62),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R Z887 u50 50),(R Z6922 u28 28),(R Z887 u50 50),(R Z887 u50 50)⟩,(R u121 Z2126 121),Z3531,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z269,Z5598,Z269,Z269⟩,⟨(R u57 Z1242 57),Z7274,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u111 (R Z2453 u107 107) 111),(R Z4087 u107 107)⟩,⟨⟨Z484,(R (R Z5820 u56 56) u120 120),Z484,Z484⟩,⟨Z1644,(R Z7690 u28 28),Z1644,Z1644⟩,Z2869,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩,⟨⟨(R u7 Z710 7),(R Z6795 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1871,(R u126 Z3302 126),Z4981⟩,⟨⟨Z976,Z7048,Z976,Z976⟩,(R Z2212 u47 47),Z3614,(R Z5186 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5311 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R Z7118 u28 28),Z1088,Z1088⟩,(R u12 Z2261 12),Z3739⟩,⟨⟨(R u71 Z327 71),(R Z5678 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1388 91),Z7418,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2619,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R u12 Z559 12),(R Z6720 u68 68),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u114 (R u98 Z1741 98) 114),Z7825,(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,(R u57 Z3029 57),Z4506⟩,⟨⟨(R u12 Z775 12),(R Z6834 u68 68),(R u12 Z775 12),(R u12 Z775 12)⟩,(R u71 Z2013 71),Z3384,(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z7191,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2320,Z3861⟩,⟨⟨(R u71 Z363 71),(R (R Z5735 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z7491 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R Z2662 u113 113),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R Z646 u93 93),(R Z6746 u68 68),(R Z646 u93 93),(R Z646 u93 93)⟩,Z1788,Z3107,(R Z4618 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z6879 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2078,Z3458,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨Z164,(R (R Z5542 u93 93) u107 107),Z164,Z164⟩,⟨Z1193,Z7222,Z1193,Z1193⟩,(R u62 Z2368 62),Z3886⟩,⟨⟨(R u65 Z424 65),(R (R Z5786 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7584,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4371 u93 93)⟩,⟨⟨Z684,(R Z6775 u68 68),Z684,Z684⟩,Z1836,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z4913 u84 84)⟩,⟨⟨Z917,Z6942,Z917,Z917⟩,(R Z2157 u34 34),Z3563,(R Z5156 u84 84)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5622 u56 56) u107 107) u120 120),Z289,Z289⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7288,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R Z2479 u47 47) u64 64),Z4095⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5844 u56 56) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1651,Z7716,Z1651,Z1651⟩,(R u57 Z2941 57),Z4430⟩,⟨⟨(R u7 Z722 7),(R Z6802 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u117 Z1905 117),Z3317,(R (R Z4999 u56 56) u120 120)⟩,⟨⟨Z983,Z7064,Z983,Z983⟩,Z2245,Z3619,(R Z5198 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R Z7130 u28 28),Z1107,Z1107⟩,Z2282,Z3759⟩,⟨⟨(R u71 Z331 71),Z5692,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1392 91),Z7440,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2632,(R Z4190 u90 90)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z6731 u68 68),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R u114 (R u98 Z1750 98) 114),(R u121 Z3046 121),(R Z4554 u107 107)⟩,⟨⟨Z788,(R (R Z6843 u28 28) u68 68),Z788,Z788⟩,(R u111 (R u71 Z2021 71) 111),Z3425,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1149 7),Z7197,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u111 Z2336 111),Z3868⟩,⟨⟨(R u71 Z370 71),(R Z5754 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1569,Z7508,Z1569,Z1569⟩,Z2674,(R Z4274 u90 90)⟩,⟨⟨Z653,(R Z6750 u68 68),Z653,Z653⟩,(R Z1813 u107 107),(R Z3118 u122 122),(R (R Z4662 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),Z6897,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2082 u120 120),Z3498,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,Z7241,Z1222,Z1222⟩,(R u111 Z2437 111),(R (R Z3963 u56 56) u120 120)⟩,⟨⟨(R u65 Z431 65),(R Z5795 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1634,(R Z7595 u28 28),Z1634,Z1634⟩,Z2825,(R Z4382 u93 93)⟩,⟨⟨Z692,(R (R Z6783 u28 28) u68 68),Z692,Z692⟩,(R u98 Z1845 98),(R (R Z3234 u47 47) u64 64),Z4927⟩,⟨⟨(R Z943 u27 27),Z6988,(R Z943 u27 27),(R Z943 u27 27)⟩,(R Z2162 u34 34),Z3569,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩⟩,⟨⟨⟨Z295,(R (R Z5650 u56 56) u120 120),Z295,Z295⟩,⟨(R (R Z1314 u28 28) u30 30),Z7303,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u111 Z2487 111),Z4114⟩,⟨⟨(R u12 Z497 12),(R (R Z5866 u56 56) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1655,(R Z7737 u28 28),Z1655,Z1655⟩,(R u57 Z2948 57),Z4442⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z6808 u28 28) u68 68),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,Z1927,Z3326,Z5005⟩,⟨⟨(R Z994 u28 28),Z7075,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u12 Z2249 12),Z3656,(R (R (R Z5232 u56 56) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5269,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),Z7084,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2254,Z3713⟩,⟨⟨(R u71 Z319 71),(R (R Z5660 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1373 91),Z7337,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2498,(R Z4142 u84 84)⟩,⟨⟨(R u12 Z547 12),Z6155,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z7759 u28 28),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u62 (R u57 Z2966 57) 62),Z4462⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z6817 u68 68),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,(R (R Z1974 u110 110) u118 118),Z3353,Z5014⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5356 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1124 u118 118),Z7156,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R (R Z2292 u76 76) u107 107),Z3823⟩,⟨⟨(R u7 Z338 7),Z5709,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1469 u30 30),Z7469,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2649,(R Z4219 u107 107)⟩,⟨⟨Z620,(R Z6737 u68 68),Z620,Z620⟩,(R u114 (R u98 Z1758 98) 114),Z3071,Z4582⟩,⟨⟨(R Z805 u76 76),(R Z6852 u68 68),(R Z805 u76 76),(R Z805 u76 76)⟩,Z2052,Z3445,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5510 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),Z7203,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2356 62),Z3878⟩,⟨⟨(R u1 Z398 1),(R (R Z5765 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1588,(R Z7526 u28 28),Z1588,Z1588⟩,(R u114 Z2695 114),(R Z4294 u90 90)⟩,⟨⟨(R Z675 u30 30),(R Z6757 u68 68),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1823,(R u62 (R u57 Z3125 57) 62),(R (R Z4723 u56 56) u120 120)⟩,⟨⟨Z866,Z6912,Z866,Z866⟩,(R u121 Z2115 121),Z3515,(R Z5138 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5584 u56 56) u93 93) u120 120),Z247,Z247⟩,⟨(R (R Z1233 u84 84) u120 120),Z7258,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u111 (R Z2450 u107 107) 111),Z4071⟩,⟨⟨(R u12 Z456 12),(R Z5810 u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1640,Z7625,Z1640,Z1640⟩,(R u117 Z2864 117),(R Z4391 u93 93)⟩,⟨⟨(R Z703 u110 110),(R Z6791 u68 68),(R Z703 u110 110),(R Z703 u110 110)⟩,(R u98 Z1858 98),(R u126 Z3291 126),(R (R Z4970 u93 93) u107 107)⟩,⟨⟨Z971,Z7042,Z971,Z971⟩,(R (R Z2185 u110 110) u122 122),Z3595,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5295 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z7102,Z1077,Z1077⟩,(R u12 Z2258 12),Z3733⟩,⟨⟨(R u71 Z324 71),Z5671,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1378 91),Z7400,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u114 (R u98 Z2602 98) 114),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u12 Z553 12),(R Z6717 u68 68),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1700 65),Z7778,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3019 57),Z4494⟩,⟨⟨(R u12 Z770 12),(R Z6830 u68 68),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u7 Z1990 7),Z3375,Z5029⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5373 u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u118 118),Z7181,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R Z2316 u47 47),Z3858⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1541 126),Z7481,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2659,(R (R Z4242 u56 56) u120 120)⟩,⟨⟨Z629,(R Z6742 u68 68),Z629,Z629⟩,Z1770,(R (R Z3097 u28 28) u64 64),(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨⟨(R Z810 u76 76),(R Z6868 u68 68),(R Z810 u76 76),(R Z810 u76 76)⟩,Z2071,Z3452,(R (R Z5107 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1174 71),Z7211,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2364 62),Z3882⟩,⟨⟨(R u65 Z418 65),Z5772,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,Z7557,Z1606,Z1606⟩,(R u117 Z2761 117),(R Z4306 u90 90)⟩,⟨⟨Z679,(R Z6762 u68 68),Z679,Z679⟩,Z1827,(R u62 Z3191 62),(R Z4910 u84 84)⟩,⟨⟨(R u114 Z897 114),Z6926,(R u114 Z897 114),(R u114 Z897 114)⟩,(R u121 Z2128 121),Z3545,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨Z270,(R (R Z5605 u56 56) u120 120),Z270,Z270⟩,⟨(R u57 Z1244 57),Z7276,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2454,(R Z4088 u107 107)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5829 u56 56) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1646,(R Z7692 u28 28),Z1646,Z1646⟩,(R Z2876 u120 120),(R Z4414 u93 93)⟩,⟨⟨(R u7 Z713 7),(R (R Z6796 u28 28) u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1894 u53 53),(R u126 Z3303 126),(R Z4982 u107 107)⟩,⟨⟨Z977,Z7049,Z977,Z977⟩,Z2242,Z3615,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5330 u90 90) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1098 u30 30),Z7123,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u12 Z2262 12),Z3741⟩,⟨⟨(R u71 Z328 71),(R (R Z5684 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1389 91),Z7419,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2620,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R u12 Z561 12),(R Z6724 u68 68),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u114 (R u98 Z1744 98) 114),Z7828,(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,(R u57 Z3030 57),Z4526⟩,⟨⟨(R u12 Z776 12),(R Z6835 u68 68),(R u12 Z776 12),(R u12 Z776 12)⟩,(R u71 Z2016 71),Z3385,(R (R Z5054 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5381 u90 90),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u7 Z1141 7),(R Z7192 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2321 u47 47),Z3863⟩,⟨⟨(R u71 Z364 71),(R (R Z5750 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,Z7494,Z1553,Z1553⟩,(R Z2663 u113 113),(R Z4262 u90 90)⟩,⟨⟨Z647,(R Z6747 u68 68),Z647,Z647⟩,Z1791,Z3115,Z4623⟩,⟨⟨(R u65 Z840 65),(R Z6880 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2079 u120 120),Z3488,(R (R Z5114 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,Z7223,Z1199,Z1199⟩,(R u111 Z2430 111),(R Z3903 u84 84)⟩,⟨⟨(R u65 Z427 65),(R (R Z5787 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7586,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z4374 u93 93)⟩,⟨⟨Z686,(R Z6779 u68 68),Z686,Z686⟩,Z1837,Z3211,(R Z4914 u84 84)⟩,⟨⟨(R Z938 u27 27),Z6955,(R Z938 u27 27),(R Z938 u27 27)⟩,Z2159,Z3564,(R (R Z5157 u84 84) u107 107)⟩⟩,⟨⟨⟨Z290,(R (R Z5629 u56 56) u120 120),Z290,Z290⟩,⟨Z1296,Z7295,Z1296,Z1296⟩,(R Z2480 u64 64),(R (R Z4109 u56 56) u120 120)⟩,⟨⟨(R Z491 u90 90),(R (R Z5850 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1652,Z7723,Z1652,Z1652⟩,(R u57 Z2943 57),Z4431⟩,⟨⟨(R u71 Z733 71),(R Z6804 u68 68),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u117 Z1914 117),Z3318,Z5002⟩,⟨⟨Z986,Z7069,Z986,Z986⟩,(R u12 Z2246 12),Z3620,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5339 u90 90) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R Z7132 u28 28),Z1108,Z1108⟩,Z2285,Z3760⟩,⟨⟨(R u71 Z332 71),(R (R Z5699 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1393 91),Z7442,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2633,(R Z4198 u93 93)⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z6732 u68 68),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,(R u114 (R u98 Z1752 98) 114),(R u121 (R u91 Z3048 91) 121),Z4559⟩,⟨⟨Z798,(R (R Z6844 u28 28) u68 68),Z798,Z798⟩,(R u71 Z2022 71),Z3433,(R Z5072 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5402 u90 90),Z88,Z88⟩,⟨(R u71 Z1158 71),Z7198,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2339,Z3873⟩,⟨⟨(R Z386 u68 68),(R Z5756 u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1574 u27 27),(R Z7512 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2675,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z654,(R Z6751 u68 68),Z654,Z654⟩,Z1814,(R Z3119 u122 122),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R u65 Z851 65),Z6903,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2083,Z3500,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5565 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),Z7243,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u111 Z2441 111),Z4054⟩,⟨⟨Z436,(R Z5797 u107 107),Z436,Z436⟩,⟨Z1635,Z7613,Z1635,Z1635⟩,Z2842,(R Z4383 u93 93)⟩,⟨⟨Z695,(R Z6786 u68 68),Z695,Z695⟩,(R u98 Z1846 98),(R Z3237 u47 47),Z4929⟩,⟨⟨(R u91 Z954 91),(R Z6996 u28 28),(R u91 Z954 91),(R u91 Z954 91)⟩,(R u98 Z2164 98),Z3570,(R (R Z5163 u84 84) u107 107)⟩⟩,⟨⟨⟨Z296,(R (R Z5651 u56 56) u120 120),Z296,Z296⟩,⟨(R u91 Z1368 91),Z7314,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u111 Z2488 111),(R Z4122 u84 84)⟩,⟨⟨(R u12 Z500 12),Z5868,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1656,(R Z7749 u28 28),Z1656,Z1656⟩,(R u121 Z2956 121),Z4443⟩,⟨⟨(R u71 Z742 71),(R Z6811 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1928,Z3333,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R Z996 u28 28),Z7077,(R Z996 u28 28),(R Z996 u28 28)⟩,Z2250,Z3661,(R Z5233 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5274 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),Z7090,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u12 Z2255 12),Z3715⟩,⟨⟨(R u71 Z320 71),(R Z5663 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1375 91),Z7347,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2499,(R Z4146 u84 84)⟩,⟨⟨(R u12 Z548 12),(R Z6713 u68 68),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z7761 u28 28),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u62 (R u57 Z2971 57) 62),Z4467⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z6818 u68 68),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,(R u7 Z1981 7),Z3357,(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1125 u118 118),Z7163,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2293 u76 76) u107 107),Z3830⟩,⟨⟨(R u7 Z340 7),Z5710,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1470 u30 30),Z7470,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2656,(R Z4220 u107 107)⟩,⟨⟨Z621,(R (R Z6738 u28 28) u68 68),Z621,Z621⟩,(R u98 Z1760 98),(R Z3092 u64 64),Z4587⟩,⟨⟨(R Z806 u76 76),(R Z6864 u68 68),(R Z806 u76 76),(R Z806 u76 76)⟩,Z2058,Z3446,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5511 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),Z7204,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2358 62),Z3879⟩,⟨⟨(R u1 Z401 1),Z5767,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1597 91),(R Z7527 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2700,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z676 u30 30),(R Z6758 u68 68),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1824,(R u62 (R u57 Z3130 57) 62),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨Z875,Z6913,Z875,Z875⟩,(R u121 Z2117 121),Z3517,(R Z5140 u84 84)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5585 u56 56) u93 93) u120 120),Z267,Z267⟩,⟨(R (R Z1234 u84 84) u120 120),Z7272,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u111 Z2451 111),Z4082⟩,⟨⟨Z459,(R (R (R Z5814 u56 56) u107 107) u120 120),Z459,Z459⟩,⟨Z1641,Z7639,Z1641,Z1641⟩,(R u117 Z2865 117),(R (R (R Z4409 u56 56) u93 93) u120 120)⟩,⟨⟨(R Z704 u110 110),(R Z6793 u68 68),(R Z704 u110 110),(R Z704 u110 110)⟩,Z1861,(R u126 Z3293 126),(R (R (R Z4976 u56 56) u93 93) u120 120)⟩,⟨⟨Z973,(R Z7043 u28 28),Z973,Z973⟩,Z2198,Z3596,(R Z5177 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5304 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z7105,Z1079,Z1079⟩,Z2259,Z3735⟩,⟨⟨(R u71 Z325 71),(R Z5673 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1381 91),Z7407,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z4162 u84 84)⟩,⟨⟨(R u12 Z555 12),(R Z6718 u68 68),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1703 65),Z7787,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3020 57),(R (R Z4502 u56 56) u120 120)⟩,⟨⟨(R u12 Z771 12),(R Z6832 u68 68),(R u12 Z771 12),(R u12 Z771 12)⟩,(R u71 Z2010 71),Z3378,(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5374 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),Z7188,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2318 u47 47),Z3859⟩,⟨⟨(R u7 Z344 7),Z5725,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),Z7484,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2660 u113 113),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨Z632,(R Z6743 u68 68),Z632,Z632⟩,Z1773,Z3105,(R (R (R Z4612 u56 56) u107 107) u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z6874 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2074,Z3454,(R (R Z5108 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5532 u93 93),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1175 71),Z7216,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 Z2365 62),Z3883⟩,⟨⟨(R u65 Z421 65),Z5773,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1614,(R Z7578 u28 28),Z1614,Z1614⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z4311 u90 90)⟩,⟨⟨Z680,(R Z6764 u68 68),Z680,Z680⟩,Z1828,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4911 u84 84)⟩,⟨⟨(R u114 Z909 114),Z6928,(R u114 Z909 114),(R u114 Z909 114)⟩,(R Z2131 u107 107),Z3546,(R Z5150 u84 84)⟩⟩,⟨⟨⟨Z287,(R (R Z5614 u56 56) u120 120),Z287,Z287⟩,⟨(R u57 Z1245 57),Z7283,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2475 u47 47) u64 64),Z4091⟩,⟨⟨(R Z488 u76 76),(R (R Z5835 u56 56) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1649,(R Z7693 u28 28),Z1649,Z1649⟩,(R u57 Z2938 57),Z4422⟩,⟨⟨(R u7 Z716 7),(R Z6799 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u117 Z1900 117),(R u126 Z3306 126),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z980,Z7051,Z980,Z980⟩,Z2243,Z3616,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,Z7124,Z1103,Z1103⟩,Z2279,Z3756⟩,⟨⟨(R u71 Z329 71),(R (R Z5690 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1390 91),Z7421,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2623,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u12 Z564 12),(R Z6725 u68 68),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u114 (R u98 Z1746 98) 114),Z7844,(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,(R u57 Z3032 57),(R (R Z4542 u56 56) u120 120)⟩,⟨⟨(R u12 Z777 12),(R Z6837 u68 68),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u111 (R u71 Z2018 71) 111),Z3386,(R (R Z5055 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),Z7193,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u111 Z2332 111),Z3864⟩,⟨⟨(R u71 Z368 71),(R (R Z5751 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1557,Z7497,Z1557,Z1557⟩,(R Z2665 u113 113),(R Z4263 u90 90)⟩,⟨⟨(R Z651 u93 93),(R Z6748 u68 68),(R Z651 u93 93),(R Z651 u93 93)⟩,Z1794,Z3116,(R (R Z4637 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z6883 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2080 u120 120),Z3491,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5550 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,Z7227,Z1203,Z1203⟩,(R u111 Z2431 111),Z3907⟩,⟨⟨(R u65 Z428 65),Z5788,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7590 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z4378 u93 93)⟩,⟨⟨Z689,(R Z6780 u68 68),Z689,Z689⟩,Z1838,(R (R Z3232 u47 47) u64 64),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨Z940,Z6959,Z940,Z940⟩,(R Z2160 u34 34),Z3566,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨Z293,(R (R Z5635 u56 56) u120 120),Z293,Z293⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z7297 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u111 Z2485 111),(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5851 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1653,(R Z7734 u28 28),Z1653,Z1653⟩,(R u57 Z2944 57),(R Z4434 u107 107)⟩,⟨⟨(R u71 Z736 71),(R Z6806 u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1919,Z3319,(R Z5003 u107 107)⟩,⟨⟨Z989,Z7071,Z989,Z989⟩,Z2247,Z3645,(R Z5222 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5343 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,(R Z7133 u28 28),Z1110,Z1110⟩,(R Z2289 u107 107),Z3762⟩,⟨⟨(R u71 Z333 71),(R (R Z5705 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1427 91),(R Z7446 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2645,(R Z4199 u93 93)⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z6733 u68 68),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R u114 (R u98 Z1754 98) 114),(R u121 Z3055 121),Z4562⟩,⟨⟨Z799,(R (R Z6846 u28 28) u68 68),Z799,Z799⟩,(R u111 (R u71 Z2023 71) 111),Z3434,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),Z7200,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2346 u110 110) u125 125),Z3874⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1584 91),Z7515,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2676,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z657,(R Z6752 u68 68),Z657,Z657⟩,(R Z1815 u107 107),(R Z3120 u122 122),Z4666⟩,⟨⟨(R u65 Z854 65),Z6905,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2086 57),Z3501,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7244,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u111 Z2443 111),(R Z4058 u90 90)⟩,⟨⟨Z440,(R (R (R Z5799 u56 56) u107 107) u120 120),Z440,Z440⟩,⟨Z1637,Z7614,Z1637,Z1637⟩,Z2843,(R Z4384 u93 93)⟩,⟨⟨(R Z700 u110 110),(R Z6787 u68 68),(R Z700 u110 110),(R Z700 u110 110)⟩,(R u98 Z1847 98),(R u111 Z3254 111),(R Z4944 u90 90)⟩,⟨⟨(R u91 Z958 91),(R Z6997 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2166,Z3589,(R Z5165 u84 84)⟩⟩,⟨⟨⟨Z298,Z5653,Z298,Z298⟩,⟨(R u91 Z1369 91),Z7326,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u111 Z2489 111),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z519 u27 27),(R (R Z5872 u56 56) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1657,(R Z7750 u28 28),Z1657,Z1657⟩,(R u121 Z2957 121),Z4450⟩,⟨⟨(R u71 Z745 71),(R Z6813 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u98 Z1951 98),Z3337,Z5010⟩,⟨⟨Z1023,Z7078,Z1023,Z1023⟩,(R u12 Z2251 12),Z3691,(R (R Z5244 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1070 u93 93),Z7091,(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2256,Z3716⟩,⟨⟨(R u71 Z321 71),Z5665,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1376 91),Z7364,(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2500,(R Z4150 u84 84)⟩,⟨⟨(R u12 Z550 12),(R Z6714 u68 68),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z7764 u28 28),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4478 u107 107)⟩,⟨⟨Z758,(R Z6825 u68 68),Z758,Z758⟩,(R u7 Z1984 7),Z3372,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u118 118),Z7165,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R Z2294 u76 76),Z3833⟩,⟨⟨(R u7 Z341 7),(R (R Z5714 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1471 u30 30),Z7472,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2657,Z4223⟩,⟨⟨Z625,(R Z6739 u68 68),Z625,Z625⟩,Z1767,(R (R Z3093 u28 28) u64 64),(R Z4594 u107 107)⟩,⟨⟨(R Z807 u76 76),(R Z6865 u68 68),(R Z807 u76 76),(R Z807 u76 76)⟩,Z2061,Z3447,(R (R Z5104 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5512 u93 93) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),Z7208,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2360 62),Z3880⟩,⟨⟨(R u1 Z402 1),Z5769,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1598 91),Z7547,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u114 Z2706 114),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z677 u30 30),(R Z6759 u68 68),(R Z677 u30 30),(R Z677 u30 30)⟩,Z1825,(R u62 (R u57 Z3131 57) 62),(R (R Z4727 u56 56) u120 120)⟩,⟨⟨Z878,Z6920,Z878,Z878⟩,(R u121 Z2119 121),Z3519,(R Z5141 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5595 u56 56) u120 120),Z268,Z268⟩,⟨Z1235,Z7273,Z1235,Z1235⟩,(R u111 (R Z2452 u107 107) 111),Z4083⟩,⟨⟨Z473,(R (R (R Z5815 u56 56) u107 107) u120 120),Z473,Z473⟩,⟨Z1643,(R Z7648 u28 28),Z1643,Z1643⟩,(R u117 Z2866 117),(R (R (R Z4411 u56 56) u93 93) u120 120)⟩,⟨⟨(R u7 Z707 7),(R Z6794 u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1869 u68 68),(R u126 Z3294 126),Z4980⟩,⟨⟨Z974,Z7046,Z974,Z974⟩,(R Z2210 u47 47),Z3611,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5310 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z7114,Z1082,Z1082⟩,(R u12 Z2260 12),Z3737⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1384 91),Z7412,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2613,(R Z4170 u84 84)⟩,⟨⟨(R u12 Z557 12),(R Z6719 u68 68),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u98 Z1740 98),Z7823,(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R u57 Z3021 57),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨Z774,(R Z6833 u68 68),Z774,Z774⟩,(R u111 (R u71 Z2012 71) 111),Z3382,(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5375 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z7189,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2319 u47 47),Z3860⟩,⟨⟨(R u71 Z362 71),(R (R Z5729 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1546 126),Z7490,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2661 u113 113),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z638,(R Z6744 u68 68),Z638,Z638⟩,Z1779,Z3106,(R Z4614 u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z6876 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2077 u120 120),Z3456,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1182,Z7220,Z1182,Z1182⟩,(R u62 Z2367 62),Z3885⟩,⟨⟨(R u65 Z422 65),(R (R Z5780 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7581,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z4370 u93 93)⟩,⟨⟨Z681,(R Z6768 u68 68),Z681,Z681⟩,Z1835,(R u126 Z3203 126),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6936 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2136,Z3550,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z288,(R Z5617 u107 107),Z288,Z288⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7285,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2477 u47 47) u64 64),Z4094⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5836 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1650,(R Z7695 u28 28),Z1650,Z1650⟩,(R u57 Z2940 57),Z4427⟩,⟨⟨(R u7 Z719 7),(R Z6801 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u117 Z1903 117),(R Z3315 u120 120),Z4994⟩,⟨⟨Z982,(R Z7058 u28 28),Z982,Z982⟩,Z2244,Z3618,(R Z5192 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5332 u90 90) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z7126,Z1105,Z1105⟩,Z2280,Z3758⟩,⟨⟨(R u71 Z330 71),Z5691,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1391 91),Z7437,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2629,(R Z4182 u84 84)⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z6727 u68 68),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,(R u98 Z1749 98),(R u121 Z3045 121),Z4546⟩,⟨⟨Z787,(R (R Z6841 u28 28) u68 68),Z787,Z787⟩,(R u71 Z2019 71),Z3388,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1148 7),Z7195,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u111 Z2334 111),Z3866⟩,⟨⟨(R u71 Z369 71),(R Z5753 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1568,Z7499,Z1568,Z1568⟩,Z2666,(R Z4266 u90 90)⟩,⟨⟨Z652,(R Z6749 u68 68),Z652,Z652⟩,Z1797,Z3117,Z4654⟩,⟨⟨(R u65 Z845 65),(R Z6891 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2081 u120 120),Z3495,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u56 56),Z7231,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u111 Z2435 111),(R Z3939 u107 107)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1633,(R Z7593 u28 28),Z1633,Z1633⟩,(R u62 Z2792 62),(R Z4380 u93 93)⟩,⟨⟨Z690,(R Z6782 u68 68),Z690,Z690⟩,(R Z1844 u34 34),(R Z3233 u64 64),(R Z4921 u90 90)⟩,⟨⟨(R Z942 u27 27),Z6978,(R Z942 u27 27),(R Z942 u27 27)⟩,(R Z2161 u34 34),Z3568,(R (R Z5160 u84 84) u107 107)⟩⟩,⟨⟨⟨Z294,(R (R Z5644 u56 56) u120 120),Z294,Z294⟩,⟨(R (R Z1311 u28 28) u30 30),Z7301,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u111 Z2486 111),(R (R Z4112 u56 56) u120 120)⟩,⟨⟨Z493,Z5852,Z493,Z493⟩,⟨Z1654,(R Z7736 u28 28),Z1654,Z1654⟩,(R u57 Z2947 57),Z4439⟩,⟨⟨(R u71 Z739 71),(R Z6807 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1924,Z3321,Z5004⟩,⟨⟨(R Z992 u28 28),(R Z7072 u28 28),(R Z992 u28 28),(R Z992 u28 28)⟩,Z2248,Z3649,(R Z5225 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,Z7153,Z1113,Z1113⟩,(R (R Z2290 u76 76) u107 107),Z3763⟩,⟨⟨(R u7 Z336 7),(R (R Z5706 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7448 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2646,Z4210⟩,⟨⟨Z599,(R Z6734 u68 68),Z599,Z599⟩,(R u114 (R u98 Z1755 98) 114),(R u121 (R u91 Z3057 91) 121),Z4570⟩,⟨⟨Z800,(R Z6849 u68 68),Z800,Z800⟩,Z2030,Z3437,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),Z7201,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2351 62),Z3875⟩,⟨⟨(R u1 Z392 1),(R Z5759 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1585 91),Z7518,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2686,(R Z4283 u90 90)⟩,⟨⟨Z663,(R Z6753 u68 68),Z663,Z663⟩,(R Z1817 u107 107),(R Z3121 u122 122),Z4671⟩,⟨⟨(R Z859 u113 113),Z6906,(R Z859 u113 113),(R Z859 u113 113)⟩,(R u57 Z2089 57),Z3505,(R (R Z5129 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5571 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7252 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u111 (R Z2448 u107 107) 111),(R Z4059 u90 90)⟩,⟨⟨(R u12 Z452 12),(R Z5800 u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1638,Z7616,Z1638,Z1638⟩,(R u117 Z2862 117),(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R Z701 u110 110),(R Z6788 u68 68),(R Z701 u110 110),(R Z701 u110 110)⟩,(R u98 Z1855 98),(R u111 Z3257 111),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨(R u91 Z961 91),Z7038,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u98 Z2171 98),Z3591,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5654 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1370 91),Z7332,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u111 Z2490 111),(R Z4138 u84 84)⟩,⟨⟨(R u91 Z531 91),(R Z5957 u68 68),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1658,(R Z7752 u28 28),Z1658,Z1658⟩,(R u121 Z2963 121),(R (R Z4458 u56 56) u120 120)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z6814 u68 68),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,(R u98 Z1957 98),Z3341,(R Z5012 u107 107)⟩,⟨⟨(R Z1046 u53 53),Z7080,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u12 Z2252 12),Z3708,(R (R Z5255 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20052 ok20052)
