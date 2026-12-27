import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s32674 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235803164) (lf 999917877820375110) (lf 90117)) (node (lf 2214830105) (lf 1026906483658948636) (lf 2214830105) (lf 2214830105)) (node (lf 14564270217) (lf 1053952271081717832) (lf 14564270217) (lf 14564270217)) (node (lf 2023603) (lf 855771900062990356) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 125353654517812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663433) (lf 1035937872303685672) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151123) (lf 101166210785318) (lf 5839151123) (lf 5839151123)) (node (lf 3227925) (lf 8560181045397803286550) (lf 3227925) (lf 3227925))) (node (node (lf 12013756563) (lf 1035944469373550603) (lf 12013756563) (lf 12013756563)) (node (lf 3959840803) (lf 8486457131592242069548) (lf 3959840803) (lf 3959840803)) (node (lf 6913040483) (lf 7453232278088559411208) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 828759099465662500) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007049) (lf 900803496411463704) (lf 119309428007049) (lf 119309428007049)) (node (lf 2621472) (lf 8412616117599299239990) (lf 2621472) (lf 2621472)) (node (lf 13282196222757368004680) (lf 7674521151578461880332) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359091) (lf 122060286967850) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335435) (lf 102263909990440) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 8634103132980131954716) (lf 2886000675) (lf 2886000675)) (node (lf 1053955576127045770) (lf 119852807929932) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 974903) (lf 828759098391920660) (lf 974903) (lf 974903))) (node (node (lf 1433745) (lf 100064618807350) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 8053768232) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 6493920521460625080328) (lf 47834326425623) (lf 47834326425623)) (node (lf 3440925) (lf 855775199000576026) (lf 3440925) (lf 3440925))) (node (node (lf 85772108734610) (lf 1053962166686400523) (lf 85772108734610) (lf 85772108734610)) (node (lf 1396180759362289686) (lf 1053936878858616876) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 13134604257418583777378) (lf 8191147077034557440008) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3391821) (lf 101166210170918) (lf 3391821) (lf 3391821))) (node (node (lf 120409073885339) (lf 819740897712603164) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 8412697182392592056374) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164155175485482) (lf 8560009903114404757516) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391869) (lf 972891880533131312) (lf 3391869) (lf 3391869)))) (node (node (node (lf 581639) (lf 819749693805658123) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 94566053412904) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 1053958868151484500) (lf 7449747535) (lf 7449747535)) (node (lf 3187075) (lf 8781587009179482718228) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 102263642062906) (lf 5435957261) (lf 5435957261)) (node (lf 96768634421388) (lf 1026915279751774252) (lf 96768634421388) (lf 96768634421388)) (node (lf 1558297154224209946) (lf 7674521149379438624776) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195179) (lf 8560036935707285307424) (lf 3195179) (lf 3195179))) (node (node (lf 100615582834835) (lf 128652189565034) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 981894675969933364) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029808365607) (lf 7674737322161552801800) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391835) (lf 1071957877524906022) (lf 3391835) (lf 3391835))) (node (node (lf 1279038238836817932) (lf 774704905868115996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 1053944574500241466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 8560081960708442816524) (lf 7449927759) (lf 7449927759)) (node (lf 9060401163) (lf 1044943977549987910) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 109960827576454) (lf 100064618266676) (lf 109960827576454) (lf 109960827576454)) (node (lf 88858040197222780681601030) (lf 1035927976698888232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 126451891093590) (lf 16040845519) (lf 16040845519)) (node (lf 3293449) (lf 855775198732140566) (lf 3293449) (lf 3293449))) (node (node (lf 14027202705) (lf 119852807847947) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 8633913990591875072044) (lf 16040583343) (lf 16040583343)) (node (lf 778319) (lf 828750301493461000) (lf 778319) (lf 778319)) (node (lf 3522869) (lf 972886381901168672) (lf 3522869) (lf 3522869))) (node (node (lf 119307280507029) (lf 8412490000317058220056) (lf 119307280507029) (lf 119307280507029)) (node (lf 1414162721943142426) (lf 126450683002932) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076870068535266394278) (lf 5682263784414951669772) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457383) (lf 999917875672891430) (lf 3457383) (lf 3457383))) (node (node (lf 6375596059) (lf 837755297698627612) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874249) (lf 8486529196882861523002) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908945) (lf 7674521155976508391444) (lf 1908945) (lf 1908945)) (node (lf 1053925885017407512) (lf 999910180702109770) (lf 1053925885017407512) (lf 1053925885017407512))))) (node (node (node (node (lf 155659) (lf 1035913685531148316) (lf 8191291228506517274698) (lf 155659)) (node (lf 270353) (lf 8043735265026314502172) (lf 270353) (lf 270353)) (node (lf 128107132035209) (lf 981894677983346760) (lf 128107132035209) (lf 128107132035209)) (node (lf 135255098540210) (lf 972865490374623252) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 85771571798154) (lf 128651921014836) (lf 85771571798154) (lf 85771571798154)) (node (lf 57727649128485) (lf 5771984936) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698569923) (lf 5903588682303826657288) (lf 14698569923) (lf 14698569923)) (node (lf 3211543) (lf 999917874599149590) (lf 3211543) (lf 3211543))) (node (node (lf 46732801122323) (lf 116557293224020) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 1026915279752052780) (lf 12282388627) (lf 12282388627)) (node (lf 7181459523) (lf 8560036922513145774088) (lf 7181459523) (lf 7181459523)) (node (lf 3227975) (lf 104465954013220) (lf 3227975) (lf 3227975))) (node (node (lf 7969822186296669536392) (lf 83570937397272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 5033746499) (lf 954863182198439990) (lf 5033746499) (lf 5033746499)) (node (lf 15638257893) (lf 828747003226963980) (lf 15638257893) (lf 15638257893)) (node (lf 3506547) (lf 891813893100847152) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597603) (lf 116557561364520) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 1053928082765594652) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 8053768268) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781943) (lf 104465953882132) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 102259682131979) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 1035953265466703912) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 972858892499451912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178789) (lf 118760007745562) (lf 3178789) (lf 3178789))) (node (node (lf 116558702772373) (lf 119856096542810) (lf 116558702772373) (lf 116558702772373)) (node (lf 105015777091751) (lf 981884780365135924) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134604257418583777316) (lf 909828288926007304) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3244369) (lf 855780697364103206) (lf 3244369) (lf 3244369))) (node (node (lf 120409073868947) (lf 954848888546983964) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369674953) (lf 1026920778652483638) (lf 15369674953) (lf 15369674953)) (node (lf 15973834954) (lf 6494001588452941152268) (lf 15973834954) (lf 15973834954)) (node (lf 3506557) (lf 8560289146082511536176) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1630343) (lf 94563100622859) (lf 1630343) (lf 1630343)) (node (lf 11544076450) (lf 116553870114856) (lf 11544076450) (lf 11544076450)) (node (lf 6375989319) (lf 981901275053113428) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 855768601662275606) (lf 3252619) (lf 3252619))) (node (node (lf 3288604689) (lf 109960223178824) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 7379517379178834346028) (lf 1433647) (lf 1433647)) (node (lf 122610245001371) (lf 8781325793804024987656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 7305703374689027883040) (lf 3391789) (lf 3391789))) (node (node (lf 711652314142883974) (lf 8486204919017992585240) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076626847213796245654) (lf 116553870311476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 108203214782563847118798886) (lf 7674755336560062316552) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 999903582021730342) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 954848888547082268) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007083520195) (lf 8412670162993851039802) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040943823) (lf 1044936278015803404) (lf 16040943823) (lf 16040943823)) (node (lf 83571943735320) (lf 118761215950928) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 106507) (lf 109960223064116) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 954865381221548072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448841) (lf 1035947769116541018) (lf 5436448841) (lf 5436448841)) (node (lf 3244301) (lf 7674638250666331865110) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 126450682920971) (lf 1812111379) (lf 1812111379)) (node (lf 26941055115281) (lf 8412616112101741101100) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610177917086) (lf 972865489569316872) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522871) (lf 972891879459389472) (lf 3522871) (lf 3522871))) (node (node (lf 101715094462601) (lf 954846689523826712) (lf 101715094462601) (lf 101715094462601)) (node (lf 12752216218) (lf 1035947767908483124) (lf 12752216218) (lf 12752216218)) (node (lf 9076870067985174806694) (lf 666609713483513868) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342697) (lf 891809487940616234) (lf 3342697) (lf 3342697))) (node (node (lf 12819112095) (lf 8633913981795782049820) (lf 12819112095) (lf 12819112095)) (node (lf 15638012103) (lf 1053944575440011322) (lf 15638012103) (lf 15638012103)) (node (lf 130857454665904) (lf 693635709294297108) (lf 130857454665904) (lf 130857454665904)) (node (lf 85771235426332) (lf 122060287754334) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 548883) (lf 85769960259595) (lf 8560289160376162697290) (lf 548883)) (node (lf 725166411895472272) (lf 954848890963263516) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 58829979623499) (lf 8634112164368642523208) (lf 58829979623499) (lf 58829979623499)) (node (lf 958517) (lf 7674584206371291693076) (lf 958517) (lf 958517))) (node (node (lf 385041) (lf 9329115188) (lf 385041) (lf 385041)) (node (lf 10920940892388331929636) (lf 8053686312) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 186924762046546) (lf 7674476113383164837896) (lf 186924762046546) (lf 186924762046546)) (node (lf 3326231) (lf 720660605593452570) (lf 3326231) (lf 3326231))) (node (node (lf 46732801187861) (lf 126453166162006) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461703204) (lf 8412697176895033917484) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15369789603) (lf 999873890375516168) (lf 15369789603) (lf 15369789603)) (node (lf 3424585) (lf 1044936279626416164) (lf 3424585) (lf 3424585))) (node (node (lf 50031738724379) (lf 1026904284635775000) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630403) (lf 1035927976699068470) (lf 1630403) (lf 1630403)) (node (lf 128108541542600) (lf 7674539165976971395084) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424633) (lf 1044936280431722544) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 125353654517800) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 900814488306286632) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104460) (lf 1035953265466703948) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 206716307161204) (lf 1044936278552674324) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433759) (lf 102263641784378) (lf 1433759) (lf 1433759)) (node (lf 59926672416805) (lf 126451891093544) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311240331416) (lf 5903633718300100444168) (lf 119311240331416) (lf 119311240331416)) (node (lf 3211559) (lf 1044953871141371930) (lf 3211559) (lf 3211559))) (node (node (lf 47832447000599) (lf 1053967666459263076) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 102259682132020) (lf 135802102669479) (lf 135802102669479)) (node (lf 127558718603428) (lf 1044936277747367944) (lf 127558718603428) (lf 127558718603428)) (node (lf 3424597) (lf 8560081975002093977638) (lf 3424597) (lf 3424597))) (node (node (lf 8043618172539877081226) (lf 774704901304713244) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15302557890) (lf 8043681238323460374586) (lf 15302557890) (lf 15302557890)) (node (lf 7315742765) (lf 7674593209172499939340) (lf 7315742765) (lf 7315742765)) (node (lf 3408255) (lf 114361961480272) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79790579942186610048679940) (lf 981879282806915083) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15302230181) (lf 128649974415400) (lf 15302230181) (lf 15302230181)) (node (lf 14027448519) (lf 1026940568519524438) (lf 14027448519) (lf 14027448519)) (node (lf 3449251) (lf 828750302432985110) (lf 3449251) (lf 3449251))) (node (node (lf 10805715085) (lf 1035937872303685643) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 8486322023603420708908) (lf 3154468903) (lf 3154468903)) (node (lf 122060489179290) (lf 855768600722751496) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211569) (lf 909828290536620064) (lf 3211569) (lf 3211569))) (node (node (lf 1253401) (lf 819738698689347608) (lf 1253401) (lf 1253401)) (node (lf 1515702) (lf 126450682921012) (lf 1515702) (lf 1515702)) (node (lf 131407277777063) (lf 8191291192222633558024) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 972886382303821862) (lf 3490145) (lf 3490145))) (node (node (lf 87971467575436) (lf 1035913683047710748) (lf 87971467575436) (lf 87971467575436)) (node (lf 8486430125394151096454) (lf 981886979388653626) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411994831) (lf 8560181039900245147660) (lf 131407411994831) (lf 131407411994831)) (node (lf 900803497418096664) (lf 130856380727406) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1155211) (lf 116553870114827) (lf 1155211) (lf 1155211)) (node (lf 819750800901554310) (lf 1035930175722176552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399313) (lf 1053967665184194660) (lf 14027399313) (lf 14027399313)) (node (lf 3162383) (lf 936849887629803542) (lf 3162383) (lf 3162383))) (node (node (lf 5570224147) (lf 8053686279) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 954857684640301100) (lf 11879686289) (lf 11879686289)) (node (lf 122610177917086) (lf 855774098280972296) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522875) (lf 8560289137286418513952) (lf 3522875) (lf 3522875))) (node (node (lf 101715631349909) (lf 83570937200664) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911309471) (lf 125352379449396) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273498665) (lf 7305577262904345001996) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457387) (lf 108863999754282) (lf 3457387) (lf 3457387))) (node (node (lf 14966579355) (lf 8043681221830785957916) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614601) (lf 1053952271081635912) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 7453178241490100633620) (lf 974931) (lf 974931)) (node (lf 85771235524636) (lf 1071978769856446558) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1204359) (lf 9328558120) (lf 8560289163674697580624) (lf 1204359)) (node (lf 88521156264080) (lf 85769960734748) (lf 88521156264080) (lf 88521156264080)) (node (lf 99740291233317385788735498) (lf 981901273039798348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 7674593213570546450452) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 954863182198259723) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831861283) (lf 116556286296104) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916693) (lf 5534689829625983565832) (lf 14295916693) (lf 14295916693)) (node (lf 3277083) (lf 7453205266386399789082) (lf 3277083) (lf 3277083))) (node (node (lf 86321931657363) (lf 9329115222) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 8634103141776224976940) (lf 1499191) (lf 1499191)) (node (lf 15772442819) (lf 7305703361494888349704) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 972891879727824932) (lf 3195211) (lf 3195211))) (node (node (lf 102815008792731) (lf 1026904285978066968) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624729795) (lf 1026920777310191670) (lf 13624729795) (lf 13624729795)) (node (lf 59930564976683) (lf 855771899526119436) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539321) (lf 972886382974910512) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1105927) (lf 9060679720) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 981879282806915112) (lf 55528894275619) (lf 55528894275619)) (node (lf 1695823) (lf 126451891093580) (lf 1695823) (lf 1695823)) (node (lf 25636552814) (lf 972886381095862292) (lf 25636552814) (lf 25636552814))) (node (node (lf 1187857) (lf 1026922978950807610) (lf 1187857) (lf 1187857)) (node (lf 11068532857727317475340) (lf 94563100688428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1794139) (lf 828744803935240200) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 6494001599448057430048) (lf 3326247) (lf 3326247))) (node (node (lf 84023517438318590189256710) (lf 1053968765970890854) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 102262634922036) (lf 100617327796375) (lf 100617327796375)) (node (lf 61029942616135) (lf 118760007598088) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408215) (lf 936849888703545382) (lf 3408215) (lf 3408215))) (node (node (lf 15944730714125) (lf 8043555121041219354652) (lf 15944730714125) (lf 15944730714125)) (node (lf 56629748359235) (lf 102260353368122) (lf 56629748359235) (lf 56629748359235)) (node (lf 13429720636300764741676) (lf 1044912086343565324) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3539327) (lf 130854635896942) (lf 3539327) (lf 3539327)))) (node (node (node (lf 79791760605869320014209030) (lf 1035922481624170540) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 56628540153895) (lf 100060658843688) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 1035953265466703958) (lf 14966972619) (lf 14966972619)) (node (lf 3178761) (lf 8191075027137100775446) (lf 3178761) (lf 3178761))) (node (node (lf 11879456905) (lf 109960491892808) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 7822257251347178405932) (lf 12819243183) (lf 12819243183)) (node (lf 6376087639) (lf 8191047997842755108872) (lf 6376087639) (lf 6376087639)) (node (lf 3391797) (lf 118760007794720) (lf 3391797) (lf 3391797))) (node (node (lf 18143619751945) (lf 1053925882802274328) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 1053958868151468084) (lf 1531963) (lf 1531963)) (node (lf 127008828350631) (lf 1071975467697684488) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 8781559997477323096102) (lf 3391845) (lf 3391845))) (node (node (lf 2214846491) (lf 819740899189112860) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 102262635151418) (lf 1646665) (lf 1646665)) (node (lf 16040927409) (lf 1044953870201847820) (lf 16040927409) (lf 16040927409)) (node (lf 83571944112152) (lf 118760544911430) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 42333143932933) (lf 119855827861556) (lf 42333143932933) (lf 42333143932933)) (node (lf 8486322024707295297670) (lf 954873077803057192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107603027) (lf 104463000838156) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 999903580947988502) (lf 3293455) (lf 3293455))) (node (node (lf 14161191059) (lf 116557292945492) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 1035922479140929580) (lf 3959857203) (lf 3959857203)) (node (lf 193520355377184) (lf 747672307753074696) (lf 193520355377184) (lf 193520355377184)) (node (lf 3440961) (lf 972868789983297572) (lf 3440961) (lf 3440961))) (node (node (lf 119309428007061) (lf 819738703118647320) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015844126878) (lf 900819986133090358) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500738633) (lf 8191020978444014092300) (lf 66527500738633) (lf 66527500738633)) (node (lf 3285391) (lf 122058542137386) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843104918) (lf 900805695434719260) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14564335817) (lf 954873080219074632) (lf 14564335817) (lf 14564335817)) (node (lf 679987) (lf 6051252713483388846100) (lf 679987) (lf 679987)) (node (lf 85767007469579) (lf 972891882009526342) (lf 85767007469579) (lf 85767007469579)))))) (node (node (node (node (node (lf 155653) (lf 981870490002604060) (lf 1044953874094161990) (lf 155653)) (node (lf 2214830097) (lf 1035913683047907356) (lf 2214830097) (lf 2214830097)) (node (lf 15638012041) (lf 109959216545864) (lf 15638012041) (lf 15638012041)) (node (lf 1859795) (lf 7305631310497920057364) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 126452897726516) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 57727649128487) (lf 1053952271081603112) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698586323) (lf 5460866824533992112136) (lf 14698586323) (lf 14698586323)) (node (lf 3277077) (lf 8560199059796312801302) (lf 3277077) (lf 3277077))) (node (node (lf 14161240211) (lf 1035944471856726100) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 8634031084182186917932) (lf 3959840787) (lf 3959840787)) (node (lf 7181475939) (lf 7674593206973476683784) (lf 7181475939) (lf 7181475939)) (node (lf 3457347) (lf 855780697229885476) (lf 3457347) (lf 3457347))) (node (node (lf 6789122479188201341064) (lf 83568655695896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 21475229728) (lf 8486403093894271664182) (lf 21475229728) (lf 21475229728)) (node (lf 13282128667113555558440) (lf 8559964867118130970636) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391859) (lf 127557845188650) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597579) (lf 109960223064104) (lf 1597579) (lf 1597579)) (node (lf 3422871587) (lf 1026906485001322524) (lf 3422871587) (lf 3422871587)) (node (lf 1053962173196812426) (lf 125351037157452) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986798679) (lf 7305703368091958116372) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 100064887242806) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 1035947767908483112) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 828743704423596040) (lf 52232641372183) (lf 52232641372183)) (node (lf 3473693) (lf 1044919782924959770) (lf 3473693) (lf 3473693))) (node (node (lf 954848893111279762) (lf 1053962168901124186) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11437512780695877238806) (lf 837769590141796404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 107598678076773038304280612) (lf 8560081958509419560968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457357) (lf 104464745054246) (lf 3457357) (lf 3457357))) (node (node (lf 102815008776339) (lf 837755296490520604) (lf 102815008776339) (lf 102815008776339)) (node (lf 14295834819) (lf 981884782378696758) (lf 14295834819) (lf 14295834819)) (node (lf 131407411962059) (lf 855774098549407756) (lf 131407411962059) (lf 131407411962059)) (node (lf 3416479) (lf 8560226095687728234544) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 837764092583575563) (lf 1122439) (lf 1122439)) (node (lf 55528894275589) (lf 100059182432296) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 116556286312532) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 999917874464931860) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 102262634921995) (lf 2214731785) (lf 2214731785)) (node (lf 11812577420) (lf 1035922479140732972) (lf 11812577420) (lf 11812577420)) (node (lf 1558295504352788506) (lf 972859992011096072) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 101165807517728) (lf 3244331) (lf 3244331))) (node (node (lf 100615985504407) (lf 702645107438092312) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 1035937872303685684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 56631493189671) (lf 972886380290555912) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440987) (lf 891817190964641830) (lf 3440987) (lf 3440987))) (node (node (lf 1279039888305586188) (lf 819740897712701468) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98531217821732469624815622) (lf 102262635069498) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 104465953816588) (lf 7449927727) (lf 7449927727)) (node (lf 9329115143) (lf 1071965575314260038) (lf 9329115143) (lf 9329115143)))) (node (node (node (lf 109961364447366) (lf 100059182432267) (lf 109961364447366) (lf 109961364447366)) (node (lf 88859811084653856798556166) (lf 100063611633704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297862) (lf 128650914381910) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326217) (lf 7674593214670058078230) (lf 3326217) (lf 3326217))) (node (node (lf 7674638256168252833928) (lf 119856096297036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 837764096744439852) (lf 1450033) (lf 1450033)) (node (lf 778271) (lf 7305631303900850290696) (lf 778271) (lf 778271)) (node (lf 3359031) (lf 8191246169420499304480) (lf 3359031) (lf 3359031))) (node (node (lf 88520954929289) (lf 774702706844860440) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276699) (lf 128649974693940) (lf 105015911276699) (lf 105015911276699)) (node (lf 8781695141208057757862) (lf 5903624713299868942348) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178857) (lf 1044953871946678310) (lf 3178857) (lf 3178857))) (node (node (lf 6375596055) (lf 837755298369716252) (lf 6375596055) (lf 6375596055)) (node (lf 1477237857751474246) (lf 8634103149472806371386) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1908913) (lf 972859992816402452) (lf 1908913) (lf 1908913)) (node (lf 83570936971271) (lf 1044946176975896650) (lf 83570936971271) (lf 83570936971271))))) (node (node (node (node (lf 286731) (lf 1053928081825431563) (lf 8560226109981379395658) (lf 286731)) (node (lf 88521357631641) (lf 8412670146501176623132) (lf 88521357631641) (lf 88521357631641)) (node (lf 128107668906121) (lf 8486529204579442917448) (lf 128107668906121) (lf 128107668906121)) (node (lf 991349) (lf 8191075026037589147668) (lf 991349) (lf 991349))) (node (node (lf 94567664820362) (lf 128652189450292) (lf 94567664820362) (lf 94567664820362)) (node (lf 57727112224777) (lf 125351037075496) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569875) (lf 6124949611188743929864) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 1044953870872936470) (lf 3227927) (lf 3227927))) (node (node (lf 29139004497941) (lf 116557561659476) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824099) (lf 1035922479141011500) (lf 12550824099) (lf 12550824099)) (node (lf 15504023779) (lf 104462731788296) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 891813892295540772) (lf 3260743) (lf 3260743))) (node (node (lf 7969822190145161576584) (lf 8486457120597125791768) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5570617411) (lf 100061330112566) (lf 5570617411) (lf 5570617411)) (node (lf 128108608659657) (lf 855768600991186956) (lf 128108608659657) (lf 128108608659657)) (node (lf 3252619) (lf 936849889374634032) (lf 3252619) (lf 3252619)))) (node (node (node (lf 873787397950750854) (lf 9060401192) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12013838499) (lf 94561490010152) (lf 12013838499) (lf 12013838499)) (node (lf 59928551710733) (lf 1026940568519524428) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577773750) (lf 891813891221798932) (lf 16577773750) (lf 16577773750))) (node (node (lf 1302663) (lf 102263910137914) (lf 1302663) (lf 1302663)) (node (lf 59926403964965) (lf 1053967664244621352) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104419007622332438) (lf 8191020976244990836744) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195173) (lf 999903581216423962) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 1035953265466703883) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1026920777309929524) (lf 105015777091735) (lf 105015777091735)) (node (lf 15638241507) (lf 936849886690279432) (lf 15638241507) (lf 15638241507)) (node (lf 3342673) (lf 7674638259462424887334) (lf 3342673) (lf 3342673))) (node (node (lf 6862900449933387776138) (lf 85767678656540) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14228717762) (lf 1035927977907241014) (lf 14228717762) (lf 14228717762)) (node (lf 15772434634) (lf 828753600296828940) (lf 15772434634) (lf 15772434634)) (node (lf 3539325) (lf 8781650074967428808752) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122313) (lf 94567328743468) (lf 1122313) (lf 1122313)) (node (lf 125355869642914) (lf 5771788328) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 1026937271326900308) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 8559982887014198624278) (lf 3260675) (lf 3260675))) (node (node (lf 5436088337) (lf 981894678989979720) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 819749695282135084) (lf 3288719403) (lf 3288719403)) (node (lf 120410684874907) (lf 5903651732698609958920) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 8560081971703559094304) (lf 3457325) (lf 3457325))) (node (node (lf 819738705199775878) (lf 702645112806801432) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651826838) (lf 5771984948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 108203214755541699262988326) (lf 8191264170624869285896) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375457) (lf 1044939578295517222) (lf 3375457) (lf 3375457))) (node (node (lf 88521223348365) (lf 85767678754844) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486189767) (lf 8486457139288823463994) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943791) (lf 1044939576550686732) (lf 16040943791) (lf 16040943791)) (node (lf 83572212170776) (lf 1044949475108126800) (lf 83572212170776) (lf 83572212170776)))) (node (node (node (lf 221195) (lf 9060319284) (lf 221195) (lf 221195)) (node (lf 127005338427555) (lf 102260353220648) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416017) (lf 1053962167626055770) (lf 5436416017) (lf 5436416017)) (node (lf 3260685) (lf 8560081966206000955414) (lf 3260685) (lf 3260685))) (node (node (lf 3422724115) (lf 126453166161996) (lf 3422724115) (lf 3422724115)) (node (lf 3288670225) (lf 8486403088396713525292) (lf 3288670225) (lf 3288670225)) (node (lf 14967062686) (lf 8191075019440519381000) (lf 14967062686) (lf 14967062686)) (node (lf 3359035) (lf 8560226086891635212320) (lf 3359035) (lf 3359035))) (node (node (lf 119307280507017) (lf 83568655499288) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550815898) (lf 1053962166686400564) (lf 12550815898) (lf 12550815898)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841)) (node (lf 3359083) (lf 118759067353130) (lf 3359083) (lf 3359083))) (node (node (lf 14966595743) (lf 837755300651417628) (lf 14966595743) (lf 14966595743)) (node (lf 13490512009) (lf 109956934762568) (lf 13490512009) (lf 13490512009)) (node (lf 974965) (lf 828747003763834900) (lf 974965) (lf 974965)) (node (lf 774704900767711243) (lf 127557845893224) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 548899) (lf 85771236081692) (lf 8781695125257353756746) (lf 548899)) (node (lf 88521290514584) (lf 981870486714236956) (lf 88521290514584) (lf 88521290514584)) (node (lf 58829174300739) (lf 1035937873511891016) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023543) (lf 6494001592850987663380) (lf 2023543) (lf 2023543))) (node (node (lf 385055) (lf 837769590141796363) (lf 385055) (lf 385055)) (node (lf 10920940892388331913224) (lf 116554004594728) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1531287650685304852) (lf 972854494452875272) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3162395) (lf 828750302701420570) (lf 3162395) (lf 3162395))) (node (node (lf 46732801122309) (lf 128649974693899) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387172460461703188) (lf 8486484153190006341676) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15772475619) (lf 1044909887320309768) (lf 15772475619) (lf 15772475619)) (node (lf 3457353) (lf 7674737337554715590692) (lf 3457353) (lf 3457353))) (node (node (lf 85231410240267290920763402) (lf 1035911484024733720) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1663171) (lf 1053942375476985910) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 6125039685380314759180) (lf 1925227) (lf 1925227)) (node (lf 3449251) (lf 118760007925808) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 126452897726504) (lf 1409392645) (lf 1409392645)) (node (lf 1017911383462019235) (lf 94563100622888) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12249124497688531386380) (lf 1053967664244621388) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958573) (lf 891817189756682260) (lf 958573) (lf 958573))) (node (node (lf 1695903) (lf 102260353220619) (lf 1695903) (lf 1695903)) (node (lf 59926672416781) (lf 128650914381864) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564360344) (lf 6124994647185017716744) (lf 14564360344) (lf 14564360344)) (node (lf 3227943) (lf 6125057710773940551712) (lf 3227943) (lf 3227943))) (node (node (lf 47830836371475) (lf 125352379449355) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669463) (lf 954865381221548084) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892455) (lf 891817188951375880) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 104465954029606) (lf 3490133) (lf 3490133))) (node (node (lf 1286173) (lf 774704902915325980) (lf 1286173) (lf 1286173)) (node (lf 15302557896) (lf 8486403096093294919738) (lf 15302557896) (lf 15302557896)) (node (lf 7315693645) (lf 8560036924712169029644) (lf 7315693645) (lf 7315693645)) (node (lf 3441023) (lf 14497071288) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79791760533807327459983364) (lf 1026915279751708679) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 8053489704) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 1035947767908483158) (lf 14966989007) (lf 14966989007)) (node (lf 3514795) (lf 7305631311597431685142) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 1053952273028038728) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 8633895976193365557292) (lf 7449468971) (lf 7449468971)) (node (lf 120410617757850) (lf 7305604282303086018568) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244337) (lf 936849888300892192) (lf 3244337) (lf 3244337))) (node (node (lf 18143619768341) (lf 837753097467265048) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416630936) (lf 128649974612020) (lf 12416630936) (lf 12416630936)) (node (lf 135805324288199) (lf 8560226073697495678984) (lf 135805324288199) (lf 135805324288199)) (node (lf 3514795) (lf 8191246172719034187814) (lf 3514795) (lf 3514795))) (node (node (lf 86321998758028) (lf 1053928081825628188) (lf 86321998758028) (lf 86321998758028)) (node (lf 1035937878814244998) (lf 1026922976333447226) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1076488969238724782) (lf 8191291194421656813580) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 83572212465688) (lf 1044957171689521246) (lf 83572212465688) (lf 83572212465688)))) (node (node (node (lf 1269899) (lf 116557561364532) (lf 1269899) (lf 1269899)) (node (lf 1035923583015338118) (lf 1053944574500093992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912791167120) (lf 1053968764695822438) (lf 114912791167120) (lf 114912791167120)) (node (lf 3211535) (lf 118759605059606) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 9060679756) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 94563771973676) (lf 97318457409680) (lf 97318457409680)) (node (lf 6376005665) (lf 7305649318299359805448) (lf 6376005665) (lf 6376005665)) (node (lf 3350935) (lf 8781695102167609573408) (lf 3350935) (lf 3350935))) (node (node (lf 119307817394325) (lf 819738700165857304) (lf 119307817394325) (lf 119307817394325)) (node (lf 860289795624386718) (lf 126451891093556) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66527500755017) (lf 7453151215494289850380) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342701) (lf 14497021994) (lf 3342701) (lf 3342701))) (node (node (lf 12819095703) (lf 8412616103305648078876) (lf 12819095703) (lf 12819095703)) (node (lf 128107668906183) (lf 109959216463944) (lf 128107668906183) (lf 128107668906183)) (node (lf 974899) (lf 7674539170375017906196) (lf 974899) (lf 974899)) (node (lf 819740897712504843) (lf 1071984267414585448) (lf 819740897712504843) (lf 819740897712504843))))) (node (node (node (node (lf 1335431) (lf 100064618266664) (lf 1044957173837004894) (lf 1335431)) (node (lf 1335331) (lf 8412697168098940895260) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 1035944469373550668) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 8191102047635353419796) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 100061329932299) (lf 1187979) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 119852807929896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564368533) (lf 5682263782215928414216) (lf 14564368533) (lf 14564368533)) (node (lf 3293467) (lf 7674566195271317061658) (lf 3293467) (lf 3293467))) (node (node (lf 117108257235091) (lf 1026940568519524363) (lf 117108257235091) (lf 117108257235091)) (node (lf 30239992635415) (lf 1026915281094344748) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772442787) (lf 7453277314084833198088) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 8560226089090658467876) (lf 3244363) (lf 3244363))) (node (node (lf 120407194837147) (lf 1053925883742339096) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 1035927976699150390) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 7305631306099873546252) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 8191246178216592326704) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 8053391371) (lf 73735) (lf 73735)) (node (lf 29140078370853) (lf 1026915279751708712) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465227) (lf 128650914381900) (lf 5436465227) (lf 5436465227)) (node (lf 25636552798) (lf 8191246162823429537812) (lf 25636552798) (lf 25636552798))) (node (node (lf 1140957193) (lf 1035930177937129530) (lf 1140957193) (lf 1140957193)) (node (lf 11068532859376786243596) (lf 954857684640104492) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232909840411) (lf 855766401699463176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375401) (lf 828753601639006240) (lf 3375401) (lf 3375401))) (node (node (lf 84023517546408279848181766) (lf 126451891093515) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 109956263641140) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029942616103) (lf 999903580008464392) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424599) (lf 118759605190694) (lf 3424599) (lf 3424599))) (node (node (lf 18143888187405) (lf 8412490002516081475612) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834058006599) (lf 981886979388571706) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 855780695619272716) (lf 1957999) (lf 1957999)) (node (lf 83571943604235) (lf 936857586492899398) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 110511187435657) (lf 1053936880133685292) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239724199971) (lf 954863182198259752) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040714443) (lf 1053967664244621398) (lf 16040714443) (lf 16040714443)) (node (lf 3211529) (lf 8560009908611962896406) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 116553870311435) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 837764094462738476) (lf 16040468655) (lf 16040468655)) (node (lf 778331) (lf 6051252706886319079432) (lf 778331) (lf 778331)) (node (lf 3424565) (lf 999903581619077152) (lf 3424565) (lf 3424565))) (node (node (lf 88520954929301) (lf 83570937102360) (lf 88520954929301) (lf 88520954929301)) (node (lf 172627285393450) (lf 116556286296116) (lf 172627285393450) (lf 172627285393450)) (node (lf 135805726941351) (lf 8560289124092278980616) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 972891879862042662) (lf 3424613) (lf 3424613))) (node (node (lf 2214846487) (lf 8633895967397272535068) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874311) (lf 8412697184591615311930) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958097) (lf 8560289126291302236172) (lf 1958097) (lf 1958097)) (node (lf 981868290979348504) (lf 999907981678854214) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 42334217805837) (lf 119852807651339) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663461) (lf 109956934729768) (lf 26940786663461) (lf 26940786663461)) (node (lf 5704933443) (lf 891789699885613068) (lf 5704933443) (lf 5704933443)) (node (lf 3326223) (lf 7674737329858134196246) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 981901276328181844) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 1053936877918847020) (lf 3557187619) (lf 3557187619)) (node (lf 193520355377184) (lf 828753600028393480) (lf 193520355377184) (lf 193520355377184)) (node (lf 3473729) (lf 8191102056431446442020) (lf 3473729) (lf 3473729))) (node (node (lf 101715631349897) (lf 837753099346460696) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015575691422) (lf 7822320307239519846454) (lf 105015575691422) (lf 105015575691422)) (node (lf 66527500738601) (lf 8559955859918876213260) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309935) (lf 127556100358186) (lf 3309935) (lf 3309935))) (node (node (lf 1318945) (lf 954848888547278876) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 981894675970048072) (lf 15638077641) (lf 15638077641)) (node (lf 13651122103079349665842) (lf 6125039689778361270292) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 85771235721244) (lf 8191291226307494019142) (lf 85771235721244) (lf 85771235721244)))))) (node (node (node (node (node (lf 286725) (lf 1026906483658555403) (lf 8560289158177139441734) (lf 286725)) (node (lf 270365) (lf 1053928081825824796) (lf 270365) (lf 270365)) (node (lf 128107668971721) (lf 8412697192288196706376) (lf 128107668971721) (lf 128107668971721)) (node (lf 1859763) (lf 7453205263087864905748) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 126450682724363) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241161) (lf 109959216431144) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916739) (lf 5534653800828964536328) (lf 14295916739) (lf 14295916739)) (node (lf 3293461) (lf 972891878788300822) (lf 3293461) (lf 3293461))) (node (node (lf 7748434236364146507923) (lf 1053958868151468043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 954857687056285740) (lf 12550856883) (lf 12550856883)) (node (lf 7181492323) (lf 972868788104249352) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 7674638258362913259556) (lf 3162439) (lf 3162439))) (node (node (lf 7969714099905612644488) (lf 1026904284635693080) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 21475229728) (lf 8633977046484216512566) (lf 21475229728) (lf 21475229728)) (node (lf 13282196222757367775272) (lf 6125012663782550487052) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424627) (lf 1044957166320730154) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335443) (lf 109960491499560) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 8634112140179386712092) (lf 6644097059) (lf 6644097059)) (node (lf 8634058124478159274122) (lf 126450683002956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 7674638249566820237332) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 900822184887795723) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 1053962166686400552) (lf 26941055131661) (lf 26941055131661)) (node (lf 65426780905495) (lf 7305577260705321746440) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490077) (lf 118759605092378) (lf 3490077) (lf 3490077))) (node (node (lf 116558434312338) (lf 119855828107354) (lf 116558434312338) (lf 116558434312338)) (node (lf 101717107957927) (lf 900819985864507444) (lf 101717107957927) (lf 101717107957927)) (node (lf 13134604255219359170596) (lf 104465953783816) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490125) (lf 1044926379994726438) (lf 3490125) (lf 3490125))) (node (node (lf 120407194820755) (lf 900805692213231644) (lf 120407194820755) (lf 120407194820755)) (node (lf 15369576643) (lf 8486529194683838267446) (lf 15369576643) (lf 15369576643)) (node (lf 130857656139978) (lf 7674584201973245181964) (lf 130857656139978) (lf 130857656139978)) (node (lf 3441021) (lf 999917876343980080) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1237127) (lf 900814492534374444) (lf 1237127) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 109955995041832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989323) (lf 8412697198885266473044) (lf 6375989323) (lf 6375989323)) (node (lf 3219847) (lf 1044953870738718740) (lf 3219847) (lf 3219847))) (node (node (lf 3288473609) (lf 102263910498362) (lf 3288473609) (lf 3288473609)) (node (lf 11611177100) (lf 1053936877918650412) (lf 11611177100) (lf 11611177100)) (node (lf 12765570287405265141786) (lf 8191029983444245594120) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 891800691847544864) (lf 3309867) (lf 3309867))) (node (node (lf 100615985488019) (lf 702645108243398680) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 1053952271081603124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61029808136231) (lf 8191246156226359771144) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 909831589474156582) (lf 3490139) (lf 3490139))) (node (node (lf 88521223397525) (lf 900805692213329948) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768226848774) (lf 954865381355978810) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503516619794991923246) (lf 891813890684928012) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9060679691) (lf 118760813297738) (lf 9060679691) (lf 9060679691)))) (node (node (node (lf 900803498022609030) (lf 102258474123275) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 88859811120682653817520134) (lf 900822184887795752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 8634103167064992415834) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 936831191234199574) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 125351037075467) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 900814488574951468) (lf 3288719401) (lf 3288719401)) (node (lf 6376087639) (lf 7453205256490795139080) (lf 6376087639) (lf 6376087639)) (node (lf 3408183) (lf 8560181050895361425440) (lf 3408183) (lf 3408183))) (node (node (lf 101715631349911) (lf 900803493190074392) (lf 101715631349911) (lf 101715631349911)) (node (lf 12752216242) (lf 8053768244) (lf 12752216242) (lf 12752216242)) (node (lf 9076843046387410583718) (lf 6051198665889813790732) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3228009) (lf 8560289140584953397286) (lf 3228009) (lf 3228009))) (node (node (lf 10805829787) (lf 8043618171436002656284) (lf 10805829787) (lf 10805829787)) (node (lf 14027399367) (lf 1026922977675739194) (lf 14027399367) (lf 14027399367)) (node (lf 15638077617) (lf 8559964871516177481748) (lf 15638077617) (lf 15638077617)) (node (lf 83571944390680) (lf 118761216000080) (lf 83571944390680) (lf 83571944390680))))) (node (node (node (node (lf 548875) (lf 1053928084040663068) (lf 999917878088810570) (lf 548875)) (node (lf 88521223381137) (lf 8486457122796149047324) (lf 88521223381137) (lf 88521223381137)) (node (lf 8560262142083443769480) (lf 8634103157169387765832) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 958565) (lf 8560009907512451268628) (lf 958565) (lf 958565))) (node (node (lf 94568470126730) (lf 9060679732) (lf 94568470126730) (lf 94568470126730)) (node (lf 57727649128457) (lf 126450682921000) (lf 57727649128457) (lf 57727649128457)) (node (lf 981901281160872082) (lf 6493884492663606050824) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3277079) (lf 8560289131788860375062) (lf 3277079) (lf 3277079))) (node (node (lf 46731190542357) (lf 119855827861590) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824083) (lf 1053936877918928940) (lf 12550824083) (lf 12550824083)) (node (lf 15772459235) (lf 891787497708011528) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 936849888569327652) (lf 3293511) (lf 3293511))) (node (node (lf 7969822190145161560200) (lf 954846691940007960) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5570650179) (lf 981884780365316150) (lf 5570650179) (lf 5570650179)) (node (lf 15638257865) (lf 7305604284502109274124) (lf 15638257865) (lf 15638257865)) (node (lf 3375481) (lf 118759605272624) (lf 3375481) (lf 3375481)))) (node (node (node (lf 872488965) (lf 119856096297000) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 819749693805658152) (lf 15235063971) (lf 15235063971)) (node (lf 59928820162573) (lf 1053962166686400588) (lf 59928820162573) (lf 59928820162573)) (node (lf 1693419988264583272) (lf 936849887495585812) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433735) (lf 954865381221548043) (lf 1433735) (lf 1433735)) (node (lf 59926403964941) (lf 125352379449384) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307448473) (lf 8559955857719852957704) (lf 119311307448473) (lf 119311307448473)) (node (lf 3309861) (lf 7674737332057157451802) (lf 3309861) (lf 3309861))) (node (node (lf 30238650343447) (lf 1035953267949748324) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505339063) (lf 1035927976698888244) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789605) (lf 118759604944904) (lf 15369789605) (lf 15369789605)) (node (lf 3375445) (lf 972874287675736102) (lf 3375445) (lf 3375445))) (node (node (lf 8043492070650799079562) (lf 1053928081825529884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15302459586) (lf 1053942376416755766) (lf 15302459586) (lf 15302459586)) (node (lf 7315742821) (lf 855775198061051916) (lf 7315742821) (lf 7315742821)) (node (lf 3359103) (lf 108864403341382) (lf 3359103) (lf 3359103)))) (node (node (node (lf 40134926016521) (lf 954857684640038923) (lf 40134926016521) (lf 40134926016521)) (node (lf 15302172834) (lf 125351036878888) (lf 15302172834) (lf 15302172834)) (node (lf 7449862223) (lf 1035944470581657684) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 6125039690877872898070) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 981894679258415176) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 819749695953223724) (lf 3288719399) (lf 3288719399)) (node (lf 122060489244874) (lf 6125012661583527231496) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522861) (lf 104465953980448) (lf 3522861) (lf 3522861))) (node (node (lf 819742003801809030) (lf 774702701744554008) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076653868811560468630) (lf 119852807847988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108608643271) (lf 8560199052099731406856) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408225) (lf 7453376409769309945894) (lf 3408225) (lf 3408225))) (node (node (lf 720662262378037388) (lf 981870486713958428) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007486173379) (lf 8634031091878768312378) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911055) (lf 7674737324360576057356) (lf 16040911055) (lf 16040911055)) (node (lf 83571943833624) (lf 122060287705182) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 352267) (lf 5100699659) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 981886979388424232) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396576851988690042896) (lf 8634112179761805312100) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293453) (lf 104465953898518) (lf 3293453) (lf 3293453))) (node (node (lf 5570207763) (lf 128649974611979) (lf 5570207763) (lf 5570207763)) (node (lf 11215841098488869093392) (lf 8633977040986658373676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610177917086) (lf 8560009900915381501960) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391803) (lf 999917875270238240) (lf 3391803) (lf 3391803))) (node (node (lf 119309428007063) (lf 1026904284635496472) (lf 119309428007063) (lf 119309428007063)) (node (lf 104466155454618) (lf 119854821228596) (lf 104466155454618) (lf 104466155454618)) (node (lf 66527500755045) (lf 828743704692031500) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391851) (lf 1044931877552914474) (lf 3391851) (lf 3391851))) (node (node (lf 10671579287) (lf 900805692481929244) (lf 10671579287) (lf 10671579287)) (node (lf 119311039013063) (lf 1026930672914759752) (lf 119311039013063) (lf 119311039013063)) (node (lf 958563) (lf 855768601528057876) (lf 958563) (lf 958563)) (node (lf 85770967089180) (lf 130856380776558) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328481320) (lf 999917878491463760) (lf 77978150488493595035746308)) (node (lf 88521290514576) (lf 1026906483659030556) (lf 88521290514576) (lf 88521290514576)) (node (lf 99739700883462732043010058) (lf 1053952272021405768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991351) (lf 828753600833699860) (lf 991351) (lf 991351))) (node (node (lf 647199) (lf 900819990092513334) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 981901273039798312) (lf 58827831877675) (lf 58827831877675)) (node (lf 186924762046484) (lf 8190984947447971807240) (lf 186924762046484) (lf 186924762046484)) (node (lf 3195163) (lf 855771900465643546) (lf 3195163) (lf 3195163))) (node (node (lf 83418980732527781374738436) (lf 9060679766) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716796102272647188) (lf 8634058105779951190060) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15504007363) (lf 828759097586614280) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 972886382169604132) (lf 3490121) (lf 3490121))) (node (node (lf 85232590831888008332066826) (lf 83570937479192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1728707) (lf 100063611813942) (lf 1728707) (lf 1728707)) (node (lf 61030211084363) (lf 720652909012058124) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473785) (lf 1044939578966605872) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483134469) (lf 126453166161960) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 954857684640038952) (lf 1351717) (lf 1351717)) (node (lf 1495254455082893324) (lf 125352379449420) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 25502318700) (lf 936853186030469140) (lf 25502318700) (lf 25502318700))) (node (node (lf 1695919) (lf 981886979388424203) (lf 1695919) (lf 1695919)) (node (lf 59926403915789) (lf 837764092583641132) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564262040) (lf 675614713715015688) (lf 14564262040) (lf 14564262040)) (node (lf 3260711) (lf 7674584212968361459744) (lf 3260711) (lf 3260711))) (node (node (lf 47832447049751) (lf 125353654681700) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841255) (lf 102260353220660) (lf 105015642841255) (lf 105015642841255)) (node (lf 57731273482311) (lf 909831587460890632) (lf 57731273482311) (lf 57731273482311)) (node (lf 3539285) (lf 891813892429758502) (lf 3539285) (lf 3539285))) (node (node (lf 18143888236565) (lf 7822194192156302082076) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 900822188109135930) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 891789696731267084) (lf 7315693613) (lf 7315693613)) (node (lf 3473791) (lf 122058542874718) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79791760605864921497911300) (lf 1026915279751708683) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239321546787) (lf 837769590141796392) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040730831) (lf 1053962166686400598) (lf 16040730831) (lf 16040730831)) (node (lf 3547567) (lf 7674566193072293806102) (lf 3547567) (lf 3547567))) (node (node (lf 14026940557) (lf 1053952273296474184) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 819749698234925100) (lf 7449468967) (lf 7449468967)) (node (lf 999919527894007962) (lf 7674539163777948139528) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309873) (lf 118759605141536) (lf 3309873) (lf 3309873))) (node (node (lf 13745439023113) (lf 83567984312344) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416630936) (lf 8053686324) (lf 12416630936) (lf 12416630936)) (node (lf 128108608413863) (lf 999917873659625480) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539297) (lf 8560181054193896308774) (lf 3539297) (lf 3539297))) (node (node (lf 87971467526284) (lf 85769960456220) (lf 87971467526284) (lf 87971467526284)) (node (lf 1035941177416278150) (lf 1035930175722405946) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958121) (lf 8560226075896518934540) (lf 1958121) (lf 1958121)) (node (lf 954846692946640920) (lf 1071984267011932264) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1663115) (lf 9060401204) (lf 1663115) (lf 1663115)) (node (lf 1035927981061849222) (lf 102262634922024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 666609718516678668) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 1044936278686892054) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 8053686283) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 981879282807177260) (lf 1466419) (lf 1466419)) (node (lf 23623090256) (lf 7674584199774221926408) (lf 23623090256) (lf 23623090256)) (node (lf 3375425) (lf 828753601907441700) (lf 3375425) (lf 3375425))) (node (node (lf 101715094446217) (lf 819738700836945944) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015844192430) (lf 128650914381876) (lf 105015844192430) (lf 105015844192430)) (node (lf 66527500754985) (lf 7674512144379207122956) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162479) (lf 127555697705002) (lf 3162479) (lf 3162479))) (node (node (lf 14966579351) (lf 8486403079600620503068) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125705) (lf 954873077937373256) (lf 119310502125705) (lf 119310502125705)) (node (lf 811091) (lf 972862191839690772) (lf 811091) (lf 811091)) (node (lf 837755296490422283) (lf 8560199086184591867974) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 1597575) (lf 102263641554984) (lf 1071984269159415912) (lf 1597575)) (node (lf 2617548835) (lf 8634058096983858167836) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 1053958868151468108) (lf 129207314768067) (lf 129207314768067)) (node (lf 974951) (lf 8560036929110215540756) (lf 974951) (lf 974951))) (node (node (lf 1187975) (lf 1026920777309929483) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 125351037157416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118761551708308) (lf 5903624711100845686792) (lf 118761551708308) (lf 118761551708308)) (node (lf 3375389) (lf 8560009910810986151962) (lf 3375389) (lf 3375389))) (node (node (lf 117108525670547) (lf 1026940571136852058) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 8634112148975479734316) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876069) (lf 7674638242969750470664) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 8560289139485441769508) (lf 3260747) (lf 3260747))) (node (node (lf 102814874558611) (lf 774704900767809564) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 1053942375477067830) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164705535475786) (lf 7453205258689818394636) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3219847) (lf 8560181059691454447664) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 9329115176) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 1035922479140667432) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465223) (lf 981901273039814740) (lf 5436465223) (lf 5436465223)) (node (lf 25636487262) (lf 972891878654083092) (lf 25636487262) (lf 25636487262))) (node (node (lf 2214731789) (lf 1053944574500093963) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 94563771777068) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558297154224275530) (lf 7305586267904576503816) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457321) (lf 7305658338692754096160) (lf 3457321) (lf 3457321))) (node (node (lf 84023517546408279781031942) (lf 126453166309478) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 954873077803057204) (lf 135802505322663) (lf 135802505322663)) (node (lf 57731273252903) (lf 1044939576282251272) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490135) (lf 999900283486847014) (lf 3490135) (lf 3490135))) (node (node (lf 1279039888305635348) (lf 8486276978811053899804) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56630687899719) (lf 1026922976333365306) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960551) (lf 7305703363693911605260) (lf 7449960551) (lf 7449960551)) (node (lf 9060024331) (lf 118760544862278) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 83572548509830) (lf 94566053412875) (lf 83572548509830) (lf 83572548509830)) (node (lf 56628540137507) (lf 981884780365135912) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972615) (lf 125352379449430) (lf 14966972615) (lf 14966972615)) (node (lf 3227913) (lf 7674584207470803320854) (lf 3227913) (lf 3227913))) (node (node (lf 11879587985) (lf 9060401228) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 8043618180232095678508) (lf 12819226791) (lf 12819226791)) (node (lf 778327) (lf 6125039683181291503624) (lf 778327) (lf 778327)) (node (lf 3473717) (lf 1044939577892864032) (lf 3473717) (lf 3473717))) (node (node (lf 84122774184073) (lf 774702702281457688) (lf 84122774184073) (lf 84122774184073)) (node (lf 172627285393434) (lf 119852807929908) (lf 172627285393434) (lf 172627285393434)) (node (lf 131407143297191) (lf 8781650052977196253192) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 8560226090190170095654) (lf 3457381) (lf 3457381))) (node (node (lf 6375612447) (lf 819740902141902876) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453641) (lf 8634058113476532584506) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958065) (lf 8781695091172493295628) (lf 1958065) (lf 1958065)) (node (lf 1026904287253135384) (lf 1044943977952641094) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 80999653353768227677749252) (lf 119856096297012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 22542605918217) (lf 981894675969933352) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107619411) (lf 936825696159399948) (lf 6107619411) (lf 6107619411)) (node (lf 3178773) (lf 972886381230080022) (lf 3178773) (lf 3178773))) (node (node (lf 12013723795) (lf 1026937269984591883) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 94566053675052) (lf 3959873587) (lf 3959873587)) (node (lf 23622975520) (lf 855775197792616456) (lf 23622975520) (lf 23622975520)) (node (lf 3506497) (lf 792723697592254500) (lf 3506497) (lf 3506497))) (node (node (lf 119307817394313) (lf 837753101628162072) (lf 119307817394313) (lf 119307817394313)) (node (lf 860289795624386718) (lf 900819986804178998) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731139051561) (lf 8781316788803793485836) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342703) (lf 936857579513495594) (lf 3342703) (lf 3342703))) (node (node (lf 270367) (lf 85767678951452) (lf 270367) (lf 270367)) (node (lf 14027399305) (lf 1026930672914841672) (lf 14027399305) (lf 14027399305)) (node (lf 2023651) (lf 720657307058569236) (lf 2023651) (lf 2023651)) (node (lf 954848892238331932) (lf 8560226107782356140102) (lf 954848892238331932) (lf 954848892238331932)))))) (node (node (node (node (node (lf 548869) (lf 1026906486276390940) (lf 8781650087062056714310) (lf 548869)) (node (lf 270361) (lf 85769960652828) (lf 270361) (lf 270361)) (node (lf 119311039013001) (lf 8634058121173113978952) (lf 119311039013001) (lf 119311039013001)) (node (lf 1728691) (lf 7674566191972782178324) (lf 1728691) (lf 1728691))) (node (node (lf 774704907479523466) (lf 126453166161972) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26940786647049) (lf 116553870311464) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 5682227753418909384712) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 8560226081394077073430) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 1053958870366240852) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 981879282807259180) (lf 12282388643) (lf 12282388643)) (node (lf 6913024067) (lf 8191102041038283653128) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 972874287541518372) (lf 3211591) (lf 3211591))) (node (node (lf 7969822190145161576596) (lf 1035911484024651800) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1597507) (lf 900819989085880374) (lf 1597507) (lf 1597507)) (node (lf 13282196222757233557544) (lf 693631311247785996) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3473779) (lf 104465954111536) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597587) (lf 9328754728) (lf 1597587) (lf 1597587)) (node (lf 3422904355) (lf 1035913684256079900) (lf 3422904355) (lf 3422904355)) (node (lf 59928820162635) (lf 128649974693964) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986667575) (lf 8560081965106489327636) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433739) (lf 900822189384204346) (lf 1433739) (lf 1433739)) (node (lf 59926672416811) (lf 119854821228584) (lf 59926672416811) (lf 59926672416811)) (node (lf 12618104422856248672326) (lf 7674512142180183867400) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3522845) (lf 1044936278955327514) (lf 3522845) (lf 3522845))) (node (node (lf 116558702747794) (lf 119854821228555) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107957911) (lf 100061329932340) (lf 101717107957911) (lf 101717107957911)) (node (lf 13134604257418382426148) (lf 891813890416492552) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178833) (lf 828759099599880230) (lf 3178833) (lf 3178833))) (node (node (lf 120409073901723) (lf 85767007567900) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369674947) (lf 8634103147273783115830) (lf 15369674947) (lf 15369674947)) (node (lf 15973834978) (lf 972867688861040652) (lf 15973834978) (lf 15973834978)) (node (lf 3473789) (lf 1044953872617766960) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1368199) (lf 94567060308012) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 5100699688) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 8634058127770183745620) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 8560289130689348747284) (lf 3227907) (lf 3227907))) (node (node (lf 5435957257) (lf 109960223096904) (lf 5435957257) (lf 5435957257)) (node (lf 96768634421388) (lf 94566053478444) (lf 96768634421388) (lf 96768634421388)) (node (lf 122610245066955) (lf 8559964864919107715080) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326251) (lf 828759099197227040) (lf 3326251) (lf 3326251))) (node (node (lf 6715326495144419672198) (lf 8412417942723020161048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 109959216431156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 108203214782563847118798918) (lf 8560181037701221892104) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539291) (lf 118760007843878) (lf 3539291) (lf 3539291))) (node (node (lf 88521223397517) (lf 85767007666204) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 8043735281518988918842) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943847) (lf 118759604977676) (lf 16040943847) (lf 16040943847)) (node (lf 702645114081869848) (lf 1044946176573243466) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1138699) (lf 102263909990452) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952419553286) (lf 102259682132008) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465225) (lf 1026940569861783642) (lf 5436465225) (lf 5436465225)) (node (lf 3195149) (lf 1044917583901704214) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 125353654517836) (lf 1543675923) (lf 1543675923)) (node (lf 3288703017) (lf 900814489246040108) (lf 3288703017) (lf 3288703017)) (node (lf 14967062734) (lf 7674566185375712411656) (lf 14967062734) (lf 14967062734)) (node (lf 3424567) (lf 8560199065293870940192) (lf 3424567) (lf 3424567))) (node (node (lf 119307817394327) (lf 83567984410648) (lf 119307817394327) (lf 119307817394327)) (node (lf 104466155454618) (lf 1026940568519524404) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076870068535266164902) (lf 6124985642184786214924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309929) (lf 8781650069469870669862) (lf 3309929) (lf 3309929))) (node (node (lf 10805829783) (lf 8486340029205837201436) (lf 10805829783) (lf 10805829783)) (node (lf 14564270279) (lf 1035930176930496570) (lf 14564270279) (lf 14564270279)) (node (lf 1712305) (lf 6125012668180596998164) (lf 1712305) (lf 1712305)) (node (lf 83572212826136) (lf 1044949475510779984) (lf 83572212826136) (lf 83572212826136))))) (node (node (node (node (lf 286739) (lf 85770967646236) (lf 1044953874362597450) (lf 286739)) (node (lf 725166411895472272) (lf 8634031075386093895708) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1663051) (lf 1026930674257133640) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 8781370836397368541204) (lf 958549) (lf 958549))) (node (node (lf 253969) (lf 8053489675) (lf 253969) (lf 253969)) (node (lf 10920688686960707141640) (lf 128649974612008) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1744981) (lf 855760904141242376) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 6125039693076896153626) (lf 3293463) (lf 3293463))) (node (node (lf 46732801155093) (lf 119856096297046) (lf 46732801155093) (lf 46732801155093)) (node (lf 837769598262853778) (lf 94566053756972) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15369789635) (lf 909801896485928968) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 118759605174308) (lf 3342663) (lf 3342663))) (node (node (lf 1269787) (lf 981868287690981400) (lf 1269787) (lf 1269787)) (node (lf 11880144581317376917571) (lf 1026920777310109750) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 15638241481) (lf 7453178237092054122508) (lf 15638241481) (lf 15638241481)) (node (lf 3408249) (lf 999900284157935664) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 125351036780555) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 837764092583575592) (lf 12013854883) (lf 12013854883)) (node (lf 1495254455284244554) (lf 119854821228620) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 1693419988264583272) (lf 118759605043220) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695879) (lf 954865384912748602) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 1053968763756265512) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564360392) (lf 5682272789415183171592) (lf 14564360392) (lf 14564360392)) (node (lf 3162407) (lf 8560181047596826542106) (lf 3162407) (lf 3162407))) (node (node (lf 47830836387863) (lf 1053967664244621323) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 100063611633716) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638241445) (lf 999900281473581064) (lf 15638241445) (lf 15638241445)) (node (lf 3391829) (lf 8191147093527231856678) (lf 3391829) (lf 3391829))) (node (node (lf 8043618172539944263818) (lf 85769960357916) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125358554284226) (lf 900822185827434554) (lf 125358554284226) (lf 125358554284226)) (node (lf 7315742797) (lf 7305658327697637818380) (lf 7315742797) (lf 7315742797)) (node (lf 3383707) (lf 111063426596938) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926082057) (lf 981879282806915079) (lf 40134926082057) (lf 40134926082057)) (node (lf 125355869642914) (lf 126450682724392) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 1053958869091172436) (lf 14027448523) (lf 14027448523)) (node (lf 3350935) (lf 720658406570197014) (lf 3350935) (lf 3350935))) (node (node (lf 9731940489) (lf 1035937874518523976) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 122060489244826) (lf 693629112224530440) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178801) (lf 891813892027105312) (lf 3178801) (lf 3178801))) (node (node (lf 819742003734659206) (lf 83566373699608) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416630936) (lf 125351037075508) (lf 12416630936) (lf 12416630936)) (node (lf 131407277777095) (lf 972891877848776712) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440993) (lf 7674737338654227218470) (lf 3440993) (lf 3440993))) (node (node (lf 87971467575444) (lf 1026906483658752028) (lf 87971467575444) (lf 87971467575444)) (node (lf 927851487757353094) (lf 954865383637680186) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911023) (lf 8191246158425383026700) (lf 16040911023) (lf 16040911023)) (node (lf 83572212269080) (lf 127557845844072) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 614411) (lf 9328754740) (lf 614411) (lf 614411)) (node (lf 127005875364007) (lf 1026922976333217832) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448521) (lf 1035953266674679908) (lf 14027448521) (lf 14027448521)) (node (lf 3326221) (lf 891813891356016662) (lf 3326221) (lf 3326221))) (node (node (lf 1812127763) (lf 128652189450316) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 900814491527741484) (lf 11879702701) (lf 11879702701)) (node (lf 14966964382) (lf 828752500516749320) (lf 14966964382) (lf 14966964382)) (node (lf 3440955) (lf 1044953871544025120) (lf 3440955) (lf 3440955))) (node (node (lf 88520954912905) (lf 1035911484024455192) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309487) (lf 1053967664244621364) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273498697) (lf 855765302456254476) (lf 57731273498697) (lf 57731273498697)) (node (lf 3441003) (lf 12752191530) (lf 3441003) (lf 3441003))) (node (node (lf 12819095707) (lf 900805693153017884) (lf 12819095707) (lf 12819095707)) (node (lf 128107132035271) (lf 1035937872303718472) (lf 128107132035271) (lf 128107132035271)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947)) (node (lf 85765396856843) (lf 1044957172092174430) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 1138823) (lf 9060122664) (lf 1044953874765250640) (lf 1138823)) (node (lf 88521290481808) (lf 1053928081825906716) (lf 88521290481808) (lf 88521290481808)) (node (lf 99740291179273090748661770) (lf 116554004594764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 7305658332095684329492) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 100060658843659) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 1035944469373550632) (lf 58827831894059) (lf 58827831894059)) (node (lf 14564368595) (lf 8559919828922833928200) (lf 14564368595) (lf 14564368595)) (node (lf 3244315) (lf 7305631313796454940698) (lf 3244315) (lf 3244315))) (node (node (lf 83418980840614172431630340) (lf 8053768203) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1387172460461588500) (lf 981879284820557868) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15504007331) (lf 855780695350837256) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 8191246171619522560036) (lf 3162443) (lf 3162443))) (node (node (lf 87421711769747) (lf 981868289704280088) (lf 87421711769747) (lf 87421711769747)) (node (lf 1859779) (lf 8634031089679745056822) (lf 1859779) (lf 1859779)) (node (lf 61030211084331) (lf 828750301761896460) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506553) (lf 7674737344151785357360) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483200005) (lf 128652189450280) (lf 2483200005) (lf 2483200005)) (node (lf 29139809902627) (lf 94563771711528) (lf 29139809902627) (lf 29139809902627)) (node (lf 1495254455284244492) (lf 1053968763756265548) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 210014640652382) (lf 7674737328758622568468) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7600842271574581133446) (lf 1026922976333217803) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068532859376786292772) (lf 900814488306352172) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311240331416) (lf 6493929528659879837704) (lf 119311240331416) (lf 119311240331416)) (node (lf 3309863) (lf 8560027928508030550048) (lf 3309863) (lf 3309863))) (node (node (lf 84022336846697872777953286) (lf 1053968763756265483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 1035930175722176564) (lf 105015642841239) (lf 105015642841239)) (node (lf 57731273482279) (lf 936853185225162760) (lf 57731273482279) (lf 57731273482279)) (node (lf 3359063) (lf 909828290939273254) (lf 3359063) (lf 3359063))) (node (node (lf 18143888236557) (lf 774704903586414620) (lf 18143888236557) (lf 18143888236557)) (node (lf 47833655337027) (lf 954865381221695546) (lf 47833655337027) (lf 47833655337027)) (node (lf 7315497005) (lf 118756651384844) (lf 7315497005) (lf 7315497005)) (node (lf 3506559) (lf 127556101013608) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79791760605869319544422404) (lf 1026915282369413164) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 900819985864507432) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893198023) (lf 119854821228630) (lf 13893198023) (lf 13893198023)) (node (lf 3383707) (lf 972865490508840982) (lf 3383707) (lf 3383707))) (node (node (lf 10805715081) (lf 109960223457352) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 837764093791649836) (lf 11879702695) (lf 11879702695)) (node (lf 1826911) (lf 972862191034384392) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 1044936279357980704) (lf 3375413) (lf 3375413))) (node (node (lf 18143619768329) (lf 1026904284635398168) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515672) (lf 1035944469373550644) (lf 1515672) (lf 1515672)) (node (lf 131407143526567) (lf 1044953869933412360) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 8560199068592405823526) (lf 3375461) (lf 3375461))) (node (node (lf 1302559) (lf 7379517370382741323804) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 1053944574500323386) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040927441) (lf 999917873928060940) (lf 16040927441) (lf 16040927441)) (node (lf 954846693215076376) (lf 936857586895552582) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 1155085) (lf 5771788299) (lf 1155085) (lf 1155085)) (node (lf 1035927981531652230) (lf 109956263641128) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839167571) (lf 720652914045222924) (lf 5839167571) (lf 5839167571)) (node (lf 3260687) (lf 118760007712790) (lf 3260687) (lf 3260687))) (node (node (lf 12013707411) (lf 9329115212) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1026915279751970860) (lf 3691421747) (lf 3691421747)) (node (lf 23623090208) (lf 8191093033839028895752) (lf 23623090208) (lf 23623090208)) (node (lf 3408193) (lf 7674593222366639472676) (lf 3408193) (lf 3408193))) (node (node (lf 119307280490633) (lf 8412535036313332006936) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015844192414) (lf 8486340043499488362550) (lf 105015844192414) (lf 105015844192414)) (node (lf 57731273269289) (lf 972858892767887372) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244399) (lf 14497071146) (lf 3244399) (lf 3244399))) (node (node (lf 14966841503) (lf 8633977032190565351452) (lf 14966841503) (lf 14966841503)) (node (lf 128106595147913) (lf 8486457146985404858440) (lf 128106595147913) (lf 128106595147913)) (node (lf 811059) (lf 8781343814799604269076) (lf 811059) (lf 811059)) (node (lf 837755301926486044) (lf 8781560015069509140550) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1204363) (lf 102258474024971) (lf 8781695136252470034526) (lf 1204363)) (node (lf 2885984291) (lf 981870488727535644) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 116556286296140) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974935) (lf 999880487445282836) (lf 974935) (lf 974935))) (node (node (lf 1302673) (lf 1035927978913873974) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 126450683002920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232641470487) (lf 6124985639985762959368) (lf 52232641470487) (lf 52232641470487)) (node (lf 3391773) (lf 828753601236353050) (lf 3391773) (lf 3391773))) (node (node (lf 117108525703317) (lf 1035947770391609434) (lf 117108525703317) (lf 117108525703317)) (node (lf 1396180759362289702) (lf 1035922480349102124) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 59930430971941) (lf 972874285662470152) (lf 59930430971941) (lf 59930430971941)) (node (lf 3342667) (lf 8781650068370359042084) (lf 3342667) (lf 3342667))) (node (node (lf 120407060603027) (lf 85765396955164) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 100063611895862) (lf 14161633475) (lf 14161633475)) (node (lf 13355929156955920744490) (lf 7674566187574735667212) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375485) (lf 8560199074089963962416) (lf 3375485) (lf 3375485)))) (node (node (node (lf 319495) (lf 94561490010123) (lf 319495) (lf 319495)) (node (lf 55528894308389) (lf 1053936877918584872) (lf 55528894308389) (lf 55528894308389)) (node (lf 6376005711) (lf 1035944469373567060) (lf 6376005711) (lf 6376005711)) (node (lf 3162371) (lf 8560226080294565445652) (lf 3162371) (lf 3162371))) (node (node (lf 3288473613) (lf 1053944576715079738) (lf 3288473613) (lf 3288473613)) (node (lf 11812577444) (lf 981879282806980652) (lf 11812577444) (lf 11812577444)) (node (lf 1558297154224275482) (lf 7453160220494521352200) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 7674593220167616217120) (lf 3162411) (lf 3162411))) (node (node (lf 87421443301523) (lf 128650914381835) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802505322647) (lf 109956934729780) (lf 135802505322647) (lf 135802505322647)) (node (lf 61029808365639) (lf 7453376393276635529224) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359067) (lf 1044936279760633894) (lf 3359067) (lf 3359067))) (node (node (lf 1279039888305635340) (lf 8633850931400998748188) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98530627489893313900199942) (lf 1035930175722324026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833839) (lf 972874285930905612) (lf 61030076833839) (lf 61030076833839)) (node (lf 9060319243) (lf 999907981276201030) (lf 9060319243) (lf 9060319243)))) (node (node (node (lf 900803498022609030) (lf 94567329103916) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 56628540203047) (lf 1026920777309929512) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 1053968763756265558) (lf 16040714439) (lf 16040714439)) (node (lf 3260681) (lf 828753600967917590) (lf 3260681) (lf 3260681))) (node (node (lf 14027071633) (lf 5771984907) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 8486340038001930223660) (lf 16040452263) (lf 16040452263)) (node (lf 6376054815) (lf 6493974564656153624584) (lf 6376054815) (lf 6376054815)) (node (lf 3506485) (lf 7674737335355692335136) (lf 3506485) (lf 3506485))) (node (node (lf 101715094462613) (lf 774702703892070424) (lf 101715094462613) (lf 101715094462613)) (node (lf 172627285327898) (lf 125351037157428) (lf 172627285327898) (lf 172627285327898)) (node (lf 9076870068535266394310) (lf 5534689831825006821388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424615) (lf 8781587019075087368230) (lf 3424615) (lf 3424615))) (node (node (lf 2080595991) (lf 7379535384781250838556) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 981886981401952314) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040730801) (lf 828744804740546580) (lf 16040730801) (lf 16040730801)) (node (lf 1035911486507892760) (lf 118760813346890) (lf 1035911486507892760) (lf 1035911486507892760)))) (node (node (node (lf 81000833945388945089052676) (lf 125351036878859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727112241189) (lf 1026930672914726952) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839151171) (lf 104463940362266) (lf 5839151171) (lf 5839151171)) (node (lf 3195157) (lf 8191246163922941165590) (lf 3195157) (lf 3195157))) (node (node (lf 14161207443) (lf 1026937272601968724) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 8043735273822407524396) (lf 3691405347) (lf 3691405347)) (node (lf 1859683) (lf 7305658325498614562824) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 118758261997604) (lf 3522881) (lf 3522881))) (node (node (lf 119309428072601) (lf 8043681219631762702360) (lf 119309428072601) (lf 119309428072601)) (node (lf 2621488) (lf 8043681236124437119030) (lf 2621488) (lf 2621488)) (node (lf 66527500509225) (lf 7305586270103599759372) (lf 66527500509225) (lf 66527500509225)) (node (lf 3482023) (lf 1044946171204288554) (lf 3482023) (lf 3482023))) (node (node (lf 2214830105) (lf 981870486714155036) (lf 2214830105) (lf 2214830105)) (node (lf 15638143177) (lf 1035937872303800392) (lf 15638143177) (lf 15638143177)) (node (lf 2023635) (lf 828750302298767380) (lf 2023635) (lf 2023635)) (node (lf 85770967367708) (lf 8781587036667273412678) (lf 85770967367708) (lf 85770967367708)))))))
set_option maxRecDepth 524288 in
private def p32674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19348ae5155871245528b4c4dd18a943e687c8098a1b70b4486d51678e0e1c663ce8718a2cb00ec04c86710f36196402a800521c943fe17880b68e13026487f81388ceb026433886750f361e2c32c870900a6001c1df442580ea10928b1c04705ae02da040c02d0101458632e86c2a2a703142219152a2bb10ec01d838922b9457e01d915d87ba0f028adc0c5089214f48a95159813219d432e80548cf719ec04c44b1893612c28abc03b02ae04e28aac59b08311ca632e8728a2a70a341ef864980761922882c6710131439686e82628f071e8c3c185fa8d6f00ec13e803100a11a3e0ab80c305020b3401d868f0e921adc130800f000a4392347c03b0cc21a3c88250f9a1f2099a874c015013243a432146c58e921b120a5c04502951c3e379870e8ce719cc04c5151a27a0e12878c22921e1453e0b88356a29b00ec05d807d00a6452e32e8668a29311f426c84bea1a7011c869514783de451616c8378853701b414d4291a2660a4435e8794a267182c899514385ce0e128a0c7b10ddb1e8c376472b8e561bcc33743cf809211441c883ce8cdb1b143a4866ca27f034c15e82f2810f01c406982bd010d44f63c886f8a2770b5c138462f8c5e44e631a878f0f461e8235ec77f0d7944de04f80ab00b9194e3298732a1a70b5c8695135a11213da899c6150c5d44c63d887418f461d02897c61b0c5e0c7c141837e8f231e4c3c846798cf20262397c7a30e5d42d630882f906251bae1bf90b50dd544b630f84dd0c7544ae17c8310a2530bf41ae47ad8f5e1eb4862512781ae058c02e512588aa02da891c46109d944861148248a23b184417c911c8d6b00fc33b86b50132170413446c1853a026487486c08d7f1e6c35f46b38f161aca32ec78b0cb9445601f82812229447e01e809921fe04f288ec311213e0d7288dc7af0dd5446606f8216a22f184418890c30c5d1b4636086d105d9445601780508ccf1e7433350d9a1b20bb2823c5fb0c6a411c3c051138cae18ea884c60b0cae4312358c06d007e0884884829d0d6243f63ce86c0a1f343f435946af807e4422327c071010d193638780990c9e19ea320c6af0d6e190432686590e1a43e2888c6750131192604c86710cea190432486590e1243e687c8054a21f02641e08675221b1e2c384510b8d6e1d2438651098442098a883c38909460f1a882c051000604da368c79d0da1440e03a844f016d440687f8098a1f743ec04c468b8f161a2a87fc68b21fb1e2c33a50fb8cee41cc09b46d58c9a1b5287cc007078143de2de8ac28d0f1e6c3434645807a191287ac15100b943ce01e80310186055c86bc0510132435c32c50f185ba011c19482708d331de434c50e1a1c21aba877c1df026d43b63cd86aea1d7010c02e46958f3a1a52382c79b0e0943a63ce8672835f01cc0d750e7813e0bca322c0ef013219cc33a86450c921a54345819509b204e2346c68d0ef21ad2872c13700a2438e34390e18f36196233fc79d0cfd437e32686b68edb1ec43d1876ca1bb1adc04c864d0cf1436e1108260a1b3026436790d78f3619c286ac04705ba434e114827080c7010c03150d18c2a18e4867d0370c594336024839107a5432e0148248a19318743cfc6390caf1eb432b83778f3e18d20d8c07303610dd61bb80b106e91ba605983788cab1954374509fa13e1baa118c22f04621822329c6530f2d431e10084f6a18b185431d5095a12a1baa861c78f0db31e8c36c46518f22194437c837ea1830b8c1bf47278c821c9c23650bf81be085285ec623077a129a85dc1f706f202d427750a98c6a13e485487a0a1731d4432986fd070142de833802aa16b195c37a50b38c4218ea858c6f5215f081c1c050ad8dea1b8e3d786e2a1571cbc854c7a30e99429e1028380a14b0834851c11f039d1b6e36d83810ca21be2850c7ad213f1ebc36b509d862641a631a90690db518c63058630a13704c419047858f0a17ea84cc6a10e631e4c39850978e5a1cfe3d7873ea12b1ebc3c6509381ba0bca848c6510dce0c8239bc7af0e6d423e3c986daa11b18b4845c4f521131e443c9874ea10f188418f50858c1e11dc2485083804e0eaa840c22b06d541fe02180d900b9102e021840b00c5415e1cc9056a0fb353c1ed8d42a0f70bb4357879b0d9d41e604f80a309d141de02483cea0eb1c2c839c7790d1941c62a685530c1141be05480af005541b6306852920d718d43ad90698f261e92833c22b045a1822832c04908ae0f3a831c461016d41860f584e8a0bf009c093417b81ae010c0bd805c80bf035c021817d0802017a10cc09d01560852109c219013e084a204c0430812018282ec0b10429416e02180d900c14166021840300c1415e03a8457083d083e0f5820ea0a301d41c9905089d7114402483e507220f42273c4eb0166139a82ac04301b60ff403050538086036c1fe805ea0a3113c20f504f8c6a0dfc3d087a30ded413620885af209712f4824c6350e7e411e3d7879ea08b182c317852320871e3c3acc7a30eb1410615b903f8c6a1b2c3bf87a6a07b181c2ff81ed03de0d1a81dc411098540e631c90378f1a40d63d787aca067182c30c8630a063180c2ff85650abe0b7c138502f8c16186c318502d890a121c015502b8c1618c42f98310a0530bf41ad502789b2409623e84bca04711a4810462d8c1618b2810c3bd07c5) (ReplayFast.packedGroup 6 0x5e40e7436186ee0be488d8360a4330be41b0520980de01b4904476f8f221dba90bd1390c61485690586a0a42701ac0349211840a06fa907d149241b1d0c905c7910c614826281859ea40f11e42615205807e1c3488690df240744440058262a40301bc2238752a3ff01c406880b69d570e441f390769c9339240ef91fe9c9339240f18eaaa3ff078473c51fd87120f7c8fdc3c123f31c9c02a51f783d6037c3bc51f5807a128c3cd9075027947ce019803d017a47c43c586870cc947c60dd807ca2bf144c2d250598e4e014a0b1c0fb02c51bbe0f680fb0355141e29c85c488f70b64179429f81b2416208bc28122be0b44110803b00da00bc88a80e70cb2196c31f90ed0d7e19fc86d86af053e189418d8507223a0d7408b86ef08f61dd28f7c52f075a0ec41ff849ca3db06ac0d78103099947ae0e58212a3d3101c03251858a3646121cec45309dd0e6e1ce839b0c11479e1ef853d00ae43868708262a3cb45541d551e388a20f428f0d0810499477e10e86b721c209828eec3e907a1476e02281f3016d47668a5807ea3af474c1bc51d585a644428e9c37b23a30c141b551cf85b207dc8b6506383ee418a8e6c5c9016d46260f980452311472e391842ea3930cfc19b8608a38f11741eb4703859a14ec2e2438f871e1c0a831c2e120c5471628685aa8d031a0433451c38cfe04528e0c39108ba41da336c02d017619b28dfc2f906b546f62008062a377114483b51b9862246de36c86f706fd46d61f49076802b04e48398014a367114423951b1872241da8d7c31906a146b601483aca3571d4c33d86590e1e01548d4c007077d41ee83d8262a34f128c09e51a5819a1b428d1d081049146860ba90eaa33f0e441eb519d8542022a8cdc45f07a9457e06282cb0546457a8ccc2e1232f117c05b519585c20de28c9c39107d20eba8c8d06b0a4d1b4616586d0a31f14bc1d7518d8e7a17ea8bdc0ef03b219a4332868b0d2604dc0c9831922e70d641b9517181aa022a8afc21f00620a748b080508cdb01f4336829ca2b718d48abc6ff070145561cb83950c11454e02890e321dd4536170837aa2171b8c36b510785960a8c10f86d18da20a720b7c0d702de43aa882c7890ea213d287cc0df08e543ce3928788a1cb03cc0a447af82ae43ba1a5c3d909690d0e1a1860106951eae88583c08c8b078432247a9807e43923d3c03f21f11ad616a86b48f4b01bc8a947a3859a456a326c4430c99190602086408f43076c879479d80de45523cdc445220d1e4e034914c8f17076c8bd4787809245ca3c2c04922e11dfe0ed91568d1f076c347477d887a457a040c06901011ac616886b080ab00ec02a40518076014202bc03b00ad014e01d805280b300ec02c45258c1a1492293c60d0a4d064e035819284c300fc130429d80da0a720cac06b03290f0e02083c2878301041e0407d80d201f220bc06f082d0efe02083be878f01041e343c580820f12132c03f04c909a601f826884c700fc1314267807e099a09ec03d027904e601e8138827700f409d4137807a04da20ac06f082901fe034807e810701a404143158c220c52189c61106250c5e3088316892b183c24a44938c1e124a188c61106210a7e036829e883301bc20c44918c1e1242294c60d0a51148630685208a471834291405d808a01723bac7930f091d7e3c9875e8e771e4c39d47118f261c42373c7930dcd1d6e3c9875a8ee31e8c3c347218f461c82364c7a30d911a7e3d1869e8c8f1e2c32347658f161d92340c78b0d011d4e3cd91048c7f1e6c31f47178f361dd2380c79b0e2d1bfe38086fe8de31c0437846e18e021b82366c7010d991a9e38086a68ea31d4c3a847458ea61d1239ec7530e791cce3a987328e4b1d4c39247158ea61c52352c7530d490e3e3bf838e8ed71dfc3b847618efe1d82391c77f0e451c4e3bf87128ebb1dfc3ae464b8f5e192a379c7af0ed516e637985b88ef71bcc3be47698de61da23a4c7490ef51d9e3a487668d5b1d2435646438f3a190a355c79d0d5518d63d586348f131ea431a47878f4218d23c0c7a70c691dce3d286348bf71e242fd47038f0e17ea325c7810bf516e63b985b8871f1c0c1c740158c960052323c6470029190e32180148c7f18fc00a50db807e436a877c0ef007a43ba8c5c0cf21d544ee023913aa257184489551278086449a20fc075083d0236038808c811701c40454271808e09c2210c0750841108e03a842284f3011c13c4275808e09d2139c04704e509de023827687a301241e84147808a051a0a7c045029d01960218064811301c40444149808a05220d6c073035906ae03981aa87a701241e943d580920f52832c39920c9102606d8408a3130b848925187854209228c2c51900551b2e3bf86caa22b031488a4e0583ce0536022814c82c701140f38163028d36766ce81b7036a35ca6cecd9d037238128c1c27b05d943d6067804321e9460629783ac87af01241eb517f83d613ba8bec4dd160d1c7e379871e8d271e6c349403580d202fc157803500f945ee0738153026d45e603981f122d945de114824ca2eb0504082510f8452092a33bc3db221d01860218060813319dc04c517387ee01828b8c0e108a202da8b7c47d209945b6070877988a602da02ec15d00b91a0e3bc8682a2d70a8417647278e0a1962338c0990e4e19c2326c03b00de)) (q (ReplayFast.packedGroup 6 0x35541ee9000a6c3012402283dd1cfa055c770425f8d6e196412f8752a3730bdc8dc4ef7808e010c6818ef7050e3caa36ec6dd06214d7e057935d815613ba9adc0431aa94d5e728935719460114021935982a632e29abc0451ca2010c6704e519ca2055c0ac8dde9ca337fc0aa8e508d1b09a4346813ca6ab006409253538156027410b5351808a010c6628ceb02a632aa9a7c0431a75407e8038f651ea614e47b35007a03e401429d9006a03f14f42a2901ea69b42cc9a5c37f26931bfc3dc53478342073a3e8c2070fa14d160ab81591bc14d0e024804707be0a147a7534199ba0a0c66f533f850a0a3475c4e279c4e32841428e12a67b4ae485a533b808e010c99d933d19eb3bdc1428cf4a67b011c021827f0516340a99dc0470086354c7ae827d1e354ce6023804319f63c9c1438ef4a66f0a0413e8f00a66b01140218e711a56055c769533384fa354a998c049008e4cbe2858564a65b01240218d2705023e22995c01b049942f6311918d21794ca632f870b07ba0efc0038052a64f0b343d446418c82098a992d0ad07014c8e08080f7039d4c861828366a63f087498ec2d504c54c6e0678064a633117c1e853178aaa4a8a98acecb05023b02989c5d10a26157a988c0a30142174a987c393083d4c3606e8214a61703a40dc8194a6130b3c05f9110a60f08c41385305807a078c33c415b82b60522981c2d104d14c061d683b10936103297fc1c912754bf60678060a58301042a282e980de166c11082e904c64b0435c42e985d21b1e14e86c725831dec2e242e985d24b042e252fb840e4be691091328b47116c2d183a108414bde3c0876b0b394bd60238273004202da979c6170c5910be2db842ea5e316cc97845218a06148295ec5f10be64af2978c5790a411db62ce876d0c6d4bbe28685a6a5db16dc03d84378f021c8c21b52eb89b612f2974c3a500554b9e3088f02a5cb3c8479b859b1e814b8e12c8f3ea5c31dcc8478310a1c3438402a52df8c16485a96ecf751b920a947c852db80ea01cc26852d9871243a296bc02104e14b5693d84f68bf717ec399849091cf16dc47352d38b7618e26f5cdff1bd606dc6b652d18f1e1b6485a52cb80ea4b2a967c313259b1b843cc8630a59716cc2d78857238a216a964c0710042093416252c780e20b0a36ec75d0db94b1617b8312a587041c0e952c18e9219e2496c92d106215b441a492d8aea15ec49641c1838218d26ddc2a9054636ea781d069225537f63c786d92255368e6d182a51e05365628185229b0f361c6ca81b7037237f26cacd8700e235a40da8d9491cf01d42d885b511cd4afe20884bca3fb11e424947d780ea01cc8fe47c78f8e4afc3e781110fad4afe086810b10e51f1e3e387f1021e1ff284dc62721354af624992bb86264ae63708734a55b01c403981d0a3fb120c2694e9180420922747c0a5003e053a6c2c07100e63a3c6f381bb1b0937a63c0875d0a41361e03880731b0e3a440dd8de8a123110c8fe48ef80420932473c8ef238a239a6ccc07100e6362e6cc8d8a9c03186c95c4d99a55a38040dc8d989d2b42443d94d8b9b163a526f6c6e11bd94ae61908631256f19543cc52b589b612fa959c02d00a6452c04052b18222219a6c8c1bb036a3642957c7750f6548ae9158772a41348242484ded8f3218b26c5cded0376362a956c1b5036e35ba955d0e3026d4aa616b92a2856b184436c8771056a0c5a864c5b10b7a4322953c5b1052a0ddc88d835aa54b1d3427b52a3845209ca8b3c44307120f1c8b38418a54300fc10e863ea3bb0e448ee529f888e0e242a283c6a53b15141e2529b81de1c2294cc06f088a1d4a94bc28d1e7d4a5630e8638a52703740f480b6a52303740f580b6a0570e0437b86f90db21e44815528f8f5a1e32946d0430c594a2e2818526a51302dc943c07306d54a1689c902ea0b341641df5131a26212fa941c0df01a235d28fcc43d07ba47e41e252818b36441a93fc02d085201fa0c9c1df01de064a394c72908d949f68a5807ca4f71d443c45279a0a235ca93bc2dd04e149d607380ef1ac149ce08081b0a4e3190c32d526f8dee0e02384c03d0e1145868b0829aa4db0a94935c221053549a628a92678c521822932c2cb043e0a8c14e5263889614e41e0526183da03ec0a7524d88ae4932880c1db220204ea92fc37906c6475a92ec0d30115496e84786f8a4b340bc81b863aa4af1404291525588ee124a927c477249d494e27b92518ea21eda927d12d09261cc43d9493b81ea06aa218c431127549361cc83d083831a9c0e0524b8c221e02924c393075548263998788926f136c27b492b89061272218c4310f1e48a2474c5ad241110c64808431125616cc47449018c161dc2468c72f0eb214842fac5f50921131627284c4886310c447448858b7618da218d2290f1e1c8492489010e5e12442fc86d900de01a4218843508d216bc468858f126e1434298823506222212924c06f00d20ea446888e908d210c2923c4dd09ed491617b8320a4871e043b5859ea4830e541d5523f89ae431291ec50d0b4948ee3528788a4731d3427a52378342133a91ad0890c6148ce288802aa463136c260522f8e6648b63cb8630a4571cc424952298c2a18c2913c78f0c614896288850f0055488e24184cca1ff0bbc87f5221a27a0e0290fc11f0939487608881c0a437) (ReplayFast.packedGroup 6 0x1a1c3bf8db500da045c653875308fe104c284838e9c3302740444e1180920b341688f689bc318646a3c4a70e7a48b26a1c66700f933ae056809d05e5338e27984e8905706ec4154ca780da0884321482b817a01fa2b3c3d91c7a010c0248d411a4e159c6a1817f19c613cc6754567808601241ec84b51a85097e6a383d9015e027400e8e230756126c12f856707ba0f7c2398e3e8acf010c1ec801d0756126c057809d26d611cc653425f9a8e0f6400e83ab09360eb4711825f0ace02bc04e80430a5e38e40bf8473105632742798ca69057011c02283dd1bc2386470884a3105538e61a58d469c6f1bfc1bf4e2384be351c2b380ab013a01249bf8e231c6e13cc9ba8e029c5b0984715c15106320d4a711c25f1e5a351a38ac29520510f8e899871507c5388637083169bbf00741d5425f87b200741d5825f0086351c2b38049008e011424d8ca31c56377c70a83df094638c47118dff26a617940a893831c41388e0228ddf0086328c0fd815703061f6212fcd470092010c12f849b194638ac1ee8e2c84bf010c6a3856707b2011c02280391c46112471c8e2d1a5639c479c83df03c6128c7e58e7f1e163c3499a8ed3006209f406180510cb21c14343813b0efe0024008825f078d38e62b38e230086351c1ee8ca31e1613cc6704e239a8e159c0248e2b1f763c2c2798ece905709f44154d478ace351c9bf92cd1c72388c055809d26f64d82711d2cd1c4601247fc8f1909e63b82711c047008a0f747ad8e851f42388c9c1c4490072078c25187c12703031414082cd0ea61c2432c800300a14dfe1ec8e3d815e02742394e3980924dfc71c83dd1c794dfe0218ca8a59b01249668fbd26c70f747e44d478092010c2f385e326ba3a5c83e8d46a6bb4d549ae5361808633a42798d4ea6bb0124021907d1aad4d561ee83df202d4d1611087a88d5f0b44357533984fa477a995c31906f54c369479132a59b010c6964f9b84f64c9a7b8c1a126413d4696690b49e5b126c0bc93549e3302ac04e937a9df31e3c36c92c49dd301240238f509d2f3fe41f090029c4b1e3c3978494844b0894111864a8acf010c2b38e2526be32aa720c70b221a41cc88880090271389671283571c4a159c021817926be355271ac5030b5a148a712c3d90086159c6e78d2c9c2f142c29847158e2a1e5a3dec205101d159e2b387bd07b24dcc74b47bd8f7a15ac2748f171c2d388e0228e85015602740a88157042e3ba270bc7bd09d2011c00d8e170a5e093270bc8391c2e09f41438f5b0bca3cb270bcef91e320a042f28f068f7b159c74b84e90f7a0f649b983d9015e027402484731ff11ef61ec8e970ace4dcc1ef80af26ba406a2b3c7bd0ace0f7c9af8e468d031b6418b4567815e02ac02486808ac7159c2fe85628f7b13a43de856b009238dc2f28e23008e385c1408f708f7b3a5c27485e11f361ef49958e108f7b011c70c80451bc215ac13e8e351c4a1ef441c91330bb21e5c720875108960b543d084fa9c6b38f40238e19059a031410e827d008a3784055918f1c0e4d1434786b70632196471a90ed229a098c2a28e40a31f02ac04e93749f37011c70c856b0a5e384413e8f7190723c5e84591329d2f13a40248e971c5a38ac1ef85e11c613c2e0b993529d2f13a41ec80af013a3a5c2398fc89d2f0f646e74e7f803a463a3e6d337267113a61ec804908ce13a47de87cd1c56373e24d84ae8f9b13a402484670086349c7de83e1008a39bc234846b07b202ac0838155005e039c3e6865b0cc2199c33f86d51b9e371473f8e9703064c340d98ee3822a123c2574e9788ce0124274834b1f7939fe02480471e6a02747c4932d059a46741764dcf80860124693802f015601fc04081b303763b3c98687d59ee20a947c447cd8086012469380451cde05547e080471e6a1adc78586838a5e4caa274c46700920114274935f1cfd13a623387cd015e02ac02484e90d0313bc71d44e987b211ac2348467269e13a43ea84af091e05fc0a8809d009200bc073935f1dc61a046e7868303660222341c04700923d4c01780ad022a1a0c32f86b7222a3c5c89f8f9a8d0306ec3404d8d9b1a3a5c0dc8d9a9b1b06ec0da8d8c8fab02bc055936089d31f349a783e108ce0f6405780ab0092011425a93631cfa38e4274815512561f943ec87d526fb44cc329c65321091f36055809d0f9a4dee0b882168f9b02bc05587cd02f24d8627793628f9b041c9a783e108ce0f6425a93610fca1f6430c91330f1e1e3436c87370f9a0c4c2fc84a6a6f301240228e5302aa380a9bbc7bd0ea54d9e30a8636a69f119c675c04300924d7c6a247bf899213b2233c46726be4d9a233c3dd08ce11a423583d9015e02ac0228043007217542f184ef1aaa34bc6628d21096a05440bc817f195633ac07381db0f7e4d3c6ae82cf21f54d3e05680ab06320dec9a7537582fe085a9b9c17909694dc61c48414a537077c94d52d18f1e332e36c8310993708fc8954c89a5a244ca643cc87193a320c0db8c9a990f321c64481b91995321e0dd81b5190d4d5e055809d02a2085c9ab468180fe1a0408a536f8f821c229b6c0490086349c1ed8d30a6d701240218cad07b63292952c72f254947ee009800523f54da6024804319da0f6c6715357808a010c9ab53678092010c9b2900507c235129b2c3dd07b6356a9b1c0490086))) (q (q (ReplayFast.packedGroup 6 0x128c9af8d50863b095412d821902fe054412f80e7022e041c1ec80af013a011c021801d1c7a0eac20f848f076e340c67381db063a34741c782cd0192324404481cf0992354422484a326dd0c761ec801d075a02bc21083b70a1a38f412a80ad00860c7464885e3227e14c21dbc11708d2237425184e8863b0f6400e80af04b60eac247841f1c7a095410c817f02a2045c12f8043063a0e3e01984b901ce339c0ed81bb022a19f434386930a1206546a884c919a90c7612a825b043205fc2f18ce326d1095e0ed80c90e1109569bf811707be0f7412f802f04b608640bf8151008e1a14061825504ae3d741db80510bc61a0c77b425781860f7401c8257063a0e3c1db86b70f750ede1ec802f01ce196c33f8c7a871f0f7c1ee802f01ce0f6499d85671e350c7601c825707ba0f7c3418fa3057a33aa12bc1db0186039c88a8281059a196432e868721da1dfc1de83bb240509561ee83df063a09543418dd484ab0f7c1ee804704aa1a0c7ae4255837601a4061802f07b200e400d838f00a209543448667230e01f212ac1db018600bc073878b0efe095c12a83b7077643a218ec0c307be0f7401780e7008e00e43e6831d1eba0ee478d47cd81860f7405780ab008e36c46d286b70cb21a1c28484ef1ba50c7606183d907ba00bc07381bb0f9a324c18e80509927178c77b47cd81860f641ee802f01ce00e41dc838f222a1eee2f18f04871f06ec1c743b980d20ee2342c3d907ba0f7c01780e7008e00e475f8eeb0d0a367c03480bb0d063ad41dcc21d07721adc1db92708d0b1a143418eb48d0b011c75f802f04fa159e10e85668773087413e806901761adc32c868721da4a8409c83b90126098a27dc72f0921119e246860884b7045c233825b0946245212dc11708ce096c12f815507ba041c02280430fca06140fd90b909f5193e0fd84fc88cf045c12d83dd07be119c25184a52119119e12f825b02aa045c1ef83dd020e011402187d9226606143cb81fb0ea213f212dc25b07b202bc04e8473008633a46718d4e84b7045c9bf935d0d0a097c073825b0086353c21e80af015a02ac04e8039042a06cc2338d390c9e1f3418c837306b21eec04c87090d32128c9ad819320c2068466b47bb80864dfc3dd8d4e8f9b045c9bf935d0086353c12f80e704b610f432780ab013a08542338685007243ec3ddc1e3269d1a1602380431a0a0b3416a8d1f0bb23562327c043019a178c68f446780d201ac64981c719ad096e021825f02a6096c674434b8bfe181c1a642198432097c083935684b705449a942198086096c1ec825f008a32e4073937f1a56119c344867f06964db400e83ab075a123c2978cef006e0862233c25b0086045c9bf8d2b04be011465c80e70a12119a1a5c25b00864dfc6958ce319c1096e08b83d9015e02741ee83df0696096c062811707ba178c2f08f8a8acf027400e83ad011631ec28e82a10d0a1ab4122425b822e0f7c1ee804704b6159c79c8fcb0d6e1a0c786456784be00bc12d80510ace179434187cc8acf045c1ef825b04be011c79f91150bce3e4212dc11707be0f741ec80af013a096c1a5c4731f95096e32d825b0bc2097c08b83dd008a39c407383d90cfe00bc00e83ab091e086610c811484b71964343865b04be00bc08b810707b2011c02280430072060c3dd856706963b547398f3b1b5e1e2c0ed80e71f8a110c1c4825a8acf010c12f8107008a060c3dd86590d0e196c08b83dd005e011c01c8ed31ce23ce43c581db01ce04e41db83bb04b7096c321434b8086097c083804503060d2a284c1e30827128c09c425b84b61d4a08bc5670092045c1ec80af013a104c7e083e108e63eea10cc1b30431104e2b381170092097c0228e6f02aa17847dd80c7008e3cd401c84131f7e078c21f85e31f121424166911526ee1962209c117009217847dd84d709d1045e08b85670092104c3278f990c9e097c2b38049018a366c0aa8db51dd20a0416686831e2a46bc8ef4c7b813a007404483ab036631ea6dac04907b238f474b4daf803a414449583aa9b3701240228e7c9aff0abc03e4ca783c604da327d18f022d104e2f18049231e179c74b41178ace012408b84131d92193c02483d9015e02741f084731dbd193e2f18ee48827097c0248117008e3af4083856726f202ac00c9115059a196435f84130366193c6cd8d8d03563b141ac926c8c9f097c2b381170092104c0d9810726f2011c75e91150cc21b541668281018a02748b5864e882701240228e5301ce041c9bc80471d7a445432d867f005e0f6408a848f1bbd045e9bf81170826159c12f815907b20124023804519c63d3c73d8f97222a0e3c7fc4c7b891e0452284c049008e4cb479a441399c6045c9bf856704be01140248e7b01ce0564061802f07b200742f18ffd268601441d5865b091e470a1c7c0e702b200bc18ec65b0cfe3b8a08bd37f0ace097c0ac80c3015602740248047003206cc0dd81b5022e3d3c6e68ead0c9e06ac1508359063a021c7898f7d0d6e08741689160863b006405581ab06b201240238f4f1f2e384488a86590d7e49ac7be411784be06ec0d98049013a011408b80891afd045e0d9825f0376012404e8047022e02246d7411783b6097c07381b30ace0f840da81bb02b2030c01780490072386463d8dd10bc636f470891150d1e196432d831d0636) (ReplayFast.packedGroup 6 0x4e9e3078b711dbe2d549c7c7890f021c943ae938ea72308d41625151a2a20b8c9d793a687070b8c1c1472d9ba637340c7872d27224ec69d093ab8b5e16b450053919b9a063c9c8472da7561cb29c7ce5d086a08d403b82c48e5b4e3c4e5920b0e594ebe11a82bea75b137488453ab840a183c30a8e0f169e2d2c2d69388a75312bc79d515182224af48a853a782224af49b453a580ea4ba29d1c1110c2a389431850999ba64262707c205242e18c43c787970d3e1d44908842d09f937de6fb8e0f036e35f29d0c60f1dc54dee1c9937aa73f142c2c48530a2a308148a8539d891606a42675257847e495a9cdc44f08414e6603b82c6a72f187c62793958c22485a952c4dd254a4952915ca291876318c08885b308ee48aa945d2bd25154e4e23b84faa723044495e9214a71f42144e5538d8c2a16cc90b5269860a49a29c5c9cf16be08149c4c4dd25a94e1e1cc845708414e163038366a7072dc47858b7494a3293c528937f8b7a4a529bdd06f0841455e8ab87b8a3a706b48e9537985ee11f48235377860a0dc41b25375849a0afa9b7c36b06ca07bc0d6536da6d644ca835c5030b5a41ac291536b85ee4b4297bc5030b5a4bda554c57f0ae62aa29b4c6810c614d8692884f4a6bf1dc43d8912ca6bb01d41c9802a8237046c015535781660dea9aac5f10c754d4e27b934f89ba31429a1c60b0c1a2dc299fd0cf0c614cee8679132a66b1bfc8534861803a235a3f6c7ed111a3fe443048d3803a234a996c60b0c222232994c619242d4c760f78378a62b1d0491c5151a2a218c2984c5f906214c0e3108638a5c7082c05b52cd8e8a1edc31b42198a0a185c10c509fa13e46fa965d133212a46fa861d0c32265483630a920d19a94b068508638a53b06d41c0529383da03ec0d6528b8c6249f63c786d90e5e3bda93dc5f90925485690a81bca4db1b6c962526b831e06f292cd02f1385494e10281c29f1f1b5c1884f8b9f163b1c2798f8e987b136c26e8c3c8d031a043c75243840a28a266ac47925d532e665c8cd4a433185483ed07d06fd482e81a912ca407136c8b451f989b64c328fac385227a18b23a5c73f0e9542268449132a3e3486484f912aa3cf18648efc4dd23874a3c31851af877a151a2d0c5050b7a16828cec73b094d463e26e8205230f494c89651618dee429a88ac7b92259433e89e90a6a133274c5b184dd040a494c828508da14e186483ed20b0df13be677c902ea0a344b45b14ff9840a3efe910902e9f43423c1894f9b8c16183c5ad4f9983ca02da7cbc78f22653e2600e88689efb18548224f698bc614c27adc2c70a5e17a2796c4dd16c53c660c3840103053c56088849525720c5a789c111037a426424a41bd840a06f2202c40507da158a786c0f5024d3c2e3068ee98b5a3ba277bc4930bf20c4a774c50324851dbe3b791328383183c08881c09dc7185490b4ee1a27244ca76fcb710b5a2dd2764c205076d3b160f282149d7f0b2c9604ebd8c42496275ac28523cd159e06485669d5b031c9944dbba67e4c526d1cdbb1b453a5e03493089d0b15d49714e7f818e47e2258c3f9096139f60f191f48a0f112c283464d818e1932255c619095539c6225929c9cdf0b649494e69806647c2262c47d09891e76221879c8f3701043cd4793805a1e4a355c1f10d5520ae019882a82b7079c0ad4e5d8b5a4a2a72ac1f7229938e60f590be8f1700f43c5408181760202711c5b7259538661c984209c2315143204ddf834213426e9c1a11b9b133c6dec60706d536d6035806d243136c622e8eaa922701bc4899027124136be12082b89b4b068463d4d9b845209c26c0c75b0a4535fe2b8823d0b6a495a6acc2d704ed353e012824c8ceb19d4000800d20b13526114827484cb47ec1324d1f8c0a159268ec50d0a61341618885f9092133ae062864099cf181c1a44641a3f61902672c2212605338e7e38fd50b363dd2255c4770955337e31483d299af18a4285855e997332e483e4cd59aae32e69aa8e969927044492746b7805a1ada648c0cf011131ee24184ce927707c449d48dd8c1245543e6c51700551eee30a90cf0c6d153e2a793188d6f02ec93e80508d5711643df468581ba085a341c1f306f519f616b827284bf02ac04e8171038a084212ac2f7208d086631687830f1d045e2a2931c803b02bc04e804507b2045c12a801d04320f742398e84843301140218cc2803b011402182550432045c00e825f231e32c212fc3df008a097c8c785e11cb5097e1ee8045231e395200ec255022e097c33e83d902b2030c1ef83dd005e0114057809d008e00742398e631d0e0eb428e852f0bc63974734827d043a1adc32d86670d56159c122919d1b0119f60218255008a4dfc6718cc08acf06ec6bf44e9838e0222235c47509210ee623c8490871f11e427d431d8c6e40dc318425b843a3e6a12ac21906ae045c12f821904b6095418e838f02fe011c02183b919c633721ddc65122650ee608b825f0432096c12a831d071e10f40bf815101ce010c1dc8ce526d201bc274846b03c6128c38482cd0bc6337a1dcc25f022e086412d8255063a338c1c743b7a4f613f21c7c3d91c7a05fc0a880e7008e010c6a48d0319ce110c1c481db076e34741c781390d221c3c1e3853d0bc6354a1c7c043071d0ede0218d49088601bc0238d0302a2039c1668257071f)) (q (ReplayFast.packedGroup 6 0x50844ee8a23102242cc27184dd05ee188484385031e161384823831306420e0416880ed02a608243845421a766184491653b58c224ecc1bb86f30c6a103c18293b5271a4ee69ea8a26a76b0c14241862924d21824210851720dd27ee2b489fb03814eae256849ca717113c22d85e89e27032412d49fb8c2a18444fd85ad242d237631488dc93f718543088da513f64eac90b49fb8c224ee43dc86350fdb44b42d78c228ad307046d293430906133c3f68f13034e4e2c9c3840f0ee24bdc37b85bb0b7a4ed44fd83650c0218141858569214e27423f6d3431e2607041828da506ee18d481a938d0fd9507e26d87b3218950762fc92eaa8370b9c82754198c021592946c6110ee11946328862c8a4316b49468520a82f11f462154158b6a1dc2a09c47718ad50463a4870c8ad309c42b4540f821e124a9ffc6e127fd50362d993a08df31d6c37c540b831e0daaa04c5bd207340e431854078b7a187431b540588f24822a01c2470589489e17b8783244d50067718b6ca7ff17cc18853fd821e4a2a0e0c1c127f5474e0d691d2a7f70e4c21153f9969e4f549eb8b50a3a7474c1b453f7894635e2970c61125c14fd626e8636a7e7028c22782f30bd14fc60fd8380a7df0bdc312864aa7db16b42d88ac0a7d7185c59651df989e18548ef8c40a7d3482c3c653e78a0a16f48d75233a46614c29f1c5bb218217a29e4c5b1277b185496f4383a5ee16ec3c487510c6a1bfc27e8ee108ca15ac1c185e8876f081c1db53b18e6642129cbd085136d4dae3148348a4db13748c352098c1e482292cd12d16c941ae3078a0a9dd3317458d861f09ba16c48894b01a6d640ba3d6c6150c62316c3c684dd0f5928969688630941f1dcc3c88dd324b1282e3c0875d1cb9272606985e89363090472e472d84760c5a392c2e3209d10ce312860d0ada18ba0e0cdd30e5a070421989c90c22283c4da85b1270e103c3c0876b27aa28343928a0b07261084227845b27ad1c9650785b10c221dcc3ad85030482148c9368a108beb185c9ca44338e5a07042198b03183a2d642db9396886707049c3872d081e10cc1c98421089e116c9eb85f50c221c942d886350f021a9c3b593d5183601ec9e4472595e24f8c58045f5a7a22d5c7cd93da88670704396840f0bea2d6c308840f278a2c143c487250c6a1b34625824125ee41ac2dd856b183e01ec21982bb08ca26c22fad3c5274217d24d8c2e30bd117d630593c515764ef45a441c19ba64e1c39681c113623ba450289bf0b6e17d451083930842113c22d93d7144a28a430b9395145117d62db82410c1e1e243b987330eb617d42934ee98e5a374c0e089b10c1e4e1c2078ee907261084227845b27ae4ec49f2ca07144e4f8e2d793daa7634ec42d893a0a7634bcc4d94ee98e5a374c0e093b11382103c5038ee914454ec66e993b0a7c30904935c2f7062126c63079387081e271c4d889d30b5e49ac9e0c3930842113c22d93d727b62742935c9d3081e271c4e78ee98b5e183c3c487731dd21c943ad843524570aa472e41c18e5a48ac93593a318762c842db81c09c43388431a526b881e4f02915d3870e5a48ac93583930842113c22d93d70c1e103c9d193dd0b5e1e043b581c127bf4f5458f53dd95fa30e42d893db8f024f663b593d4838301ec0e0818f1b994f5e2c4939f0ac617a466b90d2a7a708d49cf526ba4561cb430793c50c6a1a9c088926b1b994f162d693c4a4571cb49e8860f27a61e24392840f279e48aa9e9d3d10c1e1e243a893d2a7ab14142de859ca7a7081427b84dd15794f462d885af15714f3e03d8434a79b01ec56353cb81c20bca9e4cdcd031e48429cbd39718814f1e30c9394986730cc2da85b315f530ce58c85b718654f162d885af15ed4f0e2db807b207e0ae29e0c60f158a2d4c9dfc5b7277b01ec9ddc7890e4a10d29dbc5310b1e0eaa936c57b135127ee9da837a8e5b1cb46e989fb16b2313c50786150c624ee43cc49fb9ba61cb493689fb13922844979c5af274149b6396926d0c224bcc9dd8c1ea5e7184497993b7277716bc31a93b98dc21bfc102938d070a0bd417193af06214ede7fc8b88a5e70c149798305271a1ee48968c16a5e716bc9c68634a4db3e6c5a485af245b4cd431a515185c60afa84cc56d25e53c4e2d785ad169d1cb66e9872d1e26285e51486150c621e3481a912d142d3c4e102909916ea04449368bad060a0dac0c78f12a133454484c472d9ba61cb491653b581420bbc9d3c089058548b6307922d140e16bc1bb903527214e9613d837ea72344b450c522da45a4e449d0c61527294e462d786150c621e3481a912d13f948b630a86310f1a40d43f6d12d13951cb6396860f1ba608143f6922d02224e842d786350d4e1b849c681c305ea01dc9c88314a7430444102926d172a0444182836b271a063c39a81bd09261a842fc8fa0a45b2d542d78635271a0c2c186937a8fdb4544102860f245a16bc31a8771076e1e3c234902f271a0c2c182830d0fda4e94592538d8d4e1bfc102836b031e4ed4908522d8c2a48b4915c2050ea213dc26e8b4a8e5b183c6e9872d271a31c49158b74a71b4e345108a05271f16cc9d0538d8c1e45445b7938d16a51cb63078dd3081e1cb49d993a714464e3c50353a7a766183c10293a70c6a044437f86a703864ed603b838305854ece2d785ad1869) (q (ReplayFast.packedGroup 6 0x5940e751978092465a619d3c51865515e1cd83d6a8ab0b7c9835453894639fa907c619241d51460598472a89f1cfc25f544d840e4b52a25c23b05ce3c1295dc10f257647f2a24d0cb075550ce8ce84d2a80318745ff521b82fe486a1dbd401076d509e3b887b10c6d504e3b887b10c7950060d08dd306d6181c43c50f388b210821dbc3b721e63e6c9e89401076e43cca098b5b16aa3e6c23c8b7528664132a09d0f3076e3e6c9e88ee2a1e7509ca0490f3076e3124a099208a88f0b7c1385445964218ec2f9831104762aca879d0f328125012879c3b70c2250248795427a84e4fe49d05427a84e0edc3088c1d0c2a383aa13c615245e0ee2845d08b0c61307660e85b70b5e2c0a60ecc1d0b622bc266ac41119a94f469e894271589510e0e781d301a2022a879cc4f21e6307aa20c02907550e3e1c793f8a4cf142c933520d88224832a1fc6350dc20c442f99216a7f34fe42d785b115e94ad623c92b497ef2fdc2b9857514f12d167e28fd1088e2d125fbcbf70afe2a5aa1ec30b06c950ee17b861b063d50e630a9038a86f0b9c1bf5435968e2dcc2bb8a52a62b507c1b2503ba0ee158a5b5c32d06c92d167e68fd11ce63ef479d8f8d1ee63f140f18ebe920305241a143b7876e22262418da5034221e6269886b88b238623a5c4db16d50ede1d38423076e0ea4273890128621d2c0c790a5284612d4a0f900d10f22224208886a92030edc1d4940b0e9750c481d8b4508d224045ae8b6308221d2a5a2cb47156e2d145a0860b0b6e43ca480c4f5262a1d3455f8b6d0b6e240281dcb4d169611f45a98b5520764f443059048a62b452426c93148e9713d43a584c0a86713645b2519d88b213ba3a7d19d0e9d50c626e84db16b950be1ab83430c5540ee5a9903b169950b69ef8367285707a40e7503ba29240ec5a554298c163b82a13c5b716a550960398368a847026c052821725595086a0f802b1fd306741b54fe59db23f942798fe8a83f0c2c186802aa81b01cc03881d2a13b184484e53df839e074c0688216a14b047c0e990a501150ede1db93d9890636940d0938989a611649ec84eea59f185496750f388224f52479c30b0a221822423d0f3085d0ede1d383a9076e502430a88f30b5e16c44238af509b618c43c69035280e42cc57c93df159523ce30a86310f1a40d49fc84db21890ede1d483a7274250343088377206a23cc6178c0908d210dc03b83b7132e047c0ea8c5703f64e22479c4db27aa501c2088c3911e64f7c8598b94a81b4e841d48611187631ac60a84db08d210dc854807703f6081c0ea811f13355026a0485af0b622bf2a04cb210b6e30eaa01c46920114fe658a85b718594d2e9a58638a7e708ec18853e58ae63b829efc3050b12142c314836b0c1201cc816826d27bb15942b093db88be41da9ecc1f706d14f561bb873f09b64bac2f89112a587419c12446cb8c221dcc3c0908f0d960c5415c807725854f0608381fb039d4ee611d926aa76b186c9ca53838ee24d5e37b8384a18f13748635045855e0c5a764d133208a1e3c2fb8cca8dbb17cc36e46818d0244ca707c4db222506fe9fd81bf1d922dd40df81c11b4a274c5a98483099e063c30a860b1c1d3b2630881bf0382369424184cf031e4e749ab938318e230ec51485b30f121a940de8107021624ac4cd84ad1d9211a460a53839b4a283c510940d140948ee308923aa6af01d41c983a90842234c01580a30112500c1d488d3072601d4015851109060c2c30486130c224d5c61d8a29164230549bdc46925d94d5e50789bf140a16dc9ca534f89b64d3a5d1cb1727c22e8a0dfc1bf27f54cfe26d90b2a5ef18a428b8608a5e3090411f8a40a45702d49ab4edf8c163b7a8fac46909e9474e9148fa18f22507a7adc62906f518be305862e958716b49de4a0b840a47d21c1cd4f23a50c863028364837f070424184cf031e4e746d2840f037e2b0c7d089d516aa16bc505922b07060c847ad8b72a45727541028b5507262b1c210807b014602247628c769f43103c3088fa107064f94308838306421a7435390350c6a16bc9bf8c389f4318449c3840f07261084227845b27ae4f742d7878906ee1a9437993df277201ec9084f5ba7b21a8a785c4dd161d3b7e9ca87730be63e82561c1bf141e07046d2939d15864e840e08da5273a2b0c9c3860b081e4f02561c5af0b6226cc1c18a030c2a5022505d3870a3a103c3c483770d4a1bcc190839308424844227845b27f24f5c03d93d515850e0e9cf824726f50c8690880771c320e4c227845b20de3d6c28882471ed106fe76f85ad038236941908483099e0e0c0df86111e1627041208a0a9e1707042418da5099e0c841c19421037d3b7e0e08da50642120c2678383037e2c6c2d88da514461844102938918b906fe0c7840f158e27545b88edf26861dcc3c49383040a1d6c352922b037d0e0e1908383141e07046d293a10b5a16c44dd4a0f8c2a4cfa1c1c321038236949f68383139e07046d2840f1e16274430592f70b761dcc3ad8503138e283c97889c49e17182c9ed4a0f8382182c2418f0b084249a45074f0b8b1a27ee05a93f287070c840e08483099e4fb4305818f081e1e24352820524220e0c5a7807b15812776182836f06c915a63cc9228864307049ce8da50ad227ec9d98611081e1dcc1bb8771211e1b9c81a86f7276a) (ReplayFast.packedGroup 6 0x118422985e8a98f01bc0f087a2a98b3a947b98fc51f1a3ef479d8fcd1fa2078475f42e985aa0ba2a5fc31d0c7a1ec43db86d90e421d44a5f94b109ea10d423485af18290c7630a831ca70300fc9c054bf978644ac5aa54b18f6e1d4481a84f508d2109c5fc860f06ed525e03894a5292e49241c98e19084602bc22c8483099e067c0158511297d525e15f82ef29620e9ca4b8071096a0d5c2f185310a22525405583791f65530e24184d3039224aaa60c46909f952fe29894bd8bc60afaa5dc3571f6552ce26e8c56a92f527c0428071057e0bbca5883a7023e179c2f185310c06144424e83d3296652d400e9496a97315d446754b5805652dca5a8462a9670f4ca5984d708c61334a5b801d09b6232aa5bc02b016e082c0cb81cea9670f4ca59930d10c152ce01594b3296b139c0cf84d2a967118c7e980b7032e486aa58c2bf1ed30eac2878f68a95f4c34a578bd9176a2f9c5e194ab077a11a47ff54af8c7645041af54a189ce528427754ad8b5e195aa55cbe90b7a2f9aa54c4db09ba50c462b92cb17a1529e2348436a94b527c97753c79f5a3ec47c38f331a4a3b3406582cf0a8a09ec9e341c7838e03ec0c154a3850e09ec67d54a18336082c0e7549f8bba0afaa4ecd3129373e441408f3ea933065c08c820b0399297626d8a5ca92f208c467857511ad5256816802b023a1272a49c573148938961ab8e25020e07540e9820b036138963188e2517ed52460a18184a91f082c0fc548d9a5a1adc6e3548b8c0e0d125d8cbb109ca2eba1b0c61106c1522630e8baa9a2b3c9c99b8d14a90f066c2695485978a13945e354838dce1ecaa40c0f701f21822569c61515a551fe05180b3042d51b624e817f03a95176030820d00c54b8e10692e2a85f07a41bc48bba8da3c9c1428d14914312bc65c87939aae1e4c6ec481d9f8234c47e58dc907ba1e4a40dd09f2255205e2dd8dcd0a1a16ac03a845b0baa14c41c98235048e171c2e58273083e17742ed82c3102e021401580b7033e122c267906303ea07ac99181cf0c120464a174817808601240558379102e206ca39835728fe22ec40e857528b9207600e80490086208c450881c917700740248043119e228445d547f8092010c868945d90c22304450c40d2436227e0c7911c90370d447db881b11075174981481b913e206c2ba88a0902f205c44192950f661e44446947d8aea44caa3dd0350c7951e61468cfca8ef18ac304547589de133a861d0c3225551ce02280ab06f20d0aa38c48b099d24061ab8900a8db0a0c1468cfa964709645914dcd8a1a169ca0b81a11b9a0da417081f723ad519608381cca89f0dac1b281992299505e28685ab0b4e116c9874ad588f22b52a09c2411d91211600e8844a7ab068426953c787ba19029e2c61d18c14f061ab8342a6f3028404f837aa50b187ca3251c3882230a271bc2e71c6d44c616c837a988718a42b04ad5a89e0dda569c61f0c422e7a43cd3490c711eb630f84e508fa44c431b462788f2505a1dbc61909b2470a0e0c3b70382189c3d68c708c4f189c0e083b715a64f1443c4ad38c4e4f849de85b10c2a45f48e149b1a78249b243cc30510f24eb49da8b9890f34a14560462783820edc58d8b710c2226c20e0c1c10c4e2b546218879060a0bd430a93790c6216d43c68b1515a64e2681a933ea6f3183431a86e106220904a0948798c0e068443c923698872b5431393c71dd22c8256ac6270c1a2dd49ea8ac48c4f2b0c62185030b5a0704182860d28da2b54587862727124de458b546d9886140c2d6860d0482464236ec6dd0a451f3628a87cca8cb40d4272863aa51f139494746cb8bf212fa0e0c1c123a61b2aa22c60d27a9504e9da8ad2a7b316d477450698c1a41a2771c61523852c363068ee283831b2ca09861503824f64a2294130b6a4e8436541c18d961854a0981c1161a511658a85ad27292c362da946c83831b2c30a81a103824e842d68b0d09ba40ac28f930ca05740ac9e09368838316d40d086150c1a444c26b81c0a8271b2c30693e1157e4f562da8ee2a08f081c7df4ee98c1a09046cac7730eb71d6c84783110bee149a365c6cb278e18341bb873f28c9310e9e3860d26be2d92365c6cb278e18349ec935f18ad2eb62d68d948eaf397420887570e7e13025d1c4db18cd1b2e36583b71896183c7748c70936316c49af8c5c8d974f1c306947128e6310c9e3860d0c6a1b844d882f5060a2eb45d1860d06ee1cfc95a818f08f2140c82393d5282618842cd86cb165d26c69e3860d0c6a1b843b887b128e626c45ba8c6b09b651124d8cc43278e51cc30683770f021d7439f836b031e4ad44d88b6ca8e74e249f054718ee21ec48968b0ea713181c9c453e183420daa9e3c5b50b5a2c82821c20722b5310e821860d26be310a942c60b0b624a1459593c7173141a6120943e975b2dd49f08bac974716d43068b6d20d22e8aa37c0cd059e4362913c61b244d410e2da85ad1605365631690431b2951b63069216a8d74ae424954698c3e11f427291310c75519e0c781cea8cb136c1b5818f2226518e2f884bea827183ca0954618ee64274398927aa827136ca0946cb84821b2a8bec4db22f9517e859945da14249aa4c7c4db09ba263aa2dc611222617cc84e41c1838213429c4c1a1271248daa2cd24f1579253e11e894e8627496c189415f82be))))) (q (q (q (ReplayFast.packedGroup 6 0x32865428469152121a65e78c4f16b614ae14a881a80ef01dc2c480710a5621a48b88ca1074e022c04e809f0146034c79894950bd200942e38e1929863482650c52b10d201dc5d8d449273d21a603b850b0b124e7c97e8071010a091c15e88171c6e17342398bb1074e5254024933111a632e431488c710d2235c44a85af27692ec603b8589273e0af404282471c6e173423985bb0a16205c11a92fd24920eac9208391197253242668bb117f230545f98ca118112ec618e9229286237f45d8452b80ee16249cf84af093614ac8b8808b013e028c06985e90b8e3864a218249004a06c468492228a5712bc24d83a700ee142c9cf8085048e0af440b8e370b9a38642954f2b8c523c7e3d686089c6f16242f48473016a11442b18cd704e114ae9cf8247010a01c42e785cd0a562184a5b84b48a5716249cf82bd010a17342e78247046a01c468484b5244652dc00c80ab26623e240d886132055057e83780ad0ba501de295815f054245c4795808b013e028c06985e90b764c4428691c50a624c3c11a82490906419c03b892b039251d203bc2a10936510c0c7861300ee3c7c7b38639223a1ee471b8a529ecf2ed459c8f6717853db626e8bd89e3f184c81c4bb38afe15d45d94d538b6e0aea295c5e30a56057c1508d531e3d3d9e3088f669e4b16dc21a4f1f8a5e057c78f837506a23c927b3c5b7294d3c967b78f0905463e1a689cd1319de4cdc77a4f1f9e5601c40af82a10116027404f80a30a560e9c27792230f5a14bc2b58f6d238a0a84045931101460f4404f917100ee3c940c781b1090e182430982a128123dec51c8ebf0c221dcc7b3908f1e3e44aca554f7ba95252ba388c7110f653db6795815f0542022c04f80a309de488c050852f1eda09cc01281b11e4b0a84a2190a509360d5c7924f6d80e20e9c0af82a1011602743d6852b0ad6027c05184ef0a5e01dc8e28233205a133430582a1261a3d9e26e84db18424fe4a538bfa9ec708ec8954f5586923d4e07f86089e573cac0af82a101163cc6050809f06f13cbe996801d119e43244694f2b82be12bc150808b01a2028c04f917109de3f92792cf8d1e1e0a8c7b94ebf947208ec559829514e928e659c829516e9057e0af925d147128f675f857f14793b76802936520313ae61ed83e11a4d28e60af9171147217a42dd8eb92492116c2d1930f0a62120c04580a1013e0de4124822920ce184c76e4a3d8ae628f276ed2fd20722bbc58f8a410aee19d2765caef1d7f2c7c2bb8a409d73057c51c91710bd24714988808a9c93137418e4a3982be14ac51c8d538116028c70c8d4d8baa169a3d6c3070f59348e02380ad28e5346687b8ac49a2b2b7c2de8ae0947317540af88451a2a14bc295856b00e2022c050809f01460de48ee8d19074e28e4a619495004a34860d890a5297528e668c808b0142027c1bc80d10172028c8b892fd0936125ca21818f09de13340d88025264609cc304861314720d5c1a88151063245f4a578d211f56357478f8f6705964ce251ccfb51e12344c26d8a389a33022c050809f06f20344051917125fa0eac8418029072a09cc27784cd0362510c7f293731a321db63b68d21a61a2c842de8b1e8edb1eec5908afd163e18f4a0485050c3a52c43b64d1b8282061210cc60b043134667848fb9089a4f1a68ac5d52479344ea518d1482bf525c29782bd0a5a057c40b938b1c31205e40b85a69a13139c24194c8994316bca0247ad861200aa0e3c45308e5057ea4b91c5057a14bc123808500e2057c1d381c7090e40b483780ad1c7a082e2e985e8838f01c41e994c9038e0d5c25a9495008a011c05680af0ba62d120e3d4c907a64bf408f849d038e11cc22a80b5016610e4139837904163ed47db88bb1a11082e266835102da486c0bf8319031e082c3d68d09194251e47944d0989ba3422650c28319411eb67f98f951fc63d2c7ee8f7b1dba077475f46759f2a34f41408f4a84173d8c3d68d211a12082c29c90071ea5082e558920f1545071ea6483d325fa01c42f485bb1ec219d468088bb104600ac0e381cf0416059c8ca8e491f6a3e1c7d78f331a4a3eb403787a29a0334c47e08f911f963cfc1ee828121a22a1233acf610b76054426683d325fa0d440b6921b02fe0c640c787ad0cea13746808d09954229ec2b98a9e9a03342414682831a0634046598cf9193e10fc066806f03c6039c165911e9a13328479584f31d7132861428d1b1a3232dc650853d01ce39f233ac3191ec216ec1e992fd0cea13748688aa08ceb13746898f5d1eaa3b047988d091e4a10fc06383dd0082077416586749a2700fc69182cd0502344c6a68cc71aa633b40368445019a4402691c03f1f3e39ac7658d231f3a3e8c7b6844503c6032c1ee82d10ce91eb67b18d21063a2a9c3d68aa09a433484797828d1a0d348614182851a413d8e6ad8e8d1de23ea43478f64904700744114f6185be09ca0afd4970a5e0af48e28247010a4904841815f024a0d5c25b94c91c5e3f342668ea9987a50c4087898e82bf0eac1c89083046a4bf403b84af299213347ec847308aa02d4059843904e60de40d894c502be39247b18fed1d523e947c0900d20023afc7b04f639f4e40747c1900f20063afc7b14fd9895e17a465c85bb297e50e426d8c089d533f7c69c8f931e8e3aa4a638fd8a993139c269819b09de) (ReplayFast.packedGroup 6 0x488a388d2290f321bfc3c690350f1e1bb436c81c10e2221a451c943706fe294489582a3237d28e65d9860b14e629c453285b127c921a691487990dfe1e3481a878f0db24c344348a6d286e44ac528486995d6211e26d8bba8e2328f456242a9885e070491487990dfe0adc1d380771c32108c879845b089e3fb424184cf0bd2063c29787110552126c8ee4711a4521e3c37694391a2a34641ae442f90d20adc8e2886114721434207941709061c445d8842f0c2232e411d8a85152211a44234cb9a23a44ac0c786d70b4e133c81a85bb09ae18f2217cb4716aa3b6423486f70e4210ba5d8cbb516722f0c2348611108f16dc4234b1396262ec465c86f70dea1bb481a91bf24b132e676c837f0c2246fc15886f10c692ec640d8a53168e2d5417384691e092c4e5da8a7516722f0c234944a8e232bbc58f8ecb15fa11a4587912d0e224082575c60b0b6e3b8251cc3a7238a01d4a0f93e1282d21a6286876da432169a366c4d7247115267658ae3158e290458f8b210c3a14142de86390f621ecc3dc86d90ebe1bfc89593a50a911a0653a92a715650ade15b94490a62143c1d542b7a8921a0465c8bb10ad61db403b84af055215ac3b6940903820b8c23d82b71d7e12bc7bb42b79f3618d43668773211e21a415b9209261228e23b6cf0b0ed92aee0838da6908b4c442f4472d83ee0d9a340cbb124521e3481a86150d02135c31d46818e5a2fdc68092290f1e1cbc340846b09991a0665c86811a02439c96d872d147a070442292290f321bfc3c690350f1e1b641c99233046a2c4a396cde31a0248a43c690350f1e1b643408cb9038245c403b8aeb099a12bc301901b157614c47c982350e592bae340917100ee2bac65c81c11a02439c42292db0d020e4c919823524521e3481a878f0db24c347c9872da2561cb4a1c4d01a2e201dc68092290f1e1cbc5fb83b9147a1b6425782a9046a12442fc847706222d72680d17119721a0403b8ac515d712bc55dcfa71bb20a947c14a3d947a2bac68042a995763dac6df82a91e0d369e0fd81cc99132f2c2de8bcc962750dc528912b225a29aa55dcabb05460abc6db4abb9b4e0a9477f472da1ee4142340c589197215ac03b8abb22661e6437f878f0e5e1b640e0838103f6075434081071f3e12543964abb838215ac98691330f321bfc7c9838103f607540838c8928b22aea536d1330f321bfc3c69035218a50dc7cf84db14d92b16899878d206a4c3426d8b131f4a4a52340c1d5020e44cc3c786d928721a0468a8ac5225643da8a7c1d1229e074a90dc5e9243316eca1c4d4d8a1a35328fdc17506ad47769f881d4a387026c05382f2a2e30b8c90c510189ae3b8a873c19f28e13fb605a8fec8e5b29a43968b32a14b0b6c2d350a18a1a40ae2e385a686ab12dc1aa8fb2a03b027ca28501983da0522803d0d110c13fce05890e688f73cc423d4fed81460bca115c22b04913f9601282489fc7315c8e18c629bc7135c9864ce980524eda654cce91c1232a40ab8de29caf039c09c4ce999d2330c0ac8e5699d3054c0aa8ce89fbf166c14e439f873e107a40bc50d102d14ae5b68b1717be14ac6354fd98db60c427d5c63b21665222467c5bd119d3ea62dd85a69a330be468c4fa5962a16f45894f9b8c223e6a7d1c61f27893e7e89987990dfe0dfc3c69035286e0a8c9658a509f3b0d140b6834c9f2b0b741394f2f85c2174a340d1330d021e343cc90350dfe50dc52848459e5e21127c9c4dd15b521a64348b04958b34548958ac49f0318849224f7b89464a6a7b3c4db29653d1e850912a9db32b1ca1b8a529cef50dc92d912a9a733d1c7c98d391db21a3c73b4e3d91a63e2400e886125e6231a105d06f005611cc056820a96d3122c0cf89c9168b43cc26949c9899a133c210819f20dd1d2e935910b2489066e0cd84ce833313745dc415f8e96136c2de8b6880ef01c403b8b45074e057c2c488cb033207048b8808b0b8e27220ccc589273e021412382bd1c6e173c2e6836b289e066494486292661232e3009331283d057e5a283a700ee057c0e0808b013e028c465841f2389232e0d0848328e9057e03b8dcd02be21ac0df415f80ee37340428b45074e01c469088cb048e0af40af85e91c7a11cca0f902d1d69057e0af836b06ca513c0ce836f20de174a0afc30d02be507a465cd2100ee37340428b45074e01c429886030c0a17f42888eb508e60afc1b5836505de17740cc91db06f609cc46583489d6b02bc8378dfda92a04740ce8105039e059ca1648cb80e20d5c08f83d31bfa1274a4a94c308ea4cb4469801d1192231c46584dd209937f608f921b092e063c0d094b511af007446b88c9241e232a5a2c077168a142c2c4939f249247140e08085048e0af41d592411c6e0e4493485cf289e09c4a0c4d01947a28c2575c57515d52d1603b8b45038232e692491c4968b01dc1d59249010a34842878531057a2dac1c88029210632e423985db038e02d4059843904e634048aa836506f60cfc2578b449a034bf4182925f06d207247db8d01029e2d12680c8bb096e05447148fb91ede3e1c6928fad1e660b4c062802f07be15148fd8eb4997301dc1d58d210a1e14c415e8b6b005237342f485bb1ec20eac1ca924927aa0e4497e84af1972340445d8a7914fa2a14541920d14ed2dae1a8830516d64552690c52f2979)) (q (ReplayFast.packedGroup 6 0x1374771924f1211097e0b8810710ea23e4945891482e3097c4868ee3015e02ac277935b013a01140b887e51d12055c4074171815e02ac2778fcd023e02bc05584ef02e21ef2407c2171dd9097e05780ab09de38dc9ad8483099e0114771825f101e487c0e28e890fca055c776425f83663f3412f87bd8f7a3bb271bc483015e02ac27784cf031e041c26e88751c6e245430a92149c6f120c26e87ff05f24b3c6844739a7261ce2712c4ad10c137f605680ab008e0dec7a44de3887a1e82458cfcf1f7a14f479d47ff8ffe48dc458448181ce12042544dc7889608743d54dbf881e16926dbc6ed0a91369e08892c49b47047c9d54d2381e2039c2494d198b664eb268ac5bb0639243626e84db1219342626e89149a033cd4674c4a31e7932e60aa815319d9328e17c864a97ef49c402a4bc185fa0c7a5d9c30506c92ec619085a696d715747b045678066159a258c17309611dfe0a9877e964302f47344b138c224d0a0adc0f302b50956308825495d7182c8974ac5807a43ea322c06b0c892afe01e8e408f5715143d581168eff076c72b42b582ae3ab41ee90730efe0044001905885672afc15982b526ad2afe3b887730dee423c8228384956b1834a0a44f589ea494431d4a6d822242d2528d2210c5923ce16d929086270c4c1c048d7840a13da467ce2f1a5a0554739489f80e601d42694895a03640041ef8d5490470cb4304481d8d2a196a388c6151f451ade2ad8608871f1e3c1c78c1c8a5707dc1bc420b8c5215920afd41f103901de44f815f04164e7c12382350a560e9c2c480770fa21c4435b8823093652547c48861003a2c0469188949047074c0ea81e5042e0bc416146b780ee057c295820b0b124e7c12387d10e22227c1d3850b0d6e348c314902d1e3d1ade105939f046a1adc7c48861003a2c0444a46b78a5601dc08f81d50fa2082c35b85cd0b9e4b8a35bc52b0416057c03b811f03aa51742c4939f048e1f44388889f06ea08340a882a1036638dc86986b68e230d5c1a8811f0c521c44411489f82be082c9cf82470a560e9c2c48dcd0fa2232c71e881c8cdb16bc9d6420b841614ac03b866d113e00640558d2306ae453c08f81b10906208a44fc15f0a561f4403b83a7158a2284105902d005604740e980fb1046227c463c2ef0585227e98e82730685208ea3683568cdb057c29587d100ee2b14105835106ea19b4430801d104652e47db47d1a81a047ca11466d82be01dc161815f074e01dc56288a1005604740e98101033e07540f2902d05e20bbc2f385dd0d0a18ac1e994b50c121434211420b82be2bac450866d060a4a1c6e6852b074e1f4440e8019013a082a40ed02d1bfa00aa3e8c52b074e057c57588a10cda0c149438dcd00ee0bc417785e70bba227c40e80ab015e00743e88357042e38644638ed11b2e10a476948a18a22091c298489f860a4a1c528902d06e23ad4944481d823e074c0ea83d3031e068421184e708c6235c971466d82be373440e835115d614ac03b83a70cda508c162824728412076430801d104652e4467466d874e057c6e682a100ee06cc0a8811f281a074c0ea862b07a60674930945d041a062424b88f3041600ac2f38861003a208ca5c881c8a5714ac0af83ab072201dc16185e70bba4f5a295c52b06ae057c03b82c50586057c03182a100ee06cc95485dd249212dc7b98fc51e76371c6968fd105a208842cd866c8a57057c03b82c3156a21840a8815f054201dc0d9908314da08d4123905b0a5e0eac9ae92410722179c2ee8b13095e228455f94350a56227c8a74b138bce0e4401182e310c2054415081b316d64f5440e943516264ddc87f84e708c52c4e8dc8bab170e15dc5314a6d82be01dc5364ab582a2057c150807703662ad416284af15d60b0c82d85e7157e49040d99083075649241c888a10c2a48a43c690351c4a48fc2664aeb80ee057c562c52f05892ad60a8815f054201dc0d984af14da2ad41618abf8bc6416c9548fcf1a5a52341428f3a956b057c03b84af14da453c0d08351060a14bc8f28613065a18c43c7872f1fd62fdc24883b908ee314c2b98bfa94db3da416346b78d6e3eda469c51119d1233e00e9007119e234a528c02b033a0da235bcdc31e66349414286b693f704648ba486989ba4412388d33120591b36960912a8d03394467093591945152617c835c8a572f9c5da857714e90ade11d8e7685530a8c1bf415f856e057c9cf85890a1608d481589fb0552120c91184d303e234247f684ee8553070415494090a561524388868109b61bdc37a8771206a17ac31d4549a8122b1c5778b2115fa492c234841123950aa60e0860b245218543c786d90552152489593d1242d15263059217085f16dc2d88bc0855348a43c690350f1e1b64154912b218a136c55f42a995c22b5c9798ab482bf10bc0e082b700ee0aa42a4940902be120c366868110d21bdc37a86ed206a27ec91184d309ae063c51c49fb9c32116c4fd4a3d9fda17a2434c48310d2488c26984d7031e1a0437b86f50dda40d451cc35d0be618ea434c52f1c3202d4059844f1fda0de46d18b128d9b2ed459c8bc308d22ec4308840f0ee21b34911415fa8121c4434086f70dea1dc481a85eb0c2218e40af863a8d033b64a1b861105f21a02388cbe917862f7c2088bb085530adc21792290f1a40d41548711247e) (ReplayFast.packedGroup 6 0x134205ec0a9014a13bc669807500e615ac05e8ccf1a1e32d468884bb096102f605e8cd3014a007c1d7814f00ea0cac69443af8ad6334c25880a5003e0ebc208814f0676441410544b1814a007c0a7807500e60cec105860309aa24a21d7c89f0a660ebc6698533113e029400f80730e361c3486f84b1029d1c6e1c484430a66029400f83c7029e0cac26e8d2e89630c6419d8ce5199a12ec68343af8712110c01184150e3644341e083d91a7e0eba05ec533113e01d4038802300e632bc6428cc5197e12ec22481e1071202f416982cb199232dc25884150e361c74886869907824c2c1ec8c991986126c1d744b180ea32fc0388c850852177c66040bd80ea32fc1c48073195e112425d8071190a14cc03380bd2162106205ec1e1089219dc66080410e3a1c7c34c867b261602f464c8cb10962330a33bc041018219da678c0a9014a13ba669c935004220f4448824d047e33c244fc56b19e6349c6698cff113e13c605480a509e133fe05380a50bfe180c2b28cff1a65442e05380a519ff0ca41bd4cd380e6334c03a8cfea20b144c4a04cf399e643ee49a90f78ae220f2858c02311ee0ec42088d3f8fae24a267fc4d11a7e24a2679c835014e00841398cff04fe0934679430f8052009c18750618b5e1dc2720c4d31c8213327bbc57b1eed41662868027061a169c8e2836b08b606a420f505180ea4712822c2bf058a034e069808890f321e41c0411382260e02815c2e10b4d40863ac8ccb999617dc29250198992418236ec5b30db9088e10e82230621404e11f89aea00f17dc18847278e4e1ef2800c65900a13e7e7cf80889fef06fc2664fdb8b764d9a7d3ca11021e27527d2c147004a09e27cfc0d5019e10327c9c23f21853e268a8837e9f070d141a481f31eaa052249dc4d3127613327bbc23f0db923ce23088f29e03186c2ba8f01256e44ca396c1f10e593dae0ef81e11d193da630a85b528253d6626d93669e9b11f495f4e938a2640aa6c4cf4d1d2636227abc0f501f2133a7a8c5c722bd3d360dd8d889e933eb429e8f329e3f17fca454ea380da01ac7514f0b84520cec93b4e1188963842783c0bb00a93c0612c8bc08dd71bac8144e099c123c447c8827b1e7d3826704828904fe3c9a704cf0105063bd231bc4db206a1cfca3186369c07380c7ab8ff50a8a404a701ce031e9a14e47ac4e038a7a14ec7fb4def9bde35c26f3cde71acd37ee95888ae9beb35dc6fa81b71c1137be70181b71bdd379e6f381b71bf536266cb81b51b113c16110844b0f553a4e0dc8e929d3b06ec0dc8e9c9dff2ab4529824114813bb611d823d16e13b8696b80b69db30a046d94e8980623a22769c28d00b13b4601880529d9734b40ab8e729d9309dc139833104613afe016807c9d6b03bc09c4ead81de065269fcd45097634fa74ac459261d06b625c81ac9d130a1c0284e77850a14f43204e6987ca0f3a72cc38908860f02728c02d00a5390e2278e189c8307c40d5424f8a5a093a71ec027075938de22082af28dd389606d91e89c17081c4a44dfd83ce085a4f8c4db13e1378e6cd80a121d536de9ef81e7039d369607d90189a47035c10b439988ae0e641eb4d09801a004c3d44ceb8b621712435c4d310d6133a323d4110b890c8e01e803f064511fe345864708fe395a65ec2df04ed1b7676485ef0db932ce3c6903295ef18449134af195e62bf4519857b0afe2bdc57283a911922bc2654d10b24d531c613682488c2f185c2de8636924b4abc31d49158a261582486c5bb21a11ed63b087b49213107426648f9823e5282464c6532451230602588bb29351d2e310874a911b151429d8fc090eb0b34675486198e220e62d98c3a901f0e24221804100de077c33d86730e3e43f433384150536064404147ff807645623f2c23104e91f6601780e9036a030c0ca881d00a51de606d804303ee1de23e0c51307ad1ef62218389077d13861f291c0895303a40ec81948413078c8d34171880e036c0e341139b6e1bda084d0b525724952055c0c500a9007605591e7003900e691487990dfe42ba00ec171015621d491487990dfe007485787d8803b48a43cc86ff003a23243e08049008e0114021803902a212b447c928b0212044c77184e309c20e04a1c837f04120b3c3849111221a19740298cb31ce232f2057c5b325bd02ae48a87bd095202bc05584ef1a120544055809d008a085c9a882071c16055472c47bd803212a40a881250242041c05780ab09de22343de88c1216a1f1690586d68f7b3694492928521611ce630f8e95225912a60b887e50952041c92787fe89531f940b880af015613bc00e80ad015601240218d090f8a2234430861f095a24243de84a903b6082439c880f0632517c9a6837b09ea09ec1668fdb1bc634ea407c861095a242423b861f0f8a20e489684f50f621ecc3dc872f0e761bfc1bf82e51a46129c21e8ac48e73011c0218dfd1a0e386c18c802f00a6042495544a988ee187c39c84a88fff38944844171901e48a43c69035225a203c914878f0e5e18540b880af015613bc04e8045008621d4771890d125623e471b87d91952043c1088f51092606cc23a87fe9c6f48a43cc86ff008a010c9f88184901f05c405780ab09de2454022804309ba4d6c7448e4302aa1f940c281fb230d1ef626e84f727261d3212fc1a1270905c6083817104be))) (q (q (ReplayFast.packedGroup 6 0x8d41d482f9223a44ac33781910dbe11e47ec880d0e662aec249436da77a005a1a9c0170aea0a6428e85b9039a209c20885af0a0a0084053853304e6182c0548075004615ac1bb86f30b3a16ec1eb8e02856f50149d088728533005c14c857b1032005c14c857b259220542b690690b5a16d442d8e9310b10a6614c82b709e222e215bc8811062008412682b7052e215a14cc83100420934053809b00e215ac13883510cee38220e6c1cd05320d4c039801f024e01c40e84353802e1f5c21587d7039a041c43e88e3002e182c82889230b5e0d4c11a8e2086a71f5c00b939f123e0ea41b64299839a0a64083801706a6047c1d7887d251623ea0e6c1cd014a026ca06821486a7029404d8214839b0d4c00b81cd085724742bd882c839b0d4c8288923002e01c403981cd10061f046c38599275a243a1b6c57311990d4e0388073039a005c1a9905106da1fc44458d870f8216642cd860b0e3d0db61b6801700e201cc0e687d708564e8c00b88290aea240a215c0170fd215d4404436d802e41440388073039a1f5c305939f046a10ac35e87fb0b5e0db235ec07100e6361c3e087d50b3204446c48f0306a213c4457442b802e1f5c40693a3120d0db6994880086a701c403981cd002e1ff43eb801706a60db4088842a86db0db400b45f58c2a18e21a9c01706a60db62fa888086a70db41a9466f920e3a4c481436d8f82361c3eb80170b320db4215c8ff0af620a21b6c60b28c10d4e00b86bd1d2624c42bd883685330a649568299085619bc3eb87f10f8e0db43e781ff1bfe0d4c3e184f110cd1f0e1ac836d014e0294038807306f2362a337c7c308560a6400b801f02422204337856d1d26221a3e1c42b0532007c82881210cdf21f43f8886f111610443e045f58af62062215c299003e1f7c3eb85f5036604843e0842b0fa516e641b9051106110ae2fa810b002e007c0d9812105321f046c3809b00e21f0c1008edf1ac60ab421587db0b7219bc04090eb19391f6e010851d0a3e09346fc47c382161f0c00b47d3802e1f6c3e984110fc241443ee47c180ea01c40398d9d0f823a640dd8d8e8beb0a6400b807100e6201c828880f039a20343fd85af0c1650fc2fa8235273e2022407c299003e4ab4090480785324ab400b87fd900e15ec3f447df8532005c038801f00e604940e687c7101e4a2c3fe47dd8fba3a4c2b687de901f01cc14c8071003e04940e687c7096637d23eac7c11b0e414405480a700e201cc2cd85991bee1dcc8478317046a4e7c2e947c38f82361c2cc8ede8f8301d403880731b3a37c238fc6150f3d1c763058f0310411bee30593828d7b24b400b462586ae0d1a293d15721650db63eb801f02490a66052809b042d005e00b80a9004641dc14c87d712520db414c88f70fae24a429383a91269149e2d9860d00ea1dc41bb87b10e7e149c4a08e93127a16a430e88848a4f3d3448c436d89b2246214cc017053202a401187c109610c4e011801f09190a661d789411216183c49484db08f2413447b429780e20b12147c285051a384a05ec6010c0a157a03cc2f90625005e41e80bd128201e4142803b0152029c0528017013601d4038806700e60a3c770836d118a3a3c1b98f231d4236b47a28e611e860a6414b80bb005a077c077844325b10db62b58079051e149c00b80a50152026c0538ee100e60dac38d836c8a4f005c05280a90136029c770883d05e60d44460428f80f201cc1479321118a20f4145828d11220a568db912a851f029c052807323ad02f682889350ae23a4c49e4079814e00842b5828f0e3a09cc49e883d00f21af470480710042149a03cc0bd00f20a3c49e905109e223144a08021014e09cc312829511ee1bec42f471d80f201cc38e91d111891c7605e809b014e0bcc828894111ee1bee2d788910c2201c416282351e051af604d807100e605ec8d081cd102608f429e8d851bce06d40dc8d92851f02f49cf823500f215ac285820b0e3a0b8c129883d051e1af437d837e8e3b01c4010939f0a4f0b0c12440798ad601e429380a9014e029400b809b1dc217742b145278a4e01e2312cd0d0a7a33e2293d1c306db01c4451893d107a2244312825905ee0b1418f823519510b063ea8dc4847b36346f7407980f2029c052837a80f302f4828807500e2019c039823d0f862504a128e8f118a34cc6688d0b191e34d468b8cbb052e0a5414c80bf08860e240ef80ef101e026487484110d3201e40ca423da84a231400b80a50152026c0538ee10ad60d6411e893d06a23d2211ec09b21d6005c05280a9014e3b842b185bb058246840bb8fb2817b02f411e893521ee24f445180a9014e029400b809b00e615ac770883d0ac616ec74989410b5a140c38d837b06da0b0498191a10f623ccc3ac827f0a4d1c6e3008d1e8583228c31080a7014a01c4039837d10f207ec0e68d99102508f649a883d0ae224f4749823d014e02942788378847b250441e893500e201cc99088c511de1c6c160885f05ce08f414a8efc8e37029c04d80710cef0b1417940bd817a43ec49e44f180e64742258c0750b5502f605380a519a63d6c1d784f1017a227c25885130a6601d4038806700e6250448c84a50946352c64a8cd91a22110c1c4859b03be35742ab8d0705a219dc27a44b18ad61594669910b075e13c449484db1a5d0ebe03a807319e2) (ReplayFast.packedGroup 6 0x257e1698d7d059635ac0498914929307cc0a74943802e35a416582d31ad635f4070845522c524e618c843d018e24e432c90ed04ca24b46b3426587be0a1429e826492730f7406381511da601647688d6b050a35946b3892d21a524d60fb8d6e9263054409b8d7703b605fc6b1492d865235ba494d0eb030235da1b6c36d1aed052e13880250295248e440828b1aca35b419790d2923b011c19c860922aa03fc816848c87ef0fdc6bd48eb87120f02346c8eb1ad5002e00b853d0a7635c48cc8d7c80130024005868c90130b742a78d6685d3111c174409380da15746b880410aa235ec05c80a3013e028404d80931906036c06b88e31aea358c6b5843d05960a8c144880921b1024e2ae8d710aa235ec05c803107be0a2c02a86590cc2024c36a8d6b0f430b2c15182ec812703846ba8093087a11046b8855d1af9024e06e8d6301c235d405c809f0d0e1c14018853300da24746b88e7f0efa00443d0809305a635bc6be85570ab6248c6af8157094604dc6bc83191ca9248e19d814f123f03f47a947a180761e843a98d5f03b235846b7833b24c1247605189199d5635da48ac0e11aea246405c80d9190603846ba80dd1ac624546b380a1123e35c448e8272923f03746b180d9190603846ba80b90146027c15a84a309de35e248ec02901460f5a48cc43b087a35cc1cc8d70922b01b40ab82d104fa4ce43d08319121f10fc2208d6f1af239546be490782a2055c44fc1471abd0a6e16582a322e60a6a407c4a3113d058e0f181e103ba357c6b08d6302c6203c641490387da35da47fc1f709dd23ee6b690f11ac90fd61fa8d7691df14f4475c5d91af5238e02180d9016d05960b28d6c91ab0b446b448cd88aa13ba2c2d283087a10fc6b885851af123168aa802a918335b41978d5e917703ec0a448b989e635e2404c1db03b2357c6b088091b4922be6bb88352379229e6bb83d9106a018a451c4f31ac5203e43e80411ad60334143803100aa196487688a31ace0b3410e883104c235f418c846108b635e46b9929903c607844078d5e914721f46b580cd050e00c402a86610daa196438288a30a66209c6be846108b635e46b987bd0946357c6bb816709be3e92413cd6b050e0334167882705d9228e8ae8d7308b60e1c6be489f829e357a445d07701460182443d06327ed1de622487791af122160f486849103031c02a487d87ba21ce3d58c8290df0a8c8c1458385ba35ba26fc32f1ad90e1e1ee844b0efa45741e283871ae6137c2c18d7890cf05ac82946c785a61b1a42dc3291ad92166036934490af075c0ee883d873a35e23edc2670f4e43b400090008eef036c3bb83d900c11eae0bd8d6c8eef0b542258545081220f43bb85c50b261f6c3d583891c8635ca204c283050235ec641854f081235d22a7c1fd1af620c46418d6d0a9e35da41ec5450896443435983c10026045a41ac1811ad920c606682d505020f74708482d8bae35ea3bcc443087a35cc6ba80750ef120a616687a90fb708846b447678a761b3c3ed46f38a760a0c1668d690d5e1ae43bd85c50b264e1a367c00100164382341c06f08764592338c0ff1e5516160f5845d09dd160e3558d6103be35bc6af82dd06761a0a1c3c3891ae6001c006838703fa35ec16780cd087a010433d86790ce21dec36285830b8a14cc2a28d670b0a35e474a84c723de35949328d688b0b033416784f31aee358c6b7805f05ba320c95187ff050e35922c1c38918ea16bc9dd41fd83fa0a0c1448d6d1ace3594283d0f11add07f6367853907b60b3c066843d008231d417681fd07821c3488687670e92160c2c2850719d62ad41bb87b10de623a488884e3218907f616780cd0d9e0bb429c83db087a010400681fd078a1c3488687670e9244442c28ceb09c644220fec00d059e033436782ed0a7210f40208c7510521ddc8888ceb03f920a600982cf019a1b3c17682a10a720f6c359876504c6160c6b3851d221e3594413c2a31ad107f60fe84df25a91b3e29c83db059e10f436986cf221a1c5c93183c50a0e0e1c1c484dd0b2635cc8798d789043053440acd6d02da35da407d2611ac12036875880982d235b22a7c18108150fa61f4854e900f02140ea4803a86e496c9f9480192c21ff62db89848ff716cc4af47f19b1237aa3f4c0c9220d1f860608429087611b403e47df889a1d4a3eec0bb25651f6e16a828522c91f5622f83d68fa731842bd8a9e8e5704fc082446d8e5611b23e7c44d0f411f1e2e389148f8700441df47c18f823c4479f827d1a611f063e0828504fe33ba3e0cef5051633ea38fce931ab11c761b581ef06c91b7e4a48a0d021e274235ec6bd0dbe32341418c8a8dbf0a141468da88d7b370476c8c968cef22eca4e466f9b764d046764597840e165a2dcceb3050a336a2cec28b04fe33722cbc20512850db60c08e24851f389c1478cad05023872147c28f0506327a15cc5b705710d4e30892ec856f187ca0042999aa20f7c7fd41cd822249ec84e4017802e0a641a9851d039a16e441a939f046a206421586151042206c89586d7206a18e42cb871c839b005c14c9051039a15fc1b682b7085622fa15bc42b114e22ac1d485af056d10ae05380a509e20deca12436d802e15fc1a98299039a0db421585af11d621bc9cf8599846a15a689586e10ad110ae828807100e6235449c939f1116)) (q (ReplayFast.packedGroup 6 0x196427048219172243c6b38d6f07ea320c41083f30a660c64326800110b20dea367c6cf22c9216616c8d6b1ad2052c1408858921f22e418c80251117160c13843f587ea009c445482191720c64410890f1ae924a672a8d6e9043009c21c88209233006400f891887e7009c1f983d69233473c6b743f391720c640058d5f004e009405a843908ba114422f82791af235d46be8d6703c600441f983d29207055c6b143f387b20fd46418d7707860fcc6bd48b9804e35dc45c83e707a522e645c845d1af2002c6af843903c611446ba801101ca193422b8d7300de35dc5628151079612d245cc02720ee09861f38d7681570a04055800504c115762ae85e89043240c83b400b9172002c3c3cd7d0eef0b846b7400b9172002c1fbcd6b022f0b646b7400b8016359c2c188b8801722e4050800b050210241418c831ae21e1c6bd400b8296246445c80b50c9a009c0058d79089a045c641854f1ae21ddc299853b07ee0f423bbc14b10b235a22a7c54f0eee35d2270c05907b241da005c00b0882112c6ba84e11ae1002e01f814b123222e407d8d6100d603fc07e864d004e19e486f800b1add045e48c80fb1ac201ac32688b9016a009c00081171ae215143d383191041045e1eb90770a660f648b2400b816a02846b48221022e002c6b84919917202d405080fb1ac203fc07e80270032007c000809503c207646bc8d631ade418c3d58e6f05ba35f46418d6b1ace0a040058d71106235d42098d76801700040058d7b20e20f5a45ccd6f00020dec1958d6c914f000414182851ad6238c6414425899e1092451c019003e000405c8011016e11546ba464d8c9a0b240128271009a193209ec13d20ea1ef2439c3dd114e320a41ace7d1abd1ade2ab86b68c9b23546b3416583c607840ee8d5f1ac2358c07d800102ca0522006c02907ae0e643ea83d308ba35cc6be806f1146359c41a8d6905a608a46b28d79002235ec4398c83051600c400681e31abe19346b7487390e635e2451c45d1af220d46bd84e3190621ce3d588a289c714ec271483587e635da406c59b1ad11dee00091311add02ae14080aa8ecf054410b470385c2197e000837a89bf0b6c892441382ce44621e7c2731ad2086c1698fde86db01b415190d882770e448da4011818e032c09d4001800235d43818d631ade07dc45c40018002320c1b68d6c800300446bd83fb00020f3c6b840019ade07bc6b0806b03ee35e40f98d5f0cbe00446bd80011ace075c22484a32702137a008c01101861dea008c0011ace0a142098d7107be35bc32f801121c6016232fc1e903e6358c0ab8d5e882702cc48c43c3850a0b543b342099af211246b884451ae6240c832400d87c200320a5c0c9018a04ee4398d628023075c0f981ef03ee357c93a84131af1000600880008127177c6ba40018cbe000200dc55504e500063bd8d5f000235da006c43f0ffd0006641800d0186055c0008d7d078608a46b2803100a219643438d6f03ae07bc0499275027100066418157018600340eb8a0d003604ec0008003106904ee0a5800d0186006c8a98d6103de35ba006c09f0276357c104880d0019082604f815104121a368758c82841304ec6af80b1029635f46b6868d065e366a09dc0b102760c6432f8c83001a052c0ab804f1afa358c34681e503d608a495192751af22dac2998d710412128c22488878d221c3c1e2413b813e02c41388229027605448758c8302961a346be413b813e04ec006465f813e04ea26fc5e51ad504ee4948d6c801b02c40068277009b24b46b6400d801a357c008c1f31add003626f8d7b0aa235f42aa8d710896320c008800d0cbd00461a88d6c801b35c42518d7d0a66075c18c813b0d221c3c32183c7009a00340088835958a0b4c6b444df990602c41458d651ada24b46cd43c3816209cc2a88d7b16d635c413883190a66075c6bb83c3237a320c1ef89351af2112426f8d5f0946190c3e7d07502750f0e05882710286357c1e184a30cbf24d46bc43c3816209c40a18d5f1af60c64139853303ae04ec34890730e1e197c41a8c8307be015c00383c28d1b359414582870d19052e6bb8151029635ec1ff84b4829735b46bb8a0d02a202c44438d670f9e357c197814a941b112c22084471ae235d46b983ed20c9221e14282d503ae1f3c6af81e71ac6030c3b383d907be0f846b883cf1ae91f3e0ab877b9ac61c0e0f48d6e8c87128c1e2401b8b760c6404f80b104e209dc1148d691aca01b41698d6f0c86006c64146f3923235c2341c31904e1002e0248017016e0b2416e82d91ad2359c6b582210016098c35c877b0e06166c3798d7289c70b54142845d08a2115c6bc8d751ae60f8406384e30d051936012833b1291190e0f481f71ac61f3c6bc401b80c2006c1f58d70803701841ec90eb1ad235f4169806d04da08a416e8025004214cc225801b078a190c4a48d5e8c871c2c83981510f56358c0ed8abf0272032406592751ad635d40f7846f22c5006e01289491abe006c25181f71af104ce6af84a31af209b416e81f706f5006e6b28d5f1aee128c6bc821b0042006c05b845308b235d46b98133190620d4875413387120104018915d0c9a1c1c0998642812735a41148d650042006c506855d0126221c6b84a0d9ad208a46b280290042006c3ea8d71094635e4230906303ee24548bf88cd01c5) (q (ReplayFast.packedGroup 6 0x1c3c331870d21be11846bc843907c2004416d82651ace156c33c892300a6357c0a8868d8d0a240a33cc8af1906002400180311aca434c11488c506320ce441a4265915e320c0008265265635ba326c2cf22210db622d82db11c5058e1718d7d08c235e40208011087208a46b28d6905960db405a800109be058a270cd6b0296117c22b8d7d1ae609cc1148d651ad20a2494044df83c62302006c00d003510266d88d7687ef055c460404d809a35621fac1491abd05b60b6814887d30e441f443f38186358c1f98d7702fe35b21f9c0010186358c05c8216879f0fe4239429382960fda134c2d707e9089635f800105ba35a42cd82251ae2155498b8d6524ca35ac1398021001a1e146ba422585ba0e2402087010e0a1afc223806f0f3a166c112814b24ca1d4c6b292a321aa14cc19d83c71abe077ca344225888e166c38b8d6b044a14cc2e2422585ba1afc9518d59079e359419d82a11abe2454179420987be498a09ac1dd253102ae00582088033038426f400b800210e4277400987e635c41128d61001211242218d790d5635ca004c2251ac2002c6af864d01ca006400f8001001235e409a8269052635f433d8461016e02ac6ba928322f2036c6b18d6b1906055c12b40ab815610246b140ab8d1a09a41498d7d0cf600246bc8679026a13846b383f31ae2002c6af803d0c9a006400f87ab11e621f46418d6b23561aec386870f21be198c055812d00b11aee1f98d7110fa0a4c6be80091af204d423082251ac2009c3de8d730992107a346c2931afa13846b380091af2006400f84091ac61eac4798c83050235aa204c2690cf600246bc8679026a0fcc6b8800b1abe193407281db056a1c2435d8c82852700246bc82690cf204d41128d6107e635c40058d5f0c9a039400c801f00020a4c6b591791aea10246b181db056a320c47180d908b243ac6b9815100de1c22204c269001235e400c82251ac20a4c6b591791aea04d42708d670c9a0fcc6b88545003e4a4443e84591ce235cc3868749101a1712149c3f31ae213846b38545001235e41348679026a002c6af864d0032007c204829303b6358c3d591f7190620c46ba4269826a13846b383f31ae209a43bb8d7d0a8a35bc16c8d6b1ad2102440486af1aea1ae4387929f24f109a63c382251ac200246bc84c91ae612e409a84e11ace0fcc6b88545101a459a09ac0091af204d4008814b1aea24646b5413587e635c40058d5f09c2359c0048d79044a35840728019003e09a40ed81351ac61eac3818c830d0635f46b9854507121a348fb8d7510621df46b5870b252241cca3f89311ad91a3605a917e84d313846b383f31ae235bc13482d905c235ac6b48d7d00da08842a28409264d09a613483190cbe35ba134cd6f07e635c46bb84e11ace00246bc8019003e000434687bf1afa19ec23088cd0e06418c13488ef115e038a134c00b1abe19340728ac502a200f488886b3221a13846b383f31ae2007c3d38269114e004c6bd83c1009e102c64147bf8d1a13846b380091af208946b083f31ae2002c6af803d0c9a039400c85450f7e444456287a7221a1acc0a8840904d235ac0099179078235d41ee907f19051efe0048d79044a358400c801f000201bc6b98459099241e405b468d801235e41128d61000202d4346806f0f7e35ca346c8211ad602842708d670016357c01e864d01ca444456286b302a235a486d82810d1920862708d6707e635c40058d5f007a193416d8d7d1ad2151403690dd19c91c0e230917e8d07116480c46798032007c00080b9002202dc2298d74801300940048d671ade0b7434180091ace35bc16e800b1abe078c1f98d710946193407286790cf6447a33cc025104214cc1394009801221646b740098cf235ac1f98d710e0635f42a281170016357c0f184a30c9a03944108009223d216633c8d6b022e0004995477982a21a12381c67b0cf235ac16d88a30016357c0f183f31ae2128c32680e5223e0c643818d6e8d7705448de8d768d1f151420482928cf3052c33c867b80da35a233cc00b1abe19340f18d6d07e635c425180e50e1238ac88f4293a40a34241e34225852608946be800b1abe077c03583f31ae219340728019003e000416d88a30cf202dc47180dd01c2320c6b18d7502ae10f47bd8ac51af20c644944679844a35f40058d5f03be01ac1f98d71007a193421c845b08c2115433d8d731af235d43878389094621cc1df42938cf235bc18c82930cbd19e66b5829309c2359c1f98d710016357c00c801f000235bc33c8439087a1de405b928319061a3c6b146799ad6052c1128d7d0016357c0ef806b07e635c432680e50002447c2518d790a9f118427742938f0e08962708d670016357c0ef83f31ae219342a2844b044a0a4c6b5854f190621646b74293822e08966b7865f07e635c422584e11ace1514005818f1abe077c035803d0c9a039400c801f000231d418c8309020a11d441086790cf62b1488f87a721be1c3c25184a5081209a46bc8d6b00260874112916d07821aec6ba804f07b60a4a410c3f31ae2002c6af80e50032007c00080b9002202dc6ba8453089e35e473e8d7289c300946b782dd07eb216c13843f387ea320c1f985331172002c6af864d004e006400f890f1ace35bc410808f03c6076c0968d791ac611747378d691ad60884140826321da) (ReplayFast.packedGroup 6 0x320c005809d0136002410d8005005601141c88d70825b22bc641813b0262002c05c803b21da19ec3a9812d041104ee09d8d6b026235bc0568d5f001622bc641867b0296078c0ed8d791ac64a0c0b2865921da051c6b888311afa395418c8209a1b635a20a3c00b0262028c04e809b00120e44015821b028e098a0b2c00b015a357c0ed8d632506078c6bc80b9115e320c02c887d081235c20a5c13b1ad604c40568d5f001602e405188af190600ec3a9911121ae4e0432c86b3000a016413183d9077a14cc1ea8d70827704c433d8095815a357c00580dd1ac6076c0708d750172028c4578c8300761d4c32c809500b104c60568d5f001602e405180a1013622bc641803b0502229c6b58d7b01c203746ba8d6302ae076c33d8753222219648868131000e000c56282590efa04ec6b84131801602e405188af1906014c04ac3dd0de50046114888a801b08a4462400b812a35c4005800d08ba05946bc400d801600041048d5f03b6358c3b380951ae222bc6418011001a359c1408d69059a052c09886590cc243b436a86af05da21bc29982a11aca432c1eb4209812a35c4008800d1ace0b344578c8305020024000814f02920c640a881310cb243b413381478a66467a098c0951ae222bc6418011001a359c140814b00b20f648d8400b812a35c41c880951ae204c483b8131001602546b888af190600440068d670502052c22b8d7300de0f4c2998828826302541308d70801735dc04a8d71009200045068d7d001635e421f84451aea35cc1f691030b9e4932056c0090002051a04ac009000202b404a8131028f20540a4412d863200240008151025a227a097c1510012000409783f4815b02b46ba81471aee002400088571ac6058c6af81e31af207f6229917e82c7059c0a44147801a359c0568d75028e004416688af19060a040a58009000204c40a78149063205443ed41478a8a14f44168d7c826302b46ba8011001a359c16688af19060a040a581310a66051c6be882d08be045e2248116828f00440068d671abe02b46ba82cd02960004225868f094620f2098cd5f002200346b382cd115e320c140814b0076051c6be854508961a3c21887a90f4e1d4c00281312001051e0568d75002200346b388af19060a04416853d07be10c443a87a3022f002c6bc40ad801a359c4578c8300220a04166843d02960f74320853d1af620c42ea8d7c812710246bc405780560e94126400d8b06011c00888af190600040068d75220635cc0498d71022e015a049c00d1aea011c0008451016e008c00b8d7b0aaa0fbc8f14057801a35d40238001081e015c6bc8453016e35a400b882d1afa166c00b882d0b5220da02bc00d1aea00444578c830012000402b83df105a35dc6be809309be07740f18d631abe059c0a34093859e0e24221806f029622bc641803b00120004888910d01261e6c1e883c681270b3c0a588af190600ec90086590012000429992a31aca3a240a891191ac60fdc4834057888601bc0068d75008e00440a588af1906015c6bd882d1afa0b3c04986490ffe14cc01892a31ac9024e4578c830012000426f81e31ade357c11281470cb2054402c4057802222bc6418001002e02dc22a8d7d0a720b3c0b287a4801b011c00882e3115e320c000800d1af6005c14683e1016e015c2708d7103fa35f40b1846108b609e46bc8d730632137c46084a3027a1ef4001870f0cc6011202bcd7b0022119417180570aba35c202bc533115e320c1f08011029600040fe8d7d08c2116c6bc8d7322ba1c3c33184f31da61d9c6b1400d802222bc641800d1ae2015c29985511afa0b3c04980ad022f0a1c6b285071ad902b60a588af1906011400380310efa3594386852f04521b548b5824a812722bc64186590e0a0e1a02bc00d1ae2004417188af190600049518d6500620a1c02286610daa209c139816325e900362aa800c80ab166c3634011802235aa026d0d3058901161ee8880802300442f18d7a803309f410e803111020914356866080230044299804d0022005c000853b0a7a35f46b882db232d00464578c830022011c6b38285106622bc6418011008e359c142801900aa01146af88af1906000434687c880ab18a402480470ad61c6c02283490ac635c44578c831272024a00cc0111ade02b432f4011802e22bc641800900220a141458d671aca35b4869822906620c944624011803235f400b80010022359c1328117016d004614980191afa005c2b588af190600048b18439078a35c405e80111aea113c22989431ae635e402b90d31aca0fcc02a4057915e320c1c482090e1e198c03783df002e000431484df0cf2192402b80c302a21a146b14011802e002400880551aca434c114862911890f1600483cd20de09b43bd4293852601360268d66846308c41394055915e320c1ef803108720024000909100aa35cc32c84590e0a35e41e2864307a323044074293803235f400b88af1906000416a8265016e0a4c1e88d710896117a1e8cd7707220f9c1e8426585aa22bc641843904ca117c2718d7088bf0f7c3204265915e0fcc6414019802e22bc641800100320b6c6ba80b7002210e422f845b1ae235cc8ae870d21be1aec38190910062359495482651acd1c0e4578c83050a0a2c6b392a91ac91aee0008017003235d44578c8308b635cc22f8d7122ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc138848b24cd229e22d8f61261e122c35b48a38352227e2458104911b0f7443a48358a0208fc41a488ba05e40dc981487d837e488a439c1dd03c6396a437cfd5111a3cfa435c375283e0daa411c7ad1045014601780c302b2014242dc06d0596444242cc58f1019215e30086050ac120f641e8c350b6e2c6a41ec5b50b662bf241bc235225520d62b88524906708d47ec483188fa136485e473d8c3a1cf21fbc3f7070120b695c91fc9053035c030482190422d0c2bf8a4e904f162c70b48218aea524a3dbc7470e8a1bc43db8a38902b417c0c243f38b660fca407d481216d203645092e8825f04bc16e868e901314bc8c9410d90123e9c086810b16b520264c6894b022225c23ffd1410a911f6e7068cb91cb51f6618492e88f9b18743e4c20510f11eee10289ce8f5719344f48111179908c61ab82308f4f18743664315a5720c5227cc1c3085a13e23d2c0fd12910df680690151bae355421487dc809312b483283d31ea20df42568048894f11f426c84a68e7b136c31d4049a0ca41dc22e9223014602a41e993db23760ed4024873d0f561e943dd8beb0f4e308c2bc87bf8b5a50a23ddc4db0b5e1044804846927422cfa3d5c3d320ee028c05493db23760ed402487a51802309c26d84691e2e15e43d38c5a8f4b186423e84d91a8d1cf639e8fe3180630a47b394028e7b136423e861f094e1cf41f1c7b70c750df61f18049095a41dc054906508ba488c05183d327b646ec1be8bfb181218647a88c070f4e30143d2856b175a29f411f8b408f4b3d446038c0914fa15ec3d247a78c0a18049cf80770b1202242b085e90f5a013489047a58f7640442cd8f8486fb12b4832907708ba01249ed83e307a63d441be922324521e343cb90350ea247d48968c2086fb488c3d28c6b06fa3f842cd8f788f4b0df47f843e3895a41dc832845d24460ed43608f6707c615fc26e8a9a87c73d9c36083e30d8213742348c2086fb02cc05a80a9283e1eb41be47a38b66234219ec1d90679190e22486428f43187c9fa479d8af63e4a3cdc1eb042d1e1e0128b688f0b0a0494b46cb88864dc2356c3ed0d95104e1f086ac86db01d41b6424f83ce104a0b1c1e702c508b6116824e8ef702ec7284777805a3c1a254c1b509511d9e06a80888bf7183c2fd4739a18a3eaa38bc3091ea91c36308943e8e0716cc83546f38b6a36ba174c03f05d11b7e18392f68dab15e455446cb88a243e2360c4dd17f5034606880888d7f182c3088b6c8d770f948d944e981a213a235cc1df1d691ace13a827306320b2456246b1854a3afa357c39307591ab6018828b11011a3e2ff8ce68d1b11bc2e683cb27ad1a1608e87cc84ef0b7413b464d9e5a193233dc381227a48a2326cb6316ea197c5ba8b630c3219345b780af16a5193610289d30c9a2d6433cc3a900ed19363268b7489eb137427a466189ba161232fd135206519364648b628c93016c04280e28c83467c20645b985fa1ce22cec4831b4516161028526846709b4119458385fa426a2aec61f06fe4d2431d4555820e519a2a8c7490b89148e5e086b12051141e7ed85e884f309e41b244e38222125215dc07b207e0aea270c1a12885137e2db8770873701b4360430f861e0e6a118c34706920b7411844bd86ea3eca22fcebb1cbe055c67d427985ba09e2204c47d084e12f484b908487ef42b418f43f58c3618ba1f9c23f07a10fbe17e878287a318443c086350eba1b848038522879b13fc2f792d30b4d0f163dc863a874300242b04387858609421a7d1850b550ad621e82b4867b05643ec429b86120c1c97442938aa232f2143c7b10dda1d04365835c84fb0e6c83b42698dbe09a4086811112dd09a64c5810b16ad099e2c78d1c84cb163c2984263a0b237349b742619e5e0d92112cc2f0b6e2c5a104c3a10845059617c9116829716cc2d68c2c828f1844827413b8276051c2dc814b09e633d20a5cefb050a33da0a3c59d051609fc68384f31a0504ee09d8eb71e3a13cc78d413b8276051c13e8ec109e63d920a3cced09e6356a09dd3331eb904ce2e591cc82631374629412f8bfe181c1a3412d9ec2169a08bcda5068d02b6023800c81573b2c76a409d82224cf424a4095860a0112049cd1d10d5011691b93d50e5a4672008c32d06f5002e3078ad4801318142fe8344800b010c20094948007032432640018002000c0028d67000202b46af800b1ade35a44af8d65045209a2002c8d50001000e6b582cb1ad1000600580010b0a00044578003001602ac07140038002002c0708d75022e35c421f8092800335bc0028d670002216c0568d5f001602e405088af190609c413b90d51aca0a1c1458d6b1af6038406e85551aea358c6b88133056900060028d671ade00040a88d6d06520d3a000c00302ca198436a8d6f000a359c33d80951ad6000419a833d001235946b4800b01721e82004c00b013a026c004800c8003002c00181650cb21afc6b780051ace19ec04a8d6b014200046b488fb043e0a6a001c0051ace19ec0568d5f001602e44578c830076435c0018031158a359418c8010800b04c409d812d0cb2001435c86b321be1c3c33d88af1906002c0568d5f02ae358c9418d77017200ec8889305025e35e46d88d7107ba46a402240058262002c0568d5f115e320c09d81571ac64a0c0968659000a38b46b64005915e) (ReplayFast.packedGroup 6 0xb2c2e84b59a3ce2df2322d035223642cc26b9129031e31ea2e8c0c90c89115e2e8931308ae457a5abd29306992d4e9d68b3e968715d46054b419cda34947da8fb11c523eb4017945295ab028482e4ac58712371a55dcabb1489121624e848507592afe3089048957709045184583840e4c942c14ab59b4a36da554c2af1461015e0f180e700ad29f60f7942a827b1864317401d803a04f218ac01d0629011e00e804680870074021411b803a046a42cc01d10b1208e00e882290d70074435480d803a2032342c01d0d090d3e00e834e8537007414d4133803a04ca462c01d1189293e00e8f2a947300749124a0d803a4c524f7c01d25c5057e00e815e93a700749ae49cf803a52523d6c01d0f59262e00e941e91bb007446e495f803a4ba24a1c01d1cdd24e600e90fe926b00748ff4931803a418a05bc01d016d00ae00e802a925b00748164929803a40c2491c8ef0b4d247e26c865e923b1344244939a9233044408449158b6616b45f8490f8ca618b2484c23f0a020bdc9f78f8e8fd30dfc1c087e906b5241e2da85ad15d9240e2bd856d15011e8e3d18f9691f70c842d5425f84be4f52479c01d0086242401548ef803a4612475cb7d167e27bc6d38bf4914f021416144fda17213f2443c26d188521d648f8148901f16cc3b946bd99c234bc2798d2a8cdf19bc0dd86bc8fc312e420f47d9888621d2154c2a920511f3e2dd888a811f023c02946cb88ee4822359c49b02491a462d794288ce30dac1b48605060a07dc8a685a68adf15bc3388c6f0afa304a338c5770ae2303a2b7ca85155a15bc55846438c0a1804303856528aa02f2246c511045214c21a0c2f90db244ac3c1823509fe14c2040c42901010cc619881b9036e381a198c001036a367a18ac0731f310b7e7758dd523e638fa124cdc903763b5a0bdce8d1de2376c8f98e4682eb138c0888314801b08a4006905b04924bf4161413d8672011c48e413983c6128c3e78642812f131c22c839e8123221c09c408398ba493c625405d832251a202bc4a30279011e304804389161224015400d801a41fc8c582c32241003620190550452003433e8f610bd1003602b8403001a005c2008229008601748bb83a525d21eb40418c9102320244274804681230464137862901220d1c0bd81ce812343c40c381e923ad020e114840300ba0fac04182490bba0b0a041c22919ae093202ec22904e20b7c869840302e9015e201800d002e4154114804311f609340a092e8808f08a412681870a5a1f64974833102061822006d05500ae0034743905511de3f2a006c229049a0ea41d2822906823d842998083012e0f641f5800d00ae024421e804700e601c402e8de51d0639ac7338e4b1b0623ac0668033054a06e46a1870680bb007c16f8d9b04523d842998f0b11de0ce435b848d09723f1c038843d11d61c1c38c86cb0852372a023c3a506820b7c6cd82291ec2155c041809707d6015c04880430fb24ba433883a51ec2155c29982df087a01041ec8e831cd6399c023805d00de23ac06682cb1c96443488881d722463daa1a0c08302eb41542f440978452025c0ba8271016a093416ec39302dd05d61c9822911e609cc05a824d02df4bbc21040978726010c114935d00ea0b7c6cd87ad114d020e11480432552434c16b824d11e60e940418057012e434c0068229049a448415092a911e6155c15e83d9008605bc8938de51b063a0c02e80331c9606e43f0416f87b238346d08ee700ba00cc74e87e0812f434c83f92a911e6100402b85cd09e63a2c80d814309dd024674088ef1f81015e20080571dde05ec7e7408380ea116c20f87d9008d01761d2807325d2040c795405787b20fac200805d01060c640fd812b001a08a404b92a30a6623cc02b907f049a061c1d290f10b9a428421080911c89015e02b912081231e2c83a809080af0f641f5840100ba020c04b92a30a660c640fd812b001a010c0b790eb030e43c4722878b0d221c3c02b80919fba10f4048416f819e0b0a04bc40105ba3faa041d0d51fd501762009055202d015e114935d061209340c3852d0662229c30492ef09164fea006c40120aa240c02b801f004e03e4041800d00ba05d47e5405d81f20c2411490eb0142017495140838452010c0a890eb1f9e028412692a30662203a006c05702de0034481840107d6400c07281db019603d41848229087a0d0475186b280af010c114935d001a240c18c840107d641541ec890721d6054402b8073014e4a8c29980831ffa402c22189148107020c033807321d605448d0800d12060c640b7840107d6032c4878fc08107029c9518533014a01c403990eb02a20034481831902de10041f5905507b2025c48a8ffd01060a84890491581221c2c83990ef1d610246475900e810702446e88ff51d5e10a40db8fdd22f6020a487c1db087a2b140778eb0920f08a4021809b00ad0d0607c805da4ce0932006c9030086241c02e80f306720d0404d800c920f240c2008229008639d4483824d23424a8c19883250a16026ca40800c920f028402e8e8a9207415411488fba1a609c416f85e882df05bc2008eee91e745dc1f58cd691df05a41978de2901f385c285880e91ab3bcc77285451d8123462d5845b0b4d233617193ae903b12a440e80509183028c04f84ee91730f9c92648af8a36169a023c0470056)) (q (ReplayFast.packedGroup 6 0x48a49de878f09f630725a1c01d00120ea428586290ad6005c14d83e7265e335c13685bb008e499c23a8a9ba4520c743c784fb187927d62d7864c939f0814a604625937a16dc501401d803a002403b86150c6218943cb8751139e15d45ff812313e9273e4d2812314f5189630a857f0ae6273c3128a9e952b43cc0df4a8ba03a42fa53fc7670bd1292e139800d15aa060a4e7c57f0ae611a4546491d8c0a17f402b490386ae084c0948e2f1daa09a42ba859692030624414818680af0d2402b83468247137446b4057891a3e5200ec009002e15ac314850b10ea002403b939f003a12d431483190ad649241d592412106018c1c88123265e335c93385bb064a0ce47de8fc51a5a38bc739831d07be015a00ec50b0c52005c2b5801d10eb0e9c9ee826d0f8d00762858629002e15aca2083ab248212bc1c8932f001a499c82f801d064a06223e9c0a30166085236ac10717d5191e2d985ad186d15661d189ce815f185405745158b661dc2283c04309a91096305877121521bec3d8846505c6141a087c5af25bd002630a80090b7640e2004c56b0012043a125c0290495002630a800908ca0f2421284578ada15ec2d98a8c884b189421243c987924eb421243c9a75a0f22212ca9d0aea31621f8cc310aea2a2a1e4c56d0fa50cee36a89030daa2d0c53f428b98162992104cd2505163c220a2c4830c1100265f68009028a48642568629002e15ac62188870abe0f243e34145a43244045f68357001218a42b58145016a02cc23783cb08ae191c05e81bf06f20d1c6d28c7b0411051630a856b07e205145f6800906ae109419d826f002e1b3c0f481ef07f231ec89b80ab131e3f32212c6290ad6158c42b83491b4a07cc1f285e907430dac8a241458c2a0d5c314860b002e15ac1d0826d084a17a42ac80bd0abe0d1c28985150c621e3c6028939028a00aa2acc01717da00242b58357074209b41e485590f8f24b452744258ad60d5c004862908ca1f1c05e83471b4a31ec21247c797da0d5c1f68fb2874318a41d04009a2020022367c46f08e202da004c0090809043e8b885e880132fb4087800904da09bc00b846f08e20ba4232801717821092324d3930f610fc61f885e88013002420242098b9a0f2c32382090abd191e2e683cb08c507e64f780b712721922004cbed0012185431887970ea211bc087826f002e11c405b81430c521194212826d0ad6191c28985c71ea2157c1f68fb3064a1824265864f03f1191e30a86310f321bfc9de837f18660b8c9ba44258c2a1094312c4dd211510965fd908b269e15ec54d410f821e10162b5917124350fc631887990dfe43020b4c34502d20d3208bc4e31495043e90c856b0c521f1c00b8bed17ea11c408780090c2a10142b085630c06145c1f89387099a045c4a182d905e624e4a4881071dc650c49458c3c821f2fb4238856b17ea00243148017021e158c38d85cf16d20d3208bd3750c8d043e1f28bec80132fb4314856b001211bc2e683cb17ea157c259810e8013045c2598009064a314a004c4b3022e00245f684250ad6043c47f862910e9109608b826f00122fb4314801708e223fc05b81f50c49045e00488ff09de07d49e0400997da18a42b584b3001211bc2e683cb17ea043c2af4009896618a42b583570012045c3e3400989660d5c004811798a618a48aa83b0821f15642ab840d20fe17a2004c4b306ae045c7e48fcd0c5215ac00485610e2e173c7c1830509e63b54a17834303ce2402004cf3b1f9a18a430186050a2a00241a48da503e63a9421281491f8a13546a780f3097650c44c78f0f1c5e043c13f8a948c8f30cc96f42e986de316a08bcbed0c5215ac08b85130b8e1b3a08bc6150c621e3c39784b306ae3f345f6847107b218a400b811705d2191c13780b7123a314e19a8fb2923b12cc1ab8fcd0c1211d481e891d2862263ca078c3c8d9f0f942af464788e20f643148533002e15ac2b0820b1e76173c2ef83f1270e02dc7c68d2d0cee3f140eb80c5059a111436742e98a66181428a939b1f8a111417485590aae3dcc7de8fd105a6166c3238e5885d318a4299834506923cec6d281f323123a948a28fd103c23e341748f72822f18a4629826f022e316e1b880b698a70c141a2834906de476a5f6d21917d9310e28b8c42986b139c27781f109a52fb68808c34922b2fb448a8c0c8d0b180c342849c986b0ecc314856b186a157c28a83ac986b41949118c349887180c28a811b093930d661a8ee28217042c0ff8dfe90eb0d5c1a381f510e930d63608579269d308e02184cc822f0c1408b8366981715e45374c07a7da19325f6c9150b5e2fb2602cc330ee12fee30a84db21152fd62e683cb0ac52fae9f89346857716dc15d4bc1a63a0de40fb8043099d2ebe3018560975b0e8c08d4b7584da082a5b7c19f113d2dae24186df074600ac52785130f0d2da60a180b68cbf137432f4b63a3ce28525acd12d17f927c60c794688c8b1e3481a90b309ae374a143d33f09b6064414345d188f251ac85a435596b20d545b192291dc62da43c687990c8a1bfc85389f086ab2d645b1861b0c621e6437f835502a22da485385d096d33fe44ef435586ea0d525b1ca0f13ad2d665ac8b6316d11b0626d86c096d3479c5d74b63836600e42e8c2fd205e3af4445867b1c021e3c3cc844d0dda1bfc814835d06fe) (ReplayFast.packedGroup 6 0xe9c0af411b823624549de4355823600241aa41a38346002408d850b0ad614c411a8425170a2de43368b7c884b2c043268b3b0b5e2d4a0d1c56b0012191408d81a30c364b7c318878d206a2d642d6851f160219320d1c35517022e144eb85ad040a109426b84db10fa2dfa095c11b02564e7c11a807709c60a2c0d144e38012182c5c28ac913ae2de402b8615277e4f0c3d8859b0c710a2e1458ae50b5e2bb2145c5b10b6e2fc20d1c60b0c6a1b849358b528257046c095800906aa070430581a30af648b44d241a3a45a27ca095c90715d216c4606411b851615fc3228009002e15ac2bc8077273e22841d383510256232c2cb800915a6005c015892d046a046c0d1836b035218c43c7878d0db240d427185bb26ce50c49358a5c89c7005c2b585b9141a0b0c177837a82570a2c2bc8645074e15fc09593db09c5165e2cb84b504263b52271c00906a217742ed82c325fa1652095c0090c8a01dc2b588a1074e0d449cf837509c616e409584b51f6504ae00b856b023604aa2dcc2bd14fd04ae161804d20b6158c81d845d01661f4c8f681830fe204ac4d589a30b7226822bcc5330af1165675c8d2b07be3eea2bcc5790b290a2e004828b15a64e7c11a864f051601dc2bf80090c16195a0d1c1a30e55195e51689a126f62962327c64f25bd138e9c3939b27ad0a2e32b81c10af215fc14584e28caf15e400486570cfa3fe44dd467d801215e432b867d0e2a1eec7df47158c362c0415892de8cfb00242bc86570c3641f232bcacf27922e9a145d02f212a0a2a322c645273e08d438a80090cfa48a42bf878f0db2195a3e3c6d70dc6421a38ac645273e08d403b80090e2a15fc30a922917da1e3c2fc86d906222c947fc89c48e2b002430a922917da1e3c2fc86d90622267c7fc8a428cfb29245808a5a89f719f42fc84fa8cfb4ef491492d127a1195e5bd926b1679193e58093d08c8b002456986450c9e18c43c6903516b1193e32285330b2b138c2bf85948c8b15ec2bc8a79001215e42bd8a5706aa2b4c318878f0f1a1b6481a864f21661914360464f8af2002446488ea851728ec555871505151656914878d206a42cc445844d0f321bfc371878f0db22934417926b1f0250ec7df837f03b63c4a271c00914be15fc5c044958a16005c2b58874868f03fc1a3447b93de07521fec50b265e0e449ee416982d23e743204175874e05d219cc6570f410b760a0811916dd0b5e5578a8d1546483454b423185ae09ca0bcc325067206220bac50b0f8d041653b857517dd015e3b890610b622bc200ec01712bd002600e80090752041402b8595001205d428688170c2a18c43c7872f0db208d42d385bb277a392461884910bf2302a0bac105046a015c2ca8009003a005c14d817510b2009c3c38fe9046218540bc4231a8623b8a0bcc6310f1e1cbc36c8569062217e42488c89153505d630a81c125be4f442b4842f145e15d456f410580ae1654004801d0ad6005c14d85311a3a0ea41d286030bfa05e43c384e7020a08c41ab84b301e638bc7548fcc820b002400e859500ae15ac1d4861502f214c428885fd0c06005c14d8141023204140cb819d05ba05d405a827306f20d320bac0170ad60ff42f4893902e90ff67b0919506990b7631887970ea211941fc83fd0c9e2f0202bc01d00120ea402b85950966240a0bcc01711a6257a02bc01d00120ea402b417588f619f41a640578b2a015c30a8235092a479c618405780ae02cc05a8009003a16542b58017053614c446985fd147209cc0a0834d06f21854318878f0f1a1cbc81a84e31809015e004801d002e0a6c16e885900ae05e42968175113e040c1b5489f804e005c411836482eb00240bc852d046a165430a8175092a30c47d48e48892b18c43cc86ff0f1e1cbc36c8bed210a17e418890a7139505d6004801d0b2a0b740bc8235002e0a6c42c86150c621e3481a81411146041c24a889f02ea301224ac0270842063c24a81a509de47b224ac61502ea30c49de920f035f311c2d78c1882f315ac004801d002e0a6c2ca82dd10b2015c0a080270a62347430185fd084212541a68f2f02f20ba423882f10bd105e62b585310c06005c42c8179035e041224acec905af0b5c15f41798ad6005c42c802707ae05e47cf82c480af007400b800905ba21640a0856b0b2a0a6c48e80570c2a09942ff8235092a41644518107020a3c640d180d112720b0a24ac6150ad600244508a4b020e18c43c7878d0e5e40d424a8c05a25a30c255ecf6125dd292e78c8a4b15aa3012451c6310f1e1cbc24a93bd26d2189632685af169106be0f781af21761332271c3b9092a421408388a316ba4e8c50942dd801216542b5861509c634748e28235081e0b742dd8c3f0c621e3c39786d90c162fb484285f90622272c5a593bf1579138e30a86310f1e1cbc96f93d1183a138c46486250aea26aa61fce49186330fc2ba8a9298170c445a585b71579301678c942f068505d65f6847908ee2d742fc847908ee05d45094beda45e124248ec0170ad624740a08a389783046468d4b698c52173c137856096870fac006932e8b2b002400e868d0ad6005c14d86290a162da44508047261e0ea42738e9316860e945278475153616ec66b83b508ea48a43c7872f08d630f49de900d0b2a37846204b69801200741d4801705363a4c933847509f7))) (q (q (ReplayFast.packedGroup 6 0x7e214fc85900ed088e2d78bbc843316bc56b401985b211fc0268223053e006425783511f9e16243488218853f0134290401988fe163c111804d054222841a88fcf00320a7c1fc83e70f9e13ea14fc35104ea0fd42d78a471d0a2d4200cc58f07b214749cf8f1104ea0fe420080191e7d088e28282d908fe186c026862d0f1e1cbc9b69395046a16c42d7939f11a6088c257835104ea3cec14f93a3210a27f214fcc1b04b22a1a111c04d26da08d4469939f0c3618b43c786d9258a00dc28e858f04ca13fc1cb8af701da088c9cd84248433186c316878d0e6e1e543b08b4916962cec10c8b50848b4bf414f82c6844708d41a882751f9e3f1c79f840100de0e3411192a10f820912282c47f009a01dc2c783511f9e0fe421242d985b2013432b8ff90aca271a16cc04d0cae186c31687990dfe4e542d782d9214e27f216cc61b272a16bc026936d046a11fc9cf83a90cae0bdc30582d91ff227b450189ff0a0a20c216cc61b272a16bc2d8804d08fe195c31687970ea20e9c327818f0cda21f416c84d711ae26ca336c61b0c5a1e3c3769129272a16bc7fc89e085b3193c43e8197034e23041bd82d9274d195e33c847e848b1aa4122464f89062d1463d45cf89ba47d22bfcad30c5d15e602683f48acb16bc1fa42a9a4d601342b28a3f055229ca2b7c23f24d511c63c884708acb186c935865104f650ea290d3d107e913ae1d484b2897b16bc51940199a6200647e544aba25a2d7a23fc47f009a186c316878d206a1fb4a1444a7809a1efa23fc04d0c36148218dd4c115f5086623b861b0a0a08641de854b063612aa238c60b0ee5115e2d88770888316bc4d94413885e2b82202c61120c10fc63088ca286770cec2b743e58c3e129a1e4c0bb0d610ad606182b48787145c443438781be1e6a19bc0270f0d0b5e19b87a485ab03c423f42b38c220aca13fc60d0ee509ae01d90d6845f00ec5fb421d87be39da0cbd4251419053e0269428820b12cc7e74057a43e1a142ff83eb0ac9015615e925c809b065c08283a9009a0b5c1e4404d80ae09ac0cb8105075214cc004835100aa173c02683750785013602a8197020a0ea40268009049a053c840820983de45320a7d43d04990156026805704d600241a88105045e0dd416a404d832e015c135800906a204141d48533070e0dd41f2800900ae15ac1358105070e0dd41a88f091f6214cc7dc804d0ac63ccc13f931f21da19641f584131a49013600480570ad609ac0828197043a0e1c1ba83511f623ee422085e905e20bbc29982a104e201347b780250052086c28b80550d8e02cc1e5859b029e157c7d785ff084643cc6d184cf21d64bfc1048b40870f527c117c56b002e17a41778471045e2fd42cb422f845e09c41bd943c843b015c135800906a2065c08283a90a660e1c1ba821d05aa0f962e783c38bba3ec41508f8707ca4dd40668f3304360b3422b42d59f6215ac1ec80170bd213ec7dc82ef05e244fc86983cb088202dc6e18f3303ae03041e183eb1a49087610e85cf0012015c135838706ea065c08283a906a23c247d885330bba0a847c383e526ea03341448f330436101210ec009070e0dd41a88f090012015c2b5826b070e0dd41a881051f623ee422085e905e214cc00b864f00aa022449c8f331b86075c16a827f043a01a406087a8870f0e1c2ee856b00ae00241c382ef08e20bc408280170c9e165a1c3c197020a0ea425e8d4f0012005c1f88387005202249bc8a0c897b0afc02b44718c0e1804983885684d7041402b8197001215ac1d485e70bb6195c1f2826b26e9115e141907a880b0b3483d43f1874600aa1f6c4ad175a127216bc45707e216bc555857518d9065e16b8404827f065c09f948e845f09c4117871c87cb09c411482be80ab15ac2f4801700ae24e4177853305420024138822f0052086c38e842106ea3ec47d78fb91ede110402a42d78bb615ac02b866d114200240828579002e2164013846f08420d441f2827508e20f6416b82ef12720fb489f949921d60f5c2598fbd1f8a34b47e88f3b1ee60e241428f0487db0f6482a84eb07f21f047de8fc51fa23cec5628f0e85af15ac02b866d114200240828579002e2164013878708de10841a883e504ea15fc004837506a204142b584bd07da101c33b8f4905ad15fe013857f033a21aa1f2c56b11420f640048533273e0f9482a83f90c8624a433e85df0d6e19dc7de8fc51a5a3e343ec8f3a8cfb00242b5856321aa3eca336c5e700ae0afc12680290761195e73485628af315e402b810508e215ac178921a8c9f11bc2e68bf50bd202240264645834e141a2cbc71d127115fe0138a0c8af3015c0449171058513460df84d086ab186c9f5413189b604c2087c10f14de15b4538410f8af615d45f0405786aa18549de810f0aea015c54785b7147d15ce4ec85af13b5043e0878057186d0d560828355075215ca271c563270e138a1aac3550ae730cc9de44fb8bd2434c2b144e3899a17fc5d74425a05e1e6437f93e311150d569cf823509f504ae2d88a8e823708148a1410f8b6e16bc58e410582362084087811b020a0d542d7812a86ab046c5418575182104ae9da812a821f046c2b9857f00122abc5308a8d0c36043a02bc60b0c62015c3c741a395ce08ec53d412b8012295c2ba8b828237191409581a306aa046c00b856b1142) (ReplayFast.packedGroup 6 0x1ed626e87b4868f0d1c3044a4b8b7a1932521c6290b124e7c63883fc8f6b187ca0387b527cd28fe2db846910d10a6614c8edc9477120c9614a37845204b2519c95b135e431c5504a2f847e2ac228ac60d0a291ede9c691148e6f136c39b81910f6d28b65148111189d28866268111144d28560888a9892bb2c1408889c0929f253c4a6823f12b92836388863a9417180c3038f829253369449489f4940319243d049f5890619b24a7c241129d27ce18288dc82bb05741a1439f8b3a368c301839e841b047c10645d3816202cc2e943ed925a0fb208cc19f0232510a4efc6d90dda26ca1fdc3f907f63f3a4edd0e711190e7e2d585a708b60e7a4ecc029049926ce85a85550a9124267b48ad8836b136c0da84be8e6f064495a45459b6615146e8465f9fba15147a5412b9eb204ac97541b5836a24da2f7c413046a26cc32f8b010bdd197e4d9890888271cdc00481170826197c99d8a008e6f197c08b841314023fe45c7465f8e6e197c9d64737822e104c32f860b245a285232fc65f0b6e002489987990dfe3e2420981170e6e423458449d7a25a285232fc5b70826045c822865f0e6d26ee8f38b5e8f7f479c5cc465f9ff22b3a209c65f136a104a32fc5b5082626ec00490450f7e081432f8af28f7f1efc4e349cb82223bda328c2e30ca126fe2d994289377104c4dbc5b3136b0024a1449a58972415a209c9a50af650a48228412936716cc4d2857b285126964d291e7151126962d989a50c1648b24d2d3ad135524268f38b4a8bdf2764102865f171509fe305827f0bde37a2479c9f5169d1efe7b489b28e6f1cdc4dd45cf8b6a16cc55c44958a3a1efa140c2810b9d08ce28b823280af12b402b42d58752125201ec03d05a911eea06847a8c8b029432248eb88062d0a473c7d716d5234e3088908911b4b6c47945cf887a223227ac61f09e900161d180048adf0bdc17c8a54882715bc2e78412900316ac468841e8ff716cc94646b78e5a13ba2e7c61b1bd915be2da84130b6615bc55c43af883606fa133c8010d6e1fea08bd39f022d08c6a1890c48283274c61141178b9e0ea408b85cf04ce0a5c42c88d30b1e09944758887075e17f4302860304620e3c0a089fb069a451c15f43af910e09943028603052e21642c7819d13f60e3e1ab810484cf173c1d485cf022e221c451826711a618142fe838f066e0ebc43c438fa2660e3c0a745cf80ee045a145c2e3077504ae2dd8dbe822f411444388e7022e0ea430a862d0f2a1d843c787990dfe1e5c3a8860b051650a409585cf136a2bec08d8a048b9f173c4d249b58b622bcc9f38af8935b048c4ef49a58b6e2b9c4e789b690d7305c2d78c40822f411408b4477979a16bc5db43f188ee0fc208bc88722661e3c3cc872f0dfe50a408b90a710d51ba605a86e893432d244648b4a860f52040934233860e08ca145c28b28511b062738fcd1f7a3f2469683dd0d8124a60fa8c7a923b29ac5338a65204629c2487c50d114512f608892bd24fa18b2220c441137d04ae09584bd147d04ae26f812a921b137c523490788c248f208bc903210a045c4d54903946a16dc54348eb8032239e6a68d1c91972d5c1b348a384ca01da44fc90d25dd10be2488c1c882716cc2da8aca8433104c2178218910f15ac68e804c8293052488c80aa90f328e40234875932e10444c4486ba86e4e5c4da486187321f542d44857a7662182425c40f238920e6587807b18510a3e0bf8181051d20c605981aa905f1364825482185c64e62403c5fd0bfe40ac29547fd8c1a46423f8c51907591fb623484fc8fbb169c2d48519083d055e7778d571d1637640ab87dc88cf455423347db8266169a295d31d0a56133a3ecc02b083a0d3a3d4c7d70f511f3e2d986348f7f4ecc41c47a991de05123d2cc1517e61044604479b90f21e1e2dd92ee8e3b0d9438e837a8b4b49348cd85a48aff08144a545738afe15cc65647378b6e2802342d24d0e6e1a12244c1a10912107426947378a3216aa14cc29907c24d946a2472b9a7a3f9c1ee8fdc8e2b239c711884a8d6f16d43fe46b1896204cc21246a989ba3182342d319249a16a233ec4dd18c5195e27386568cdf11642d4466da866133a32bcf671f99165603d8d528aff1f6c0ac81571bc90a3e337828e8af3112421f8d408ae732e466344fb89f633ea2b2c5650a7614f47e145659e6a14e47a045219482392451b45059f7a4d8c69644fb9e6a0f7479c447f89e63302212c5a70b5201d44774001805e00b400043f58b2a34c47e583dd1f810e5e241864f0726134a18dc549253a42d2154c205009a4be200cc2a900322e7418d8b8517261864026862d0f2e1d442e7431b80320aa418d8b9707522e9c68c8b9286371864026890e8553013400c82a9285216bc5c4937d17150aa60268019055219e4a149133219e15ca154c019055201342bf42a98b5a16bc5c74019863600641cb82a90c990c6e00c839707ea193430d804d0c5a1e3c36c926b03821e5c3a8857906364ee41588a0b13590c6e4df93a3040a2c0c1d4831b05150fd600c83970c9a0aa4026861b26da07042128a211632282c15883f4884b01347b48ff9137d0aa630d804d0c5a1e3c36c86ed0f1a1b8c3cc86ff055109fe316879104fd0e5e00c861b009a18b43cc86ff0c9a4db41c6c2351f110b668968c26841b083440341f98d9e)) (q (ReplayFast.packedGroup 6 0x1d41c983990f5a065c11a8421081e047c63d89f50752051426b88c122fe23e40fa80610c2602249d3811d093604940ea831d024f275436689ea824b052c308831d17e6296c542411f8756042c2ff81688217133c30484d7118245fc309810b03a2205c045410b9f364e9c18e8127021616dca1340e3872604bc04885e902da0b0c22d84210b8e168c29884cb036204e430986ab031e065c11a85bb01c60ea403b8fe50356027c030811f0a4208040ff93bd054e00241568dc081c7065c1d582c3031e14c411a85e90b9616ec071812502ba11ec0e9415d82ba50e43e489d482bb3e6c0b74125a3f63d5c0ae812481c70b0c29882350bd2172c2e385bb0c8212cc0bd81731eae3c34071819b0d6105ee2598f9b031e11ec377834302f605be88e816e82f712cca1c81ff051e27520b6c12f012217a41c9845b0842168c29881390d560834067816c82df05ec0b7824482f72f64080833882df4ef42db8bb714022ee20b6c12f0bd2168c2988393031e065c11a85bb023e297c0ff4139825e02442f4839308b610842d18531099606c42f485c70c5502461c9807502de1aac265827f0122142c52790d32142108422d84e2812309fc0b786ab072601d404890e7018a3fb4210850d0bba169a093cb0f14022c12085cc1f140230a2080cae30b6e2f0a062c247005502460bd827f255208d40b7818f072604bc03a8091048e065c178802b1e1a1bbc2ee8ec502024bbc9c380c5069a184c085804d0c5e18b43c786d90e5e049c32685af1341049e188912b0bf2124423b410b821627ac88e89d482173e6c085911d1e2a2f3a085d2590c9a52b45aa40c586a20064062905b0215031678c810d1c51024613f816f01223fcc7f281aa812305ec13f92a900aa05bc26586ab025e01d49ce81a7024e06fc11583af0a1a429405b88e30c12492484980b907b203140b6835702a2061445c862b0632024400086590d0e43b409c829905a208f471942d19c8e387c71d82ed1c350a6614c878b1db504e609c82d109e639e2168ce871cca39ec1768e628273396c7268e4f05da394a048c1390122331423f8cb0812334ec07385790122340c2798cdc812334cc0f184a3012214f469e4139993232ac6568c9f194a14f409c429981ce329a0b6cfb11f6a13cc76640c58c8222e40b692610d7a3ec47da84f3018a3b3a000c00100a505ee1c9819702f50a3610289c1143228fc503417b84fe0e4c2ee92ef084205ec1238fec82f70e4c13f816f0bba4bbc21080b301464e1c02a84cb0d56063c09780750056272410a80e51eae03ec1d4905b051a013400c857306323fb41508d3d05be05ec00080c710e61cac02986590d0e04dc2798e5a851b416c954823505c63fb415081ff02160d4418c828d05321aa42bb88d509e60b7a146cc03050b13742ae410b83060fd4085427f8a620e4c68e84210a2205bc26586ab1a3a028c4e48089058a3fb20b7c5dd02dd09b66928f33050a3eda122cadb14022b620b7c39300ea05bc97780b5014611641cb84cf2492122c40682f2841b022c044824713b504be0978e42840307fc00491330f1e1e54376871306be24720ffca53223a29d20d8c60920ce04044e9414b968e271459d8ab70c164efa0a4c0c300b104be2ed92ee823f19d408f828d050a3ca208fcd17050633f208ec3191a7102f6020806f0886444204dc1ff0069015e0a882011c15006e0028e930099001674980190c523a4c00c851d000a026c00d80bd1255006e28e8e930032006c04d92c900ae047411983ed125a38f42ad411d8a3a3a4c4ec809b00ae4b240af811d210102f619b84830dbe4b240a088dd13a60b446d880bd0bc64dd202bce930032006c002809b0a3a015c256811f1c7a06c40e781fb0cf5047e00d8e93000a00642738a7d0286523c08ec18f285216b42d9814b241e309a02bc20d25921214621858d0ab20f0c5b4826d0b9a015c05b89ef2921006e08e83570a3a4b240028e9300322ad400d86df093a12d42c688e707464fec12687ad149e111c2ab83488037181c2418487092e282c0978fcf04da02b400d858d048a052208ece93013714746199428800b047c08e8e930032147424c835701361b7c12689d3088e12647498019023e14741ab86df000a126c2c685e1075a0e44282891504fd111e2998f111faa3f1c2238f7519c6087c3268f690d8d026e08f8357093617547e74005823e43ac031809b0009156e27889f288930f9c7e743dd80ee0942095c36b0c0a16aa07cc78f0f1a1d0481a812a817f02fc42d40c59dae0f7c0048d1d0a1a14740628ec701f2161c2c082850a6628dc75d40f9a5de0b6c76b83df00963b0c68e801707261eb418c87630ed243b433182ed1d764aa42ad9267227e365c3bd848d118a03fc07c868085db14f467240c59d86347476b80170726002418c851d0596031414685870ec61d9487686d321b60bb475d82a1091a3f94015433186c649ca11ec6870e0a128c22487c30a1107961f083db1a650756643833107ba08f2085c9f91302042c5a3414989ce3f34360898f203a05220e9c1d503a607946914a0b8bfe282a52fc00921a1297617092ee94b727e457782bb85ce0aea2a7c6290b16209c4758bc110190b460a094870a9d088611082d107350cc61988e9b066236446f94a599f2a0d9216fc2df1d0d295649b90ab23f9) (q (ReplayFast.packedGroup 6 0xb4793804b1d76055470a81c51d3e077c0798f3f0cee0f8444081598cb6199c1e48f2081e7126c6d5846507fe056427d80f30765056667d803b1e4e01a41f488091e823bd46898e3681e73c9c6d5852f1dea344c1638aa881c3054402582131d75037e060846d00fd033e0678e5e8097012c67d80bf82a2004c875404b809607ec79d81591c2a117c07981510d6502e62798f38814303f40b1409b83b63ccc16b8e5e80a314bc68940139182004c79a80a31d563cea009c09f0142028c0288f391e7a13cc75d89351b56026c0098f368137014479c84f31d760374793809f0142028c49a8dab01ae33ec21f809b071210a405c80810cd2199488687010f7a136420a40b9854a3c82009c0dd1e4e035c67d80690082014479c843f013602e4051809f1e420e4c98782cb0842164c00986c321fa1b1432e8673260a1dec0f08e5f02a222ec74f4013854a0b2c1c98041053a499410d80131dea274c24580df017e07840f18e9f01f6397a06fd10d0cba0efc06d84a323de056c72f40db8f0a1dda067cda51d3d026e79d809b01463aaa04dc3d900a23ce427d8f3507b63cfc06c8f270082014479c843d01ae3aec0678dab0136199c06c8f2701ae3aec0678dab00d202e479082cb0ce6076c205816b1cbd026e06d84291e6e0e4c04d83ab0936385206dc82b1c2a05dc205409b875a159c2978ef480a301442ed8f4080a33cec7348f350896038479382cf01b633ec01d80d51b5600b403480df1d7602e404f83f905223a5c339865d0cce026c0e9826b00a2054422f90e51c29074e3c2852f075a092c1508b211c2a126c0e9409b80d233ec01d86730cce00b47938d131dea026c135429181be3aec0ee88c11e790a3e2469446851b163c03b42458df235fa115c1a104550836004930c83ff091c43c411b94da1b5c39f884b240d04260848a2703fe3134307922d16e60a3408d824517ce0a3c0a58235048e0832147c1ff02122dcc5108a27040a0a3c11a86db062d0a3e0ff810916e628845138205023631341228be7051e1cd43aa91fd092613dc634847509ae3fda147c2050dfe1a9c1c2882124a50a366378c390212289c0ff8c4d0c1e16cc3b98731039a2dca129c5ad245907fe0848a27187207fc1298c6f0b6648b2129c1ff1872046c1468235048e2dcc10682530752304a129c46904a5083661c824517ce24f42d7820d18e616ec82c88830fb22eac182826284a70424513820504a50a3608490450235094e35490a883870acc0e186a10d4a48ec84786fd062e0ac41c2411b95622c7c0848a2702362c7c5b9823b05ce042451386f70d92165461c422b8ce2374a084cb7304a62c7c0848c6909b61844115941718de16d4120828d06ee18d42dd873f0dc216a4188840f28390a3630885b5048218d49ff942684a7042463484db045609145f3893d1b9a31bc558823f28be2eac9bb82530b9204cc49c88a684a709145f3822b021231a426d8dcd18de2ac411f945f17560c141b5819d127a248a084c22b048a2f9c0d08671021108ae1228be7038231cc49e8c390b5e08ac626860f06ee1cfc1298c6f00ee216419b8cd518d1094e6398c39045631343818a2f16e508ae61c867918de14543d8824517ce19e4637822b18d2068443e836b09ae0c1439c4147a5ce08d48a88146848b2dcc129912b0dc20912129c253237e1bc41224253846a094c17182a3057e2c7a129c37f0dfe094a13fc1fb1365094e308837f052a1bdc37691bf0c6a0aac58f8c390b6616bc6378c73102e2dcc513811d048b1ee43548a0c845730e426d8b730c2231cc323904d0be2383a084cb7318c208ac6e98c7b17ce31344d881088457063c0d08be70ffe44b210ec60f28c108362d985af18de4bbc639420183521f620ffc61116e507560c792b483a714bc1d941d189ba4d843d041ab80da47520d1c95d158d05ee77f817b1dda4bc4563419b89d612d20bdcaad1dda2c6a0b7c63527fe18ba0b6d09f216905a6097926e82bb276420f414b9b9a411209cc621063e520c859412f8e5e1b644e5411f823e2cfa093c00925b9047e0938bfd023e2ffc097813911062df452f8c028273047c15b823526960b8c15f81a2825f16ec2de92ef1801049e08f8bff180615b415b862d0f1e1d6441a8a7a823f047c2dd85c71806013486841258c5205d418291e4823f3a4c53d8c01167e047c5fe85030b5a08fc601804d1ef9047e08f86290a1616249cf855f0ac208d473482530bd20b8c601804d0521047e00c8c0282270814089411d8dfe1b84378831a821701942c7810b022e2d1c308807713f22fcc2079045277e2bba085c52f00c9038e6048b4713f22ed4066c191223902464fb85af13d901961c98065282e108a032c393025e02442f4845b0b46108429885c7146e04bc04885e90b4601941d480770726038c63d8531032e16ec06688c1274d033663d84d7075208d431e87b10f721bfca1c808d0db20e0406687710bd631fc63c81b7024d03362078633020244ac146814a80cb04bc04885e90726116c21085c700ca0eac1a88fb31f0e3ccc7d88fb71172100416680cd1f5a349421e821c80cb038c09780910bd2168c1c9845b0842171c2dd811f00ca01d43d6842102160d5c78f4065825e02442f485bb08b6168c1c984210b8e038c08f8c7b075224a4460917f096a019408e411f8a62) (ReplayFast.packedGroup 6 0xbc06180591d3e07b40a68f3f1cd200ec79a838900fe09ac05e84d9221a0f1c299805080ff01cc00982c9016e115403ecf4105a63c8201dc04b1cd23cd426e809320aa33ec0a68f3f00b23a7c03e80011e6e0e24049905519f6053479f80c30076012c22281dd00de02f4339910d0e320f1c20c85bd017d01f60f6807300260b2405b84551e820b3c03f405999f6030c0018e15005e00ec04380011e6e012c22281dd00de12ec40e84a90d3219ac04c82c905ca3c9c2f293cb00b20a8403e8daa81273cec0498e9f00e6025c0f680cb10ce33ea065c0011e6e012c22280031c2a00d4009803b005e030c02986590e0a1c0409a82c9016e11542288f411e6a0e243de8e5909b216fc20c40978096000c70a80351cbe025c67d802f0186014c32c823d01e5025e79d83f903f6052408f40939e76012c0008f370006385401a80e909760cf42548cfb0d2e414c345816b1cbe142407940878006024c70a404b9e763cf46d8804b012e032c04384fb25fa36aa065cf3d08a6012c009847281370f7c06d40979e7a012c00981c7006a000c70a8f3d012e33ec01780c300a6196432e8db11e6a021c6d5809b1cbe076c06581f71e65026e79e80871b5601c4025811f1b623cd40008f3708860e2401a80031c2a025c67d802f0186014c32c87050782188c32e804100de004c64081f50196076404d8e9f1e6603ec9308931067e3d048aa853f0056086c31f80eb01da463424040cb80e2000479b8443008201bc00981ab0ea5025e025808b80260182043c0031c2a06ec003404b87b2000479b8db11e6a0e2422180031c2a00d400983f908020ffc79c8cfb1e7e032c0178053002e196438283c100961592024c17d1c49000679d80031c2a00d40458dab02c23cd40438f39000e03040dd81b91d763a7c02f8cfb09f6000432c80971cbe08f4024409781f6058a043c0871e75022e1c98f3b0006385401a8013011206cc0198cfb005e05c41ec83f91e72031c029865b0cfe022c1d8848f095a045407380e9019d022e79d817107fe004c04588a113a6025c79d817107fe058479f80130112116422d8f3d21ce15942b18130812f3cec0b883ff0026022c45089d301120e4c987842121ce067c04b4171802602241c983ab0cf21aba019c01300663cea04bc09708b201d40018013039e07ac79989310cda1f7202ac98b06d501263418f3c800f3cec00380130067100403040079e72000c70a8033006a33ec024877b000e196421486931e6e01d40b08f3502e23cf43558e951d3e12e425480551d7505c601a84f3047a3aec0ac8e5e82c30f9c83240499e7233ec1ec84fb07c23cfc86685530a9a0e4425784b5092e01243044055800638540dc80e90cb2196c3498667032a000c70a81b903c23cf47998459128601520acc15902ce3cea0acc1e70026085a0a4ce5f0006414c73481871e6a05c467440ef80261aec0e38d00812706cc0dd87671b55021e2278013079d01fe2f28f2680ab3c841e48f268063077c01a86870d261d4c877819305920c641ac83731e6500b67a082cf1e4d001e3bd80bb23b1000e001815907f23cea001cf3b02b2000c1f38f34800707140b98ebb02c2397c0ed817719f600ec79c80cb02b20f64640843d056a128c2508f3d07fe3cfc00b80871d3e01ac00386690d2e000c79380311b5600b40db807f085a3ab493f904a8007004c0018f41009724c47994031838a05dc67d803b02e63aec0b08e5f03b63ce40658159056a128c79e83ff010e3a7c035843d07b2001c88882c901de3cfc25084a5076a012c01a8c8100b2052432c87050d0e1ebc02a8ef50062072479b83931d2a131c049930083930e2472c822f0a6a0bfc2fd864b19662a6202cd13f0f81001e79f83b519f600d4886865d0ef6014c02c8dab000e19dc3e0877d0aca0b6c89f40879e7e33ec01d815907b200d435581f11e6e072c32e877b00b236ac33b87c10392021a0e5c017087a004c05e81ab859202dc2308f4103563c820e2c04b0965056e17b87c7258901462c885e500a1056602593a881c326144c4856d130d037e393877a81b7178479f404b89363cea01acf3b00963aec0a88035042502fe2eb8f40806b037c0d980db1b5602fc67d802d017600ec03480351e72012c75d815101c2175c2f28f411e4e0b3c0ac807d0cca44641c381d70fbe3cf20acc2a1055e0f7477a40e1806a3ce405f8cfb1e7e03840a6c3df01e739a479a40e181be012c75d80351e7203843568f3f017e012c75d81510ac615945408677110a3cca070c0351e72012c75d845521f1037e01a83f91e71036e0258ebb01b6072c70a80df19f6055472f8f3b006a093c79c40df806a3ce40a8931b080e3cea06dc04b1d760544009821121ea33ec0258ebb02a2079c72f815523d6385201ac04b1d760544109803500963aec0a880130396385406d8cfb02aa37f472f40dba1ea00d60258ebb006a07a47994035806a012c3bc8eba806b3cec009815121d633ec232804b1d7603cc72f81e7006a0f641f084fb1e7e0e4405083d3029a282c838403581c206cc6d5801302a243ac67d802d1e4e036c77a8d13006a452c44040db81c206cc6d5801302a243ac67d8f2701be3cdc1c9815b02b2036a0adc3ff2301037e07081b31b56004c0a890eb19f600b4214843b01bd03ce07081b31b56004c0a890eb19f6))))) (q (q (q (ReplayFast.packedGroup 6 0x9ea061c5b30bde006c00c822b0c3618c49ca878d27122d7200dc01b0b66030c07093a1166903860618299003217bc070839f007225d2070c01b0b6600642c994450c16186c28a8635086618bc37286f10af6148a061cd19003717bc14c8019003615b406193e92131006e14c80190bde038400d80c3873e4bec4c1401b81c21864316878d206a0a6400c85ef00362efc5c8839f0b06030a070c299003217bc28e839f053a006c5df8b910b06038214ec01b18490a6614c857b053a2a24819878f0e5e15ec8428a86853b15ec30585b326524e3c5494299937e44cc3cc86ff288a1e3481a8299053a0a94155d12d16950a9600c85ef045644cc3cc86ff071a4db45c583b717190a7600c85ef15a6164c868930d14a20dfc2dd84d7019222bc4ed88472862430c965879d220d0a668968af28527063c207812a852316ec26b88af13b50a3e28e825084f7120c244898b008909ae90987ee84d302fc85a81e6849f0814503424b845e0932122c9f90b0a2e1a11ed00f1bb210a480b422f8052146c4004221840a26ba086c10d1bfd0876103857e8437005c7db421796462cda108c4211c81083e026860b22661e3c26e84db22fa115c62a41fd88d2269a09cc2f728be4d3413d813883db1b8480341e9818e15620f3c97b23ce25f20f2d23d06ea01920f1c5f3001218b20ecc0c70969075e122943683a71d6411f8cca815f256c0e98957015e25520e9c95b022e256c914878f017e08d42b489530db21f2c9de926b12a225542db8405129a05844ac41cb8e6a1ccc39786a70f121d3427c41c9840e49b20e2c111254903a682880e883770a4c14740c1818249fa0dcc30913f506de22c83ae835712c43ed41938b6e4f3a0c3c51716e905f60f7833082e714343f841718c421e6a0b7c62905a9059e4ed89c882834b6c0a041638c9244b20acca4502c608d453b8159150616bc542804d0299058e53b8159150a006408b89b7023505665428159046a045c08d8abb150a056411a81170c2a3a4c15f833b0ca105665228a8514ee20940ac936d14ae1b7408d8117029a16dc5188161218629920b0c30500a6098a0acca8500122c0452b414d8c1605ba0a4d18f13f104f62978116826b0024899411b81f2303a08acce5208103e68f3811e81e714342d5905913a503be1748bb281d7188c2bb91ae81d3014c0a540e78a8a377206fc839143102f65b680bd16c9036e11f8aa6817b02f45aa40978b2618444cb809708fa20ba063c4ad018e0ea44cc80db0b66262206dc4ad018e0ea44cc80bf0196033e11f895a819718446ca40c7818e0ea400484ad01962b4c318878d206a033c2b6801b225a264a067d12d1321032e06383a9001212b42f78947132219844bb40c7818e12b489983a90f1a482c4c840c7a2661e3481a84ad0f1e1454061d12d130502fe0638967018625c405f83a912d9030e061896d00ee25c44b28615246a273c4a240c792d225c4464896a818725c405fc0c3017e44cc3c7851512cd030e4b884a70c9902fe2b68e9312dd02f67a6864c81772b1c58281a3043902e6241924081430ba400c409b8222087204bc8751335024e6fd87f6811f0c14465408b8aba047a043c9e72186274203fc5b70ee501f60c8811a80bf15944374033929e00ca02cc72b03ca3f5c1ef8d3680a714342d5824720b21074015405188f203e2025c2590001012620484f480771b3417c881b223a0a542de85c11fb207641758220806b013409e403392c225b411d895680630704017d22d135d00b600c83510007000c084401384d238ba003cf5f0a7a3ffa001cf491f6d000679d800107ce000a000cf3b00060e4483b845d1e7a39a479c93db219a00cc67d803b1d76000479b8035000e02840b38da51c0a282c74f907109aa12ec79f83e112fd001e001845d1e7a39a479c84390a66397c0198cfb018e3d040008f3700de3c8497282d30aa24c12001c03b1d76056479a803b1d76004c72f802f0006128c79e8f3b02fa083c0d9918b00763aec6d58049000d000e0008f371e6a397c01680030f7a0f64045802e8007000c70a80e700023cdc1c48443006a004c383870b0e3241cc20b85090d723cf474f8f3300e624c4972402f9cbe3cd40008f370006385401a8cfb005e012c02880310f79014667d8f35013613ea025ccfb005a397c79a803b1d76128c79e81eb00960e7427d404b8006385401780011e6e3cd4221803500963ce4063872900a5012e01d81fd1d7500c6385870f20e6198c0478e56805b397c0188f391e6a00ec75d80511b56012c79d80bb0006385407380011e6e110c037803500260fe40e380ef1e7a037c0f183df005a1c22028ce5f00623ce401d8ebb0ece3cec1fc90f908aa17842b18f3f00ee0cea018c0011e6e00ec75d84291b56034427481b31d3e00c4063804b99f6017c79d403183be000c70a80e71e6a00ec75d80011e6e00c4344868b0d2a02f40ca82c909763cf40f5893508c201f2018c4650006385407380011e6e3cd4221804100763aec03780350a123cf479d81eb00be33ec27d802f00a600c432c403b809600ec05c402d9e7e17942eb802c8077012c0fd80031c2a00d4043809307b200ec72f80e700a21dfc344867f1e76415467d8183005e045424784b680a3128c079403b81260f640008f37009611140ee806f0006385401a905519f6) (ReplayFast.packedGroup 6 0x16d41e840cf95fe511462240c380c6030c0bb8fce8187018403180d71dae036497e8dc91c624b747db80c31cea47cc18c9378818705ac7e740bf940e30a460f8919178502be50a8a5280fb432c7f2821080d73e6c1d48b12809708041b5403b931201ac4cb803b133602fc30885af08221e243a29027132900ee749803b03ce262403587e7021201f42d985b71332258c286814b02c208bc09680af06ae012c4bc40958ae2495a03ec61d017e18440358e0f132d00ee4c480bf007626642d980cf25cd00ee0358997017e02544c6807d129600ec11a890e807701ac4c480bf0fc64b9c2db8e93045e042455e80af06ae187401d800080df0d5c04b406b80de079c05f86110fce262403589630b6e18d437f8055043a450c4ad405583420704244805480d701bc0f3806b0fce03a4156898901d2266c2d780bf0c2248b44a5406b80de079c4c480bf0c2226642d9806b0ee21dcc3a6875b047e28ca035c0bf045601aa037c95b131202fc17c880312c60d5c03785af0b66266c4cc8095102e025e0948213043a043204ac679043a49b44ca406f817e0be44018963028e02fa036d38d078901ae4c48999133601b4035898c80db2664306899b0b5a18d4370899b132a076404b892b072e041c07a8121034209a2035c0cf0e0501a65aa93cd13a9019e7b3901f0211014e0c980530f1e04d40c980530f1e019a029c053032604d4029819300cf0ad4318405380ce014c3a0869f012a064c135822b10ee030c43d406783fe014e11686ed1b6a064c02987950ec21d0436c809500ce01ac03788a900d2210c036831124d617dc17a889300121b7445982b30a1a045c123881f125a18249338431157a131445a8807075214bc2d288a50cbe03aa036c6ed1b6a08b40c98235022e0acc11f881e80d31bb4364819300d201b4379829d05660a6611a8116845b0abc0c980530e421b24037806900da08b408b82990de621242d9843485331c84037806910aa3c94472422d8db21b2404a8235045a0c5c9358107056e0ac41d382b90532023427088008533064c004852f05310ae644b829d10810ade0c986d9062217dc93586c90eb201a403686f30a4a002442042b190aa0a7447242af812a1b640c9878d206a019c157822b082608d418882f506d606a449185bb0be90abe3cc86ff071a025436c8193054a1e443a083110bf20abc15888df01862382158c1930c16203a157c06b00de130c48d42a5829608d418882f504c703a4131405380a6236c029806f00d61d0490386ed0d3e025403488e110da36d490e88a904561fe20ffc6ed00d601b415c40538f321bfc0c9860b03fe0adc02982a5022e137c42a42a580de01ac3a092070dda1b64364869f00d208d414e8851107e36d490e831710861b543f5405380de01ac3a082b7240e1bb4152823500a50a9604a8193022e104c48d822b0565014e37686d90d3e0254157805324d636d4158889d1b9a224a029c7410dda0254033806d10fe218c152902900a62192157c2af0dda0254033806b00da21fc0b082b986be2192157c193056e01bc0358741240e1bb436c869f012a01a46da93fd243a0c4417a82af12360acc1158804855f0254033824702c2079c15787f505ba257c03b42b78dda1b6436480950326019c47e8117046a0a74426887124d636d444c816111590a76034806d057107fe0c985b308e102560ff82b711da064c00c804d0f462414899878f0d3e1bb43a092131226202c241809505390ade0ff8193009a1dbc47441ff8326006415b806b00da04d43c786ed06be22f418287410d3e24bc026806700de045c91892131242202c14681a11ee20cdc0e08ea7065a07fa15bc193009a1dbc0c98019056e10c430582c911ca04d42d791388593064c00c850b0b122da41648193009a01bc0368f7f1d464c7403242c98b12064c00c8629009a01bc036830522aa2a547bf42b780de01b42d042b58326186c30c889a856721fc6da88b6855f1d04376806b00de0a941598db5055d0ace3a086ed115a36d415242b180d601a43f9921d11310abe90388b4854b01ac0378871240e21ea14ec64d1b6a22f2149c60d0f9d064e149881100d6484c34e873f03260abc49341938526204490986a30ed61a9c037806d11ea0ac44998193127e16bc152419391ea1a7488d829d11861a8c3918293102201bc074819310b90ac61498811242623d4352860d0b661e22149c88f0526249c15887470de20acc6da88c285670acc49f888f0526249c30882b10e8a1e246e689330b6623d2159c88f0526249c30882b10e8a1e242d788f4856301ac157d149122d0a4e4478611055e217415888c305260acc3b886f685670ac446182af10ba0a4c4478beb020e374c26b945a8563223c035806d23e208d447a83610b5e16cc49f890f12650abe447861111ea16dca0d883a855b0cdc14f42a58b3e17b431a429d9b6a223a14cc06900da36e2149c8f50b5e16cc49f80e91265081e103893684f7429c501412b91f604ac10485a8803717bc00d82990a3a00643e891ad1c7a274c1a740e1966208ac5a640c3a41e0a4c813401b803217bca2282990186006c5c58acd0b660e7c4ba8207164e1bec466870c8037030c2f780190532006c07085ef00320e7c68c8b8d12e6081c48f40c3818617bc00c829923ce0e7c82389828187479c06140e18fa2)) (q (ReplayFast.packedGroup 6 0x1adc0528601061a21641fe90cc806334840338531011e034401883fd0c0218a4050839120ee02d438e40a186a2000400c92870a6608d42b185bb0b9a165c05080ab0cee0a0c41490551f1502ae531888314a5028600080c31f223f0433b8d3105020744550403180ce023c0688d21219a00c400c80a101560e9c1a884af11620422055d4251a4214c41b4898b018a040ca3b40a180620064690808f219a06fc450922b26f23cbc03080ab014244c423985e8814348ac05040aba6f248ac0118027074e252423985e900ee01bc4a180908063023c6908067060a2ecc01883a7072a45548e4832d00ee12bc82f8901015500c61b8830509e2348429880c506d6067408180fb01ea208c0698061006205dc026818303363f3a069c2f1262216e416140ab80c6084c05540d19a4222840688275060a2962068cd211142034493b8365032e0e4432140d19a4222842788124811f3484033853111420e9404781971f2a4354878801c811f3484450808f015f4e740a0408f81aa348403380d30d1a0ea41ec81bf054202bc0f18e6907d6055c3148121003a0c1c0478f6700de0cac0c2815101a20df20f1c20b02af00641a88656815f3aac20085630416177400c83510cee02bc4d740d5874a0352069c3a501a60356215885913163fa2069cd21074a06fc45080d501a648ac9bc83d70112231c1bd80a1814a19144c580a081a734840df88a109e2216406981a90a0d034e278806701aa0dbc1b886cf10b20c1469080d30c12040c1d081e681a73484278836f06e21b3c18283d9037e0a8419f81e705c60bc42cb80d30bba078c0bb8463009a0f9c1f5823d02ad079e42293a681ab0e940cb40678642019c2ee852d057d019e30181bf099a019c915850b1a42035422885e905c6078c00483ba83c73d9c1bf86f5206a283206ac0a308c6179c23780770a5a022416340678c0a4a1c28585fd0c0606fc69088a104c2515c26680a1127217a403382e901aa14b416340678032019a050c261250e027c1b880a100cf09e403341498c1619343b885af04f616f452f4091895e205201ac11f029240cc01a879701221d4409141df987630a43da8bf2835f06bc4d6811e835f06bc4f08123177106be8fa89cf09ba278a0c9c61d1f521b320c4c9d514961f320c3cb2f04b2294a018c061042a00c2057c22115322a9c0578a5482ef2b543e9831506d505d64fc918f023d05562d787ed1829033654885af156502762dd8a5f0b7608d40aa809d143e27ac89584db28f61b5a04ec0cd189202745ef40cd846a05d40668bce82eb08d4088882d062d05565ad8b3916da1cdc4ea410d846a03940868b770f8a44aa086c0e5046a042493586e10f3240ca072c15518b22d840848117046a2a7c0728b9b1a920d449b68001050646e2072c15518b2042408b823516c21844612810d122204d4072878f0db244ac5ea816118be16bc3b9416ba0b24714406924882ab04245b08a9f1eee16cc612414d93ba4ddc1c140c1a60642cc22682f70dfe1b8432a837f070249ac84380c903ba0302086cb61029a316458581090b6a04320a6cb0b02122d8461281170b6e08d40a68b0117350536004814c81af090406b412d809a15dc0844129880212ba090c0930a1618a41828609024204a4278812d125904860908a430126142c31483050c1211d409081350f1e1cbc00484f1025a011c2c484af09ce124461e901a825b091c1194093825a024a08acbb7097a2782049d3d302524e7c123850b026e048408a81350f1e1b6489586290e5e002418883170bf20bd404980470b1212bc273901b0922521209bc1211486045409a878f0db2045c11a912b026e002482888bf0d2222aa09bc117048e05d2096c12100ed04a652181218a16048408a8117048e0ea409a878f0db208d418882f50bf244ac314872f0c161dc4749849110d611dc2788047251e06ba090ce930752045409a878f0db2045c11a83110be617e4397842f2729045674981350f1a40d4326912d00121a445a54029860a13c40cb8029008d04367bb8a9e81ff2f244848b3281cb423c3c881e30621014e09c874b093e234a00ac053002900f6029803c8183014c12d40b780a6095a04cc053013102b602986728103014c888407b80a61ad2018c681030600ea00ec07b002e162c01883a50f5a499c0c3801d02060dac1d2807b002e1eb4314850b0b1600c40c38009104e23ac105826f24ce007407f8347290202041d484b3285e3c62018c629104e23ac1d2807b002e1eb493380090b16142c1f3808112be0f0c2e383cb00f6005c2c586290a1600241f3882711d60e943d692670102257c1e180ad068a0b849b581f3016e00041d48f9b08ce031411a83d90a3a14cc18c8e19281216042778f310ec6377c01890ed01760a0c08a407b8a1609941fd850b0b160484105800d01823f040c3810d00f61032060c1210251020607f9481119e062401d407b8b16003469883f91f9601ec7e3845b1c3101ee21e858b07b214cc72c83890e0e1c2c38c866720e601ec19a8fb680f70ea42c5850b0c52499c072895f08ce01c425c8dc9082a020403d80c081cb0c6407280ff0206520473a8ea71c62077c0aa81368253162c28581870c5241441d2829b008e2002090c58b089104362c5844919ad02ae055803b00123f3a075c5bb0f3d036691588fe81af) (q (ReplayFast.packedGroup 6 0x42cc8ad904f01da170c2e08153093e02da042c08517660c14174836b11a20674477406d81f201b2049c27f25f1024600491f88117002499d407d89ae059a036c091168e184403e83050116302404989f9012a027408d84db00da094c60a406d9d263e8c036409d80fa0244182808b181200a4749871109b601b204acaef01262d1c30881590476296c5f94093811630245a3861101262bbc03b811b0b6a090497085f31c1d024e5a3807d01263a4c6e6833b023605641f98bf28127022c6048b470c2201f460a8029023616b426d87890e8a1e940458c09204a047a048cb47170e022c604815909b604e2047cd21114203cc001407d976a022c6048b4700fa27e40c8811280fb01dc5a3811b00fa2fca045cb47011623640478091012606840e0848900de057c1d9409381162bbc048811b04822ed489586d90dee50dc0ac409180ee023e0458aef02b208ec4fc861105762fca045cb4717e6022c0478077023601f62d9807c811f022c5da82f913f2023c0488d211a3a0814419409181162fcc4fc8bb502360474149408f81162fcc4fc8bb50c2230542d7811d0c6901f65da807d25cd022e0478611182a02440d084d109ae2fcc2d787710f6242cc5c383050115024660a8bf30b5e18444fc87730e6207345fc887d09ae022c1828244811f2fcc074811b0b663a4c084924b0eba02540ac408b811601140ba408b823e139c241816317f101f611f815880df0c2c1b5406b93de073a033c18101850186807901b09763ac202fd08909ed016606183f480af120c8658fe500fa20c4327404780ca471201ac80700c900b631183f0803b16ec3d340178c16006409a87910ee6003408b82350052000c09a87970ea21e3481a804d0c16007409b8615002e059401680e50246021a016c02d17ae048c4f4402d8b5e066430b4017826a1e6437f81490f1d003601680cd002e003408483a902ea04b40ef85af24860552016c029001a04240c48611005a4b9c018c235208900b65ec94ab0671005e014800d002d00760268135022e1e3c11a86d90ee2007432685af2676271a00ec04d22560c5c3d585af0229005e7cd81090c3a062405f801717d252ac7b685af284d005e0a385af18c628a46498c4e801b000c00380291a422284285939f012618a411a801d06ae0034105856107fa0fac1f385cd0752386400b809d005a181c14d807309a9005e1ec81511a42142c5b482a1036600c403880170f2500c64f7854e801b34844508029000e000c00e83570c52142c5b4939f001a0c94194803107b21a341d48e19006a011c96d82ac808f18242338313027e07e201ac1510052000c0498007273e08d4690850b0c522284150802d1ece027466b85b91cd23aac1be4031803a0cbc1948325273e00341ab850b046a18a40498077005a3d9c0718fef02de12bc1838185112a1f4c13e402d808e051401a401d8a1618a45b48093273e00741fe8077001a00b47e98f671f6e0cd41bc80a5008d00b600e86290a16005c0b78097095e0c1c0bc80470cad000e0038d21114200641a88003037644ec93b85e91c863ed47b78fb91f5e166c33e400380ae08d401483510032001c69088a106ea3ed47db8f67002e0ab40218003005a00c41ec810b099900c669083511f6e05d401880611a4a09b41f0822109f900c61a88fb70002028c178903b1f0e16ec018402d874e0e4c1d2905f012e135425786ef1201000e1ba80030c560c3c016405780520d4400c8d2111424e7c29882750a1e00b6000810906ea000c7db87d5005900c614180aa805b14ec7dc400789ce00a469088a1000e02c40fb81f503e200b400c809304e60d2c03284d2805b139c00380a5055a348445080b103ee07ac04f8031005a142c023862906a209c4766822104da01842008fb2805b001c05980a5005a0f548e3802710b100b669080070ba602cc08488a1016209cc27381f703ea07c402f8351069638642694007806200a469088a12176139c67884ef073a02d422e846127ae0ab413980070c0617f433686ef069a00b2003cd21073a13bc23085e905c6228401480b508ba4f5c13984e719e20ab422c808f118242ec01884d7054214c4023913f008618ac336893b0632063c3778057075201ac10681091c0601640038067017e2d52003c0070a7614e47a74067884e10a43b886350f621a9c908939080b30b7c46a80e70852093a02bc06100b2022a01ac89112163c54409403199e200a485d803106ae066c7d94031811e139c4608d210062015c030806703ea47041ce82ad07ea00d2033c18b1b9e060a02bc85901ee03f478c403180620a6c1a8403180c20ab41a883270f5a0e9c0484029805234840188cf109ce023c0548067014201bc35b8461055a0d5c02f8109009a3b5c0828fcf00ae0762037c03109ce00a469088a119e21814182830d0a62006406c89d3018a097c1d3806e815300c467880a8805300c40478028815302a4186885901a102a669088a10e5a1adc1ce845d08c24f5c52c408f83d623042738cf1055a0852014c03109ce00a46788859061a122c0d4872d0cd900a6018808f015200a2050c71b0ac6118435b40298062139c46081c71a4202e404781b708c24f542f484d320b606a451c81a91a4214c406283a720be0244257818d24c20ccc1958028811f139c05c8e191869019e690845d09de) (ReplayFast.packedGroup 6 0x4ef2056c13500be1b6417c912b0f3a0252048c6d900df0be48958c9b012900ae586801b001200ac28e92fb04cd00ae015828f082500ae21581c10122003c0d08119091201bc01540918122006a051c3b9001d02762d98528813308bc0f4405580aa505a041d01313a9019604e8065001e31745d1861f0c761ee437f838103f60264857803a80cb027462e8b71010644b426e8ba90f620bdc29386d90dda07ec9628107268e2f94032835c813b288c8c78c5c812f0c14115836b010a003c0c782c3012e4302041cc5d225a1ee437f8083215e2662041cc5d225a1ee437f87b10dda2dc41c081fb01062f9403285488107317489687b90dfe0e040fd8083001e026662e847d28d2063c8518c5d225a1ec439784911895020e62e809906e244b43dc86ff03422fac4fa8107010502661828f7106ce27c400740978dee1bd43a0903526aa12fa040c61106ed01965f286d90aaa42d202fc78f026a006a02dc4f1176603bc498866e802700f409e805f007a0064a0b83510025011e1bf82a306b500f600d80378f7e00f417b92291f7e3be4700878d0f32054c81a86e3006d010e05587be807b40bc3c69035095500de77c8b01006e0bdc30d83230dfe3efc4458ee31c0203041bf9087089a0b3c0ee854104ba0324040803d15ed00d60078e930027143400985a6804b4144021852b015e262c35b40139a3a143451b804705c216ec01283a920a217242ee88ff00ca00d40f7931d0412133409980e906c601140d8808d1e1a184c04c86770252016c00980970aea041204cc521024e028a032c4cf1b7a0dd48ca8a0b02861a3a01ac4cb238900968e28065017200d4267802525de16ec450848d0a1a169403681ef05c2176c03b85dd06f6023400080590012042429e85770582148201ac0251a3a471405c90670992420401a4025817200944e9888d013a30d2012c0b90a1a02642668d1d099e06c4315802501720264266850d015e347426781b1015a03ec4038342815b34742868a368133347404c8fe4813b106c4834099817202640128abd01d2143403288070e2e0dd204cd051247a134c0d288c10265022e1b2871d24560b843ee407b8c22022a020c0850589003e020809d001e0064a0b809880bf3a4c00c4041813a006c007c00f008216c40714041801e027402080b50082003c2c9809d026a1e3c36c805f225608d408b80b680bf003c04e8b4d0b5e4ef2020c00f0b26129c04e400f813a04d43cc86ff0f1a40d43ca87610f1e1bb400483190c2a017c0d9807b0186033c4278add25f20dfc52f90c503ba0b3c064844d008202b41cd8695001e089c0ca835c819f027409a807b0186033ca0b944501a9033e03d809d026a1e6437f80da818701ec02f81c101a601ec04e81350f2e505c06780c3288a4ec462840c3a82e2c4428e809d1192030a069c07b013a034ca22917d0419038e4da809c81b72c54a1b8aa481ab1e3c36c8b1117b62d9c7b1912b05f20252069c05f0cf2027404cd1e718a101ee069809d026a1e3c04c807b185a1fec326407b845e0274004807a813302740048c65045e01ee145937480830d6c1af85f706060c040ca869b0d321d2403d80990b8a01042a540d3813a04d43c690350f1e017c03b8117075208d405f82310e5e1b64895930909222f1a068d1330f321bfc3c690350f1e1bb42a492cb25f243141bf8a5f03c20b4c064844d073502de04e804d18ca44cc3c78405185502765b6809d18ce036c05b40cd8b661ff40f68292816f02dc635809d18ce140c61785b30ff902de05b8c2f013a319c2d9860d045e1c949ba40b796da30bc04e8c670b663ba458b409d813a017c05b80bf9b9a00a205bc09d185e017c05b85af102e31aa05bcbdf16da051c04ec05f013a505c0e0409d844a2f7c04e8109273e08d49738b6c813b2c5c02f86791892183c864941718d502563cc86ff0f1e1bb43f4408b812a027202fc0bf00be02dc09a878d206a022c8968a1281873144a228b0680bf030c02f89e5040a48a43cb8751248e2f4202fc05f019a1afc06883a900da48a43c787970db21d4415280d3040a273c9238c2081a727fc4dc8a3f1425034691487990dfe429c914879714124ec4509405f819a030c02f80d10052006409a878f0d7e034c58a84df1859034e28e8019026a1e3c35f84570169034600c81350f1e2f742028bba80bf006409a878f0d7e1dc402680d10b5a2874102916900bd034600c81350f2e1d4450d820526a503364e6820501a22ca4a1885848187030c4e68b6d040a0aa406680b701a3002497c40cda5f205c40048b288187030c11a912b0db21bdc2b490a7143d030e20980bf943e08149368c56816f02ac2f78ba0816b164c02694290b5e2bd45dd8029185502ce2fe85a70b9616ac20e85930bba4ddc0cb85d50bb600447c892dd1f9646947ba40b1829a104a055c3191ff217bc5b140a98c2a4d2c14a86eb269a113410f86c68147294c3088a41152216dc07592ee8143120c02240538c1e136c029409d8ee218d43d880c080a711e44924015847e1874469825905ee00543a591b900a6056c1fb85c30b82054c07880b6802b0bdc30e85010c1a4a5444187b10f661ee412182390a3e1b643c186e70ebe1bfc2a392c501da3e041c0838b02a612840ed8014812b183431a86e10ee21ec4372861d0a02095498192c51f02)))) (q (q (ReplayFast.packedGroup 6 0x1b6400480170b2600ac00294371582214c0284025804219e409a87970ea21e443058025001e009c3b987150066081c1334033802e00840a88098804f009400b80210cf2002400c800500da1644342802709ce18549a7901b200a422c0339364804b005c0108679004a05cc71e91ad13a616aa013c0190b2201b4128802b06ae018c7888d31009e00ca012c0210cf204d43c7860b0b3a1dc401c82668047005c0118dcd0041008e0118027006e009400b835104a20064015803d0c0e180430287e50b4e1754704403d86ca09dc68984031c1100de01280271fe644c47f680170e3e0084015836506d2094430281a10b4e16ac0d584ed0bb2177c1b680dd0275009e0128021002e009c177871d0c0a1db2013c2bf0456092a012c017060a00841b5819d14be16ec21240238046005c0108025007a04d43c78741060a00142d4836b081e063c0d0800f269e1302011c025004600f2012c0770043005c010804320a2104c0128161011d009601b8413046a009400981350f1e1b6489587970ea206ba012c0430042104c1238235002e414401b802b07b234841d4895f02d6009c02b857528fa430c3c786d90e5e0c4401285f9247a12442dd8e491789015e00b804320a20ea40108d2102d6104c00c8235006e04340048087218612f45e54051a25608dc0684043802e010c01081350f321bfc52f85bb115e43049ba4043800a010a026c01900560014a3e8ba4806f00140268b5f009a00dc09a87970ea200143dd9246809b005c01b80458f0e297a012c10b0dd22974012930e806f00642098d49004200ac01b804d011e0112026c04d001e0064015805113a20a1c596404d806e00641aa8021002e00ac074804d00a2274469081e50b761f22028d47d1e021e6499a89c2809b008400b803701d200642098d490056011610b8351000100de00280ab1655008e2dd8a5e8043008412884128043008400981350f321bfca1b802a804300640158023001215d40104023913e005a010cad11ff226f200cce93002f00dc0a78021008a006409a878f0db2005c01140458042053c01b8029008a4f449458111088216c42db8a04808b006401b80290042053c09a8c1d075201b402287970ea2083c00791f511ae4a3c4fe4021806e008401481c0804300dc0a78019026a1e3c36c80210cf2045c23b823522561892010c037029e006409a878f0db20084011c117043220dc9e84021806e053c010848f051a01dc00c81350f1e1d04397804d055a2164007846b071e07540dc4021851a006409a878f0e5e01340398021004601c403a80a5014e475c38a846b000e059ca11800f043647f4030817f28c9011601b8117008a005c3eb8337074e0312022c0370cf200dc08b8057219614bc32781a709062a5443e8c35073a118451e40378552013401b91330f1a40d400289d6806f006401b81350f1a40d47d0800f034248fc2684037807a04d43c780050c161dc401b81350f1e182c3b881350f1e1bb436c804d000a024c479403784462f8a015c0370056011402880e90051014601b8045005600a400784db1a2a4bba022c04524521e3c39780a324521e4401b811700a200ac3058059133a01fc4d34045806e045c748802b008a006c0288037075226a202cc1a123450116028860b00da48a43c88059001e0114543807f1469011603680510056182c0098483060a01144ce89a7147e26aa02cd2290f2e1d4401b84db17f647d40fe8679150d014630a80370c164ef408b823500be004c09a878f0f2e1b643a080510ea24e8c9b48311120617e402c81b5001d016601b8117046a004c09a878f0db20c4417d81070056002486581b3011a120c51d91ef19be01b40d980b313ba4ddc0cb801110fa092471c805880bf4ef401b860b0752240c9d192290f1e01464868a2a806f001401b402b800a00ac01bc0370f1a40d48968a9c806f001409a8036805700ac028805f002604d43c786d900de268c3cb875100da273c533405f805601441d4805f00fa1664443407da2661e3c36c806f853244aa02fc02b13464e8c5344051822e08d433c802b00a244cc3c786d90e5e44ac6828a6880a3045c11a802b001215bc30a8a24805700ac0288679141e267a028c005149900ae0028a4d24521e3c3978791141e267c524860b00ee11ac3b98a47022e48a43c69035103216dc2d78a2b0c9a091c42c850d00a2009c007807d2189006e02a81c0800b006c09a878f0a2a017c899878d206a00ac2c98005055644cc3ce82f9012a430a002c00523ce2ee2015c05f22661e3481a8ac305b10016037805f003244cc3c690350056147404e820d0122135c9bf922301620014098409d841a135c0df4091a3ce309a037c05f003643442dd88af00de47e4007406f860a13c4025405f8012006a015c01b00be01bc02f8235001204d43c78759013a00ac3cc809120420c149c689c6812304d43cc86ff0122429c4e34091826a1e3c36c800922560452037c009026a1e3c3ac82351c6a408432691d31dc6297c148800e80bf0024a1481350f1a40d42d985ad00be02b4155405f8826017c2d685b30972024403780e10c990246547822b14cd01be09a878f0012074a02fd1d3001d00ae015851d00be1b6400d81350122511458685ad180e01bc5704091a88a017c01580910a2a2b5a048c593003604d402f80910b9e) (ReplayFast.packedGroup 6 0x14dc2a180651a423f7203fc0870b6616bc0328059005a34847498d1d016e08d47a3873c80d700b423c807f00d601942d9808382c601ca035c2f9257600ec23c86331a42020c05b8e93273e142c5b48059001a08d42d78077223a174404c868d031e041c035407f8c6601fc2d985af00ca01646908e93010602da025c0430002024c02282050095019e40d82a70529016e3a6812280970714016400b80962034920400180ce0004002800b00ca01642d6805b002e023e365802080b7019402c85ad0c1a48b2007c08b10d1001600280018002019c00588fb17620da42e4949f00b6028c007405b976250940998365061a0da447d809f035a016c4c54067811e00045d94055810e044403140538166019a028c0b520d9006e005842b003600ae00581c11d2602dc032802b03ae014c011402b801601440e0805500ca00ac005851d0103029c05a80ca80a7014c9ec806480a7002c215801a8017002c02980808017002c040c00106d1002e0c780bf00ca020426d80a5015601c40058086814b136c0008e9311f62ec405b840f0b7618749669230810302fc03285b30002029402c8bb1005e16ec31b8080814b02fc03285b3014a1cfc040802e814b104491840a393b21f8204bc065047e00ba033c039004e008c1a98066804b18440128069040a31da044c0090939021603a80d700f901b62be806c80df0ef4036400f834e003a02dc41d001d014e0d0800e8097122c007403f8c1a203a017c02f162600fa017c02f00833e6c01fc02d26be0242017c679005e0092016c02d005f08149368090805b00bc0168058805f16bc03a402d805a01942d98074805b009403a85b7102e00aa014c07500c603140e14015840a0182008c02d00e50006014800500023a4c05b801509e20dc4182836b04c6063c032850100220b0c16282f112724aa411a805b035604cc28c85a910c2103c20d800f0152130480f87430ad63602008c02900020054182826300ca18341b5836f06e213c4042904519220af401f81a900961ea421282290022175433b802e807f00542788085208a0c14131836f06e20e0a00ad22b26f2036400a808904564c3c0954015805248ac46382c50e3a18141b185ab18f6023c0ae4001800213c4182826300ca16cc03984dd0f6e025c03140019d2602dc1a88277000200fc064808f00ca16cc01c801500fd00a6029829700523a4c0a580b700ca028c2d9806f010e01d401c80bd002a010403f4029805202b4051c05301a1022e234806c80a7028c0298d2120a205aa029ce93016e01949648501014a16cc04380750c3a02f4115800f00a6136c17a8097011502f6062816900c5029674980b700ca08d428087fc814708d402c8029015a02f405181a123c1028e052817d01450296052836a817b01947cd80bd0e06033a052c02906160932051c00f00b200a403280ad046a0dac0c780a90146034c25f8abf0149034e00780a90eae01ca068cf9b0e4a0afa067d22d002d02f6062915a814316cc032400580be2c4c02c80650b5a01c40508005019e01b2050c4d710fa02a2002c05900be2c4c03285ad00e21e043ae86350d4e02f400280a0817b5134063400580b224ac08383971cba063c0de800481431e243a280a9017a02849168020819f1e243a892d523ea0312058c19f001d01c602c805f00ca16b4589807126be0244057c1470125025689685150f6101ee03a807300fe1374a2f88cd050901c6038805900be01942d6809500ea01ec03f409580e2016402f80650b5a2c4c44480af012201ec04a40af80b2003c054916e80e3017c589805900ca16b49af8070814b02f43a2861f07c50286905808080e30244040873f028e024c18280a1001e02a4052940b0981017e33c800c80b3017c50b820524da016202fc0710cf2017a038c07100ca016430f85b30c1a02c4889405f81a2027405780d1019e003c02f82ad015903468ef86cb00b1033e8ef80cf280902be8ef8a17040a02bc9528058815f02bc32640cf8972480c8ef807100920162041c61d0e7a0d043d84005800a020a032c00500c903260028186801b00140064069800a01a201dc005007500be002802e818b001412740bd800a02f2061c00501bd02ee00280ba818300140d140b9800a040205bc005021102d6002817a8167001465040b1800a19f2057c005145902b600288568157001424a40a9800a3d9a053c005107902960028fe281470014313409d800a502204cc00511ed02560028b9e812700145ec4091800a2d92043c005183d01fe0028b9480fb001457e4075800a2d52039c005185101c60028c3a80df00144784067800a26ba031c005140d018600289c080bf00144a04059800a318a02bc00516090146002885e809f00145e1404d800a2b8a022c005179d010e00289ea807b001453a4039800a2a4201bc005161d00ce0028aa0805700145634027800a2902012c00513a9008e0028a528043001450c4019800a2a6200bc0051421004e873800e8013120c0074005802e004c00288170041001601180050012006426e8bd28033008c00c810f2619002600289bb00560be400486e50dee1e3c09a8aeb0099002601080130542006400b85930056001436c86ed2256024c14480090aea02a45d240138026005c0228027000a0094004802301fe2f4c3298134804f04d43cc86ff0f1e)) (q (ReplayFast.packedGroup 5 0x2e00e8022800b0014032806d00160194002806d007201942d9802a803b0014032806d003a00e2015c02b00ca1834017800f015d007603280050a3e01b4306800f006500160328003003a0014015808500ca029c306808b0021007600e80a700a2019200ec01d005e006c01e401d800646b40178071003a00f6020803c803b00bc03281470b6600e404b803e8037019400d8015003a018a020c06507e6013a013c61f0e9e048a00fc7730e760f9200cc027003201ec00f4027800e025403240198032007c00183b500e2009c3148f510a26171c2af858d0d5d009e0018019003e01c4003802700530e7c00bc1c90075001e03280730b66005c00c802f00ca18340034027802e007c0178065016e01bc00e8072802f00640158017005d008e01780cd00c9007e0328081005d006600a802f0002019400c8063008600762d98146803300bc00c8065003704743dc8293225a01ca00cc015005e000400bc0650c1a013c2d98773007a025c3ad4015802a029c032860d283600cc032860d26bd005605380650c1a48b40304013806e048c030401190d2030c21b400d90d201ca005c023004e00cc01c80b30c2216dc43440078c6a456c37086f104fd000e020800b000e3e6c001837722364a3437b82f925ce00340238056801b000c9738f9b0f121ccc1bb911b251a1bdc17c9085008e00da005c0030016006c00680448017001c7cd80030176004400580168023026c047400780060044003800100190046000800700890036365809280171dc437b820522860062003c1470007000c05380070b6e015c04e8633005a002c03080c1006e495426e80150395002e286801b1146013474992ef046a007405b400780060274053850d00fa00b4003801b114602e411a8066800f00b4001807d00aa00a2001c0030016016405685af0132001c0068013053d002e0008003003e0044027800b0095007e04c90510141004600f81b30b260a8402494a500ca16cc043802d00aa04bc008807902da1bdc11c823f04061b441bf401185f20c4409786d70f623a4c1e68011016d012611a801f005a00d617c83110db2458200fc035003e4b1c2ee8424806b00d4a5280650b66020c0434035846a00d403185b300ca00b42868e93032602da01ac003001601cc896926d0f6207ec4ef802c801716cc0328d2100ee002c01a880d06ae0d4405881b8807f00b414a82e3102e4dd2001c0010006013c26d80450092024a001c07f08f201ac000831906ea00fc00180ac807f18cc04f86210c7216ec85984e505fa0f34977877500ca00fc039409f8c420bf43d887b307de1b9c27f831f1d2616ac05b89a50a02) (q (ReplayFast.packedGroup 3 0xda006c0110019002e00480150026002a00ac08b00f9004e00380090b6e01cc062806302461d5437f914300a5002e30880070ee21d3400980070c2218d437f800900a6450c04580c48013000c1d48004800f001433c8002800b0024003800500320194306801e800b00240028065000616cc05680a700e60004027805d0052018a004c00500ca000c004800b0b6601cc00a8da3002d005600580650b66029c000804f003600ba005c065003a0054017860d0c6a1b8400180050016031c044810700620c5a00ec003001200740024015800600240028015003b368c01d800b80ca18348214005800a002c03980c524d9) (ReplayFast.packedGroup 2 0x280030752001c00280031a4219e402f8d1d1d2608d405b80010042018c04584f48003001c0178001001200d40494009805e01bc02d86d9062213742fc8026800f001c004808d001600b4048807500d2022c0078025151631f2005c0070c22002c006801309ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32674 : (runProg 6 (evenMask 217) (s32674,get4 s32674 0) p32674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h32 h44 h46 h48 h63 h64 h66 h84 h85 h90 h98 h102 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32674 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4088 u107 107),(R Z7827 u44 44),(R u1 Z4 1)⟩,⟨(R u48 Z771 48),(R Z5006 u102 102),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u98 Z1859 98),(R Z5676 u107 107),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u121 Z2957 121),(R Z7073 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R Z4292 u90 90),Z270,Z270⟩,⟨Z976,(R Z5133 u84 84),Z976,Z976⟩,⟨(R u57 Z2099 57),(R Z6409 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3415,Z7276,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z430 65),Z4571,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1253 57),Z5272,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2509 57),Z6812,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7512 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z592,(R Z4847 u124 124),Z592,Z592⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z5448,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2687 u56 56),Z6912,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3833,(R (R Z7682 u44 44) u85 85),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4136 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),Z5043,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u102 102),(R (R Z5717 u102 102) u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7118 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4362 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R (R (R Z5163 u84 84) u107 107) u124 124),Z1076,Z1076⟩,⟨Z2204,Z6737,Z2204,Z2204⟩,⟨Z3454,(R Z7323 u31 31),Z3454,Z3454⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z4635,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5308 u124 124),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2581 u34 34),Z6836,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3672,(R (R Z7568 u28 28) u85 85),Z3672,Z3672⟩⟩,⟨⟨Z635,(R Z4906 u84 84),Z635,Z635⟩,⟨(R u65 Z1704 65),Z5482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2745 u61 61),Z6944,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3874,(R Z7723 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4195,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,(R (R Z5071 u84 84) u124 124),Z882,Z882⟩,⟨(R u7 Z1987 7),(R Z5757 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3318,Z7166,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),(R Z4414 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1125 u85 85) u118 118),(R Z5202 u90 90),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6759,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3519,Z7421,Z3519,Z3519⟩⟩,⟨⟨Z522,(R Z4716 u124 124),Z522,Z522⟩,⟨Z1387,(R Z5355 u90 90),Z1387,Z1387⟩,⟨Z2626,Z6864,Z2626,Z2626⟩,⟨Z3735,(R Z7596 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4935 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1788,(R Z5538 u102 102),Z1788,Z1788⟩,⟨(R u63 Z2842 63),Z6990,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z3939 u107 107),(R Z7752 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4254 u90 90),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z938,(R Z5097 u84 84),Z938,Z938⟩,⟨(R u71 Z2023 71),(R (R Z5809 u107 107) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3357,(R Z7218 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z370 71),(R Z4523 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z5231,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6783 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3570,(R Z7470 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z576,Z4778,Z576,Z576⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5385 u90 90) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2661,Z6885,Z2661,Z2661⟩,⟨Z3789,(R Z7627 u44 44),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z720 7),(R Z4968 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1837,Z5572,Z1837,Z1837⟩,⟨(R u128 (R u120 Z2921 120) 128),Z7048,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩,⟨Z4036,(R Z7784 u31 31),Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4104,Z7834,(R u1 Z12 1)⟩,⟨(R u48 (R u32 Z778 32) 48),Z5013,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1863,(R Z5685 u124 124),Z1863,Z1863⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7078 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R Z4298 u90 90),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z983,(R (R (R Z5139 u84 84) u102 102) u107 107),Z983,Z983⟩,⟨(R u121 Z2126 121),Z6716,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3424,(R Z7287 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z450,(R Z4582 u124 124),Z450,Z450⟩,⟨(R u121 Z1277 121),(R Z5279 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2524 57),Z6816,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3645,(R (R Z7522 u28 28) u31 31),Z3645,Z3645⟩⟩,⟨⟨Z596,(R (R Z4857 u102 102) u124 124),Z596,Z596⟩,⟨(R u1 Z1672 1),(R Z5454 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2693 120),(R Z6922 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3840,(R Z7690 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4152 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z5052 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R (R (R Z5723 u102 102) u107 107) u124 124),Z1928,Z1928⟩,⟨(R u121 Z3059 121),(R (R Z7128 u28 28) u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4379 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,(R Z5178 u84 84),Z1082,Z1082⟩,⟨(R Z2212 u44 44),(R Z6744 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3488,(R (R Z7366 u31 31) u44 44),Z3488,Z3488⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z4644 u124 124),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1372,(R Z5319 u90 90),Z1372,Z1372⟩,⟨(R Z2586 u34 34),(R Z6842 u28 28),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3691,(R Z7579 u31 31),Z3691,Z3691⟩⟩,⟨⟨Z644,(R Z4911 u84 84),Z644,Z644⟩,⟨(R u98 Z1752 98),(R Z5497 u124 124),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),Z6960,(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩,⟨Z3878,Z7730,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4211 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z5766 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,(R Z7179 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z342 7),(R Z4478 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5210,Z1129,Z1129⟩,⟨Z2336,Z6763,Z2336,Z2336⟩,⟨Z3528,Z7437,Z3528,Z3528⟩⟩,⟨⟨(R Z541 u107 107),Z4746,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1391,(R (R Z5363 u90 90) u102 102),Z1391,Z1391⟩,⟨Z2635,Z6869,Z2635,Z2635⟩,⟨Z3756,(R Z7602 u31 31),Z3756,Z3756⟩⟩,⟨⟨Z683,(R Z4942 u90 90),Z683,Z683⟩,⟨Z1794,Z5545,Z1794,Z1794⟩,⟨(R u120 Z2854 120),(R Z6999 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z3978 u84 84),(R (R Z7759 u28 28) u44 44),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R Z5105 u84 84),Z943,Z943⟩,⟨(R u48 Z2041 48),(R Z5830 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3375,Z7243,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),(R Z4535 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1194,Z5252,Z1194,Z1194⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6789 u44 44),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3579,(R Z7479 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z580,(R Z4789 u90 90),Z580,Z580⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R Z5392 u90 90),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨Z2665,(R Z6889 u85 85),Z2665,Z2665⟩,⟨Z3800,(R Z7636 u85 85),Z3800,Z3800⟩⟩,⟨⟨(R u71 Z739 71),Z4975,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1847 98),(R Z5582 u124 124),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z7056 u85 85),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩,⟨(R Z4052 u84 84),(R (R Z7791 u31 31) u44 44),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4115 u124 124),Z7840,(R u1 Z16 1)⟩,⟨(R Z806 u112 112),(R Z5019 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1879,Z5698,Z1879,Z1879⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7090,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4308 u90 90) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z992 u28 28),(R (R (R Z5146 u84 84) u102 102) u124 124),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),Z6726,(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨Z3430,(R Z7295 u85 85),Z3430,Z3430⟩⟩,⟨⟨Z459,(R Z4604 u107 107),Z459,Z459⟩,⟨(R (R Z1310 u28 28) u30 30),Z5286,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2542 121),(R Z6826 u85 85),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3654,(R Z7529 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z609,(R Z4870 u107 107),Z609,Z609⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5459 u102 102),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2716 u84 84) u124 124),Z6927,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3860,(R Z7695 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4168 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z5061 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1946 u34 34) u46 46),(R Z5738 u102 102),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7135 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4386 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1089,(R (R Z5185 u84 84) u124 124),Z1089,Z1089⟩,⟨(R (R Z2290 u107 107) u112 112),Z6749,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3500,(R Z7393 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z503,Z4680,Z503,Z503⟩,⟨Z1376,(R (R Z5329 u90 90) u102 102),Z1376,Z1376⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6846 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3710,Z7586,Z3710,Z3710⟩⟩,⟨⟨Z651,(R Z4921 u90 90),Z651,Z651⟩,⟨(R (R u98 (R Z1763 u66 66) 98) u102 102),Z5524,(R (R u98 (R Z1763 u66 66) 98) u102 102),(R (R u98 (R Z1763 u66 66) 98) u102 102)⟩,⟨(R u62 Z2781 62),Z6966,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3882,(R (R Z7736 u28 28) u31 31),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z162,Z4223,Z162,Z162⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5084 u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2010 71),(R Z5790 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3333,(R Z7192 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z362 71),Z4495,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z5217,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6770 u31 31),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3546,(R Z7447 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z546,(R Z4753 u84 84),Z546,Z546⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5368 u90 90) u102 102),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2646,Z6875,Z2646,Z2646⟩,⟨Z3762,(R Z7614 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4947 u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1814,(R Z5551 u107 107),Z1814,Z1814⟩,⟨Z2863,Z7020,Z2863,Z2863⟩,⟨Z4002,(R (R Z7765 u28 28) u44 44),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),(R Z5110 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 Z2075 120),(R Z5858 u124 124),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3382,(R Z7252 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4545 u102 102) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1224 120),(R Z5258 u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6797 u31 31),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3596,Z7486,Z3596,Z3596⟩⟩,⟨⟨Z584,(R (R Z4797 u90 90) u124 124),Z584,Z584⟩,⟨Z1591,(R (R Z5406 u90 90) u124 124),Z1591,Z1591⟩,⟨Z2670,Z6894,Z2670,Z2670⟩,⟨Z3806,(R (R Z7645 u28 28) u85 85),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z746 71),Z4994,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1851,(R Z5659 u102 102),Z1851,Z1851⟩,⟨(R u57 Z2940 57),Z7062,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4060 u90 90),(R Z7795 u31 31),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4128 u84 84) u90 90),Z7846,(R u65 Z25 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5027 u107 107) u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1897,(R Z5709 u102 102),Z1897,Z1897⟩,⟨(R u57 Z3021 57),Z7102,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4331,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1041,(R (R Z5155 u84 84) u124 124),Z1041,Z1041⟩,⟨(R u98 Z2171 98),Z6731,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3446,Z7301,Z3446,Z3446⟩⟩,⟨⟨Z467,(R (R Z4616 u107 107) u124 124),Z467,Z467⟩,⟨Z1341,Z5299,Z1341,Z1341⟩,⟨(R u121 Z2550 121),Z6832,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,(R Z7557 u44 44),Z3663,Z3663⟩⟩,⟨⟨Z628,(R Z4892 u124 124),Z628,Z628⟩,⟨(R u65 Z1698 65),(R Z5475 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2729,(R Z6937 u31 31),Z2729,Z2729⟩,⟨Z3864,(R Z7714 u44 44),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4182 u84 84) u124 124),Z88,Z88⟩,⟨Z873,(R Z5065 u84 84),Z873,Z873⟩,⟨Z1977,(R (R Z5745 u102 102) u124 124),Z1977,Z1977⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7154 u44 44),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z334,Z4400,Z334,Z334⟩,⟨(R Z1101 u30 30),(R (R Z5197 u90 90) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2295,(R Z6754 u28 28),Z2295,Z2295⟩,⟨Z3506,Z7412,Z3506,Z3506⟩⟩,⟨⟨Z515,Z4696,Z515,Z515⟩,⟨Z1381,(R (R Z5338 u90 90) u124 124),Z1381,Z1381⟩,⟨Z2619,(R (R Z6852 u31 31) u44 44),Z2619,Z2619⟩,⟨Z3718,(R Z7592 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z657,Z4929,Z657,Z657⟩,⟨Z1768,(R (R Z5533 u102 102) u107 107),Z1768,Z1768⟩,⟨(R Z2795 u56 56),(R Z6980 u85 85),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3886,(R (R Z7740 u28 28) u31 31),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z166,Z4236,Z166,Z166⟩,⟨Z926,(R (R Z5091 u84 84) u102 102),Z926,Z926⟩,⟨(R u71 Z2018 71),(R Z5802 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3351,Z7199,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z366 71),(R Z4508 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z5225,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2402 48),Z6776,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3564,(R (R Z7457 u31 31) u44 44),Z3564,Z3564⟩⟩,⟨⟨Z557,(R Z4764 u84 84),Z557,Z557⟩,⟨Z1447,(R Z5378 u90 90),Z1447,Z1447⟩,⟨Z2655,(R Z6880 u44 44),Z2655,Z2655⟩,⟨Z3776,Z7622,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z707 7),(R Z4955 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R (R Z5557 u107 107) u124 124),Z1818,Z1818⟩,⟨(R u120 Z2911 120),(R Z7032 u44 44),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨(R Z4014 u107 107),(R (R Z7778 u31 31) u44 44),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨Z265,(R Z4282 u90 90),Z265,Z265⟩,⟨Z969,(R Z5128 u84 84),Z969,Z969⟩,⟨(R u57 Z2089 57),(R Z6065 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,(R Z7262 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z422 65),(R Z4554 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5263 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z6806 u85 85),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3616,(R Z7497 u44 44),Z3616,Z3616⟩⟩,⟨⟨Z588,(R Z4811 u124 124),Z588,Z588⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5443 u102 102),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2680,Z6898,Z2680,Z2680⟩,⟨Z3823,(R (R Z7657 u31 31) u85 85),Z3823,Z3823⟩⟩,⟨⟨Z754,(R Z5000 u124 124),Z754,Z754⟩,⟨(R u98 Z1855 98),(R Z5670 u124 124),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u57 Z2947 57),Z7068,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4079 u102 102),(R Z7823 u44 44),(R Z4079 u102 102),(R Z4079 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4092,(R Z7828 u44 44),(R u1 Z5 1)⟩,⟨(R u32 Z772 32),(R Z5007 u102 102),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u98 Z1860 98),(R (R Z5678 u107 107) u124 124),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u121 Z2961 121),Z7075,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,(R Z4294 u90 90),Z271,Z271⟩,⟨Z977,(R Z5134 u84 84),Z977,Z977⟩,⟨(R u121 Z2115 121),Z6713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3417,Z7281,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z431 65),Z4572,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),Z5273,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2512 57),Z6813,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3627,(R Z7513 u31 31),Z3627,Z3627⟩⟩,⟨⟨Z593,(R (R Z4850 u102 102) u107 107),Z593,Z593⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5449,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2689 u56 56),Z6915,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3835,(R (R Z7683 u44 44) u85 85),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4142 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R Z5045 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1922 u102 102),(R (R Z5719 u102 102) u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z3032 57),Z7121,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4364 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R Z5167 u84 84),Z1077,Z1077⟩,⟨Z2207,(R Z6738 u28 28),Z2207,Z2207⟩,⟨Z3455,(R Z7341 u85 85),Z3455,Z3455⟩⟩,⟨⟨(R Z488 u66 66),Z4636,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R Z1365 u28 28),(R Z5313 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2582,Z6837,Z2582,Z2582⟩,⟨Z3675,(R (R Z7569 u31 31) u85 85),Z3675,Z3675⟩⟩,⟨⟨Z637,(R Z4907 u84 84),Z637,Z637⟩,⟨(R u98 Z1740 98),(R Z5486 u124 124),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2757,(R Z6950 u31 31),Z2757,Z2757⟩,⟨Z3875,Z7725,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4199,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,(R (R Z5073 u84 84) u90 90),Z884,Z884⟩,⟨(R u7 Z1990 7),(R (R Z5759 u107 107) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,(R Z7167 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R Z4415 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R Z5203 u90 90),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6760 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,(R (R Z7424 u28 28) u85 85),Z3521,Z3521⟩⟩,⟨⟨Z525,(R Z4733 u84 84),Z525,Z525⟩,⟨Z1388,(R Z5358 u90 90),Z1388,Z1388⟩,⟨Z2629,(R Z6865 u44 44),Z2629,Z2629⟩,⟨Z3737,(R Z7598 u31 31),Z3737,Z3737⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4937 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1789,(R (R Z5540 u102 102) u124 124),Z1789,Z1789⟩,⟨(R u63 Z2843 63),(R (R Z6992 u28 28) u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R Z3966 u124 124),(R Z7753 u28 28),(R Z3966 u124 124),(R Z3966 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4255 u90 90),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z940,(R (R Z5100 u84 84) u124 124),Z940,Z940⟩,⟨Z2024,(R (R Z5812 u107 107) u124 124),Z2024,Z2024⟩,⟨Z3359,Z7222,Z3359,Z3359⟩⟩,⟨⟨Z386,(R Z4524 u102 102),Z386,Z386⟩,⟨Z1182,(R Z5233 u124 124),Z1182,Z1182⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6786,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3572,Z7471,Z3572,Z3572⟩⟩,⟨⟨Z577,(R Z4782 u124 124),Z577,Z577⟩,⟨Z1485,(R (R Z5386 u90 90) u107 107),Z1485,Z1485⟩,⟨Z2662,Z6886,Z2662,Z2662⟩,⟨Z3793,(R Z7628 u44 44),Z3793,Z3793⟩⟩,⟨⟨(R u7 Z723 7),(R Z4970 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1839 u34 34) u44 44),Z5573,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u128 (R u120 Z2922 120) 128),(R Z7049 u44 44),(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩,⟨(R Z4041 u124 124),(R Z7785 u31 31),(R Z4041 u124 124),(R Z4041 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4107,Z7835,(R u1 Z13 1)⟩,⟨Z785,Z5015,Z785,Z785⟩,⟨Z1864,Z5693,Z1864,Z1864⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7079,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R Z4300 u90 90),(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨Z986,(R (R Z5142 u84 84) u102 102),Z986,Z986⟩,⟨(R u121 Z2128 121),Z6718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,(R Z7288 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z452,(R Z4584 u124 124),Z452,Z452⟩,⟨(R u121 Z1279 121),(R Z5280 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2535 121),(R (R Z6820 u31 31) u85 85),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7524 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z597,Z4863,Z597,Z597⟩,⟨(R u1 Z1674 1),(R (R Z5455 u102 102) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2695,(R Z6923 u31 31),Z2695,Z2695⟩,⟨Z3854,(R Z7692 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4154 u84 84) u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u65 Z845 65),(R (R Z5057 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1934,(R Z5726 u102 102),Z1934,Z1934⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7130 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4380 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1083,(R Z5179 u84 84),Z1083,Z1083⟩,⟨(R Z2213 u44 44),Z6745,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3489,(R Z7367 u31 31),Z3489,Z3489⟩⟩,⟨⟨Z493,Z4675,Z493,Z493⟩,⟨Z1373,(R Z5321 u90 90),Z1373,Z1373⟩,⟨(R u98 Z2589 98),(R Z6843 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3696,Z7583,Z3696,Z3696⟩⟩,⟨⟨Z646,(R (R Z4912 u84 84) u107 107),Z646,Z646⟩,⟨(R (R u98 (R Z1760 u66 66) 98) u102 102),(R Z5501 u124 124),(R (R u98 (R Z1760 u66 66) 98) u102 102),(R (R u98 (R Z1760 u66 66) 98) u102 102)⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z6961 u28 28),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩,⟨Z3879,Z7731,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z141,(R Z4212 u102 102),Z141,Z141⟩,⟨(R (R Z913 u66 66) u84 84),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u7 Z1996 7),(R Z5777 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,Z7186,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z343 7),Z4482,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R Z5211 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2339,Z6764,Z2339,Z2339⟩,⟨Z3531,Z7442,Z3531,Z3531⟩⟩,⟨⟨(R Z543 u107 107),(R Z4749 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1392,(R (R (R Z5364 u90 90) u102 102) u107 107),Z1392,Z1392⟩,⟨Z2637,Z6871,Z2637,Z2637⟩,⟨Z3758,(R Z7603 u31 31),Z3758,Z3758⟩⟩,⟨⟨Z689,(R (R Z4943 u90 90) u107 107),Z689,Z689⟩,⟨Z1797,Z5546,Z1797,Z1797⟩,⟨(R u120 Z2855 120),(R Z7007 u31 31),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z3980 u84 84),(R Z7761 u28 28),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4270 u90 90) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z956,(R (R Z5106 u84 84) u107 107),Z956,Z956⟩,⟨(R u48 Z2048 48),(R Z5833 u124 124),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3376,Z7246,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z395 1),(R Z4536 u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1199 32),Z5253,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6790,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3589,Z7481,Z3589,Z3589⟩⟩,⟨⟨Z581,(R (R Z4790 u90 90) u107 107),Z581,Z581⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R Z5393 u90 90),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨Z2666,Z6890,Z2666,Z2666⟩,⟨Z3801,(R (R Z7639 u44 44) u85 85),Z3801,Z3801⟩⟩,⟨⟨(R u71 Z740 71),(R Z4977 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1848 98),(R (R Z5654 u102 102) u107 107),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2933 57),(R Z7058 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4055,(R (R Z7792 u31 31) u44 44),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4116 u124 124),Z7842,(R u1 Z17 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5021 u107 107),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1883,(R Z5700 u124 124),Z1883,Z1883⟩,⟨Z3018,Z7096,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z314 7),Z4315,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z996 u28 28),(R (R Z5148 u84 84) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6727 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3441,(R Z7297 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z460,(R Z4607 u107 107),Z460,Z460⟩,⟨(R (R Z1311 u28 28) u30 30),Z5287,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2544 121),(R Z6827 u85 85),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3656,Z7547,Z3656,Z3656⟩⟩,⟨⟨Z620,(R Z4871 u107 107),Z620,Z620⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5460 u102 102),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2719,Z6933,Z2719,Z2719⟩,⟨Z3861,(R (R Z7701 u31 31) u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z859 u85 85),(R (R Z5062 u84 84) u102 102),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1948 u46 46),(R Z5739 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z3188 62),(R Z7138 u31 31),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4387 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1092,(R (R Z5188 u84 84) u124 124),Z1092,Z1092⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z6751,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3501,Z7398,Z3501,Z3501⟩⟩,⟨⟨Z506,(R Z4687 u124 124),Z506,Z506⟩,⟨Z1377,(R Z5330 u90 90),Z1377,Z1377⟩,⟨Z2613,(R Z6849 u31 31),Z2613,Z2613⟩,⟨Z3713,(R (R Z7588 u28 28) u31 31),Z3713,Z3713⟩⟩,⟨⟨Z652,(R Z4926 u102 102),Z652,Z652⟩,⟨(R (R u98 (R Z1764 u66 66) 98) u102 102),Z5527,(R (R u98 (R Z1764 u66 66) 98) u102 102),(R (R u98 (R Z1764 u66 66) 98) u102 102)⟩,⟨(R u62 Z2789 62),Z6969,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3883,(R (R (R Z7737 u28 28) u31 31) u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z163,Z4229,Z163,Z163⟩,⟨Z917,(R (R (R Z5086 u84 84) u90 90) u124 124),Z917,Z917⟩,⟨(R u71 Z2012 71),(R Z5791 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3337,Z7195,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),Z4498,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5218,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6772,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3547,(R Z7448 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z547,(R Z4754 u84 84),Z547,Z547⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5369 u90 90) u102 102),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2647,Z6876,Z2647,Z2647⟩,⟨Z3763,Z7615,Z3763,Z3763⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4948 u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1815 u107 107),(R Z5553 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2877 u127 127),Z7028,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z4008 u102 102),(R Z7766 u28 28),(R Z4008 u102 102),(R Z4008 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R Z5111 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5864 u124 124),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3384,(R (R Z7253 u28 28) u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4546 u102 102) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5259 u102 102) u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u48 Z2463 48),Z6799,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3613,Z7488,Z3613,Z3613⟩⟩,⟨⟨Z585,(R Z4802 u102 102),Z585,Z585⟩,⟨(R Z1600 u96 96),(R (R Z5410 u90 90) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2674,Z6895,Z2674,Z2674⟩,⟨Z3817,(R (R (R Z7648 u28 28) u44 44) u85 85),Z3817,Z3817⟩⟩,⟨⟨(R u71 Z748 71),Z4996,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1852,(R (R Z5661 u102 102) u124 124),Z1852,Z1852⟩,⟨(R u57 Z2941 57),Z7063,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4063,(R Z7796 u31 31),Z4063,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4130 u84 84),(R Z7849 u44 44),(R u65 Z26 65)⟩,⟨Z811,Z5030,Z811,Z811⟩,⟨Z1911,(R Z5712 u102 102),Z1911,Z1911⟩,⟨(R u57 Z3022 57),Z7104,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4335 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1044,(R (R Z5157 u84 84) u107 107),Z1044,Z1044⟩,⟨(R u98 Z2177 98),Z6732,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3447,Z7302,Z3447,Z3447⟩⟩,⟨⟨Z470,Z4627,Z470,Z470⟩,⟨Z1355,(R Z5301 u124 124),Z1355,Z1355⟩,⟨(R u121 Z2551 121),Z6833,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,Z7559,Z3665,Z3665⟩⟩,⟨⟨Z629,(R Z4899 u124 124),Z629,Z629⟩,⟨(R u65 Z1700 65),(R Z5476 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z6939,Z2735,Z2735⟩,⟨Z3866,Z7715,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4183 u84 84) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,(R Z5067 u84 84),Z875,Z875⟩,⟨(R u7 Z1981 7),(R (R Z5748 u102 102) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7155,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4402,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1102 u30 30),(R Z5198 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2310,(R Z6755 u31 31),Z2310,Z2310⟩,⟨Z3508,(R Z7413 u28 28),Z3508,Z3508⟩⟩,⟨⟨Z518,(R Z4703 u124 124),Z518,Z518⟩,⟨Z1384,(R (R Z5352 u90 90) u102 102),Z1384,Z1384⟩,⟨Z2620,(R Z6853 u31 31),Z2620,Z2620⟩,⟨Z3719,(R (R Z7593 u28 28) u44 44),Z3719,Z3719⟩⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨Z1770,(R Z5534 u102 102),Z1770,Z1770⟩,⟨Z2825,(R Z6983 u31 31),Z2825,Z2825⟩,⟨Z3895,(R Z7749 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z185,Z4240,Z185,Z185⟩,⟨Z928,(R Z5092 u84 84),Z928,Z928⟩,⟨(R u71 Z2019 71),(R Z5803 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3352,Z7200,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),(R Z4515 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R Z5226 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6779,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3566,(R Z7458 u31 31),Z3566,Z3566⟩⟩,⟨⟨Z573,(R (R Z4766 u84 84) u124 124),Z573,Z573⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5380 u90 90) u124 124),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2657,Z6881,Z2657,Z2657⟩,⟨Z3778,(R Z7623 u44 44),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z710 7),Z4962,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1824,Z5560,Z1824,Z1824⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7034,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩,⟨Z4020,(R Z7779 u31 31),Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z267,(R Z4283 u90 90),Z267,Z267⟩,⟨Z971,(R (R Z5129 u84 84) u107 107),Z971,Z971⟩,⟨(R u57 Z2091 57),Z6073,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3390,Z7273,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),Z4560,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),(R Z5264 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z6808 u28 28),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3617,Z7498,Z3617,Z3617⟩⟩,⟨⟨Z589,(R Z4817 u107 107),Z589,Z589⟩,⟨(R (R Z1604 u96 96) u127 127),Z5444,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2681,Z6899,Z2681,Z2681⟩,⟨Z3824,(R (R Z7658 u31 31) u85 85),Z3824,Z3824⟩⟩,⟨⟨Z758,(R Z5002 u102 102),Z758,Z758⟩,⟨(R u98 Z1856 98),(R Z5672 u107 107),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7069,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4080 u102 102),Z7824,(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4099,Z7830,(R u1 Z6 1)⟩,⟨(R u48 (R u32 Z774 32) 48),(R Z5008 u102 102),(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨Z1861,Z5681,Z1861,Z1861⟩,⟨(R u121 Z2962 121),Z7076,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R Z4295 u90 90),Z287,Z287⟩,⟨Z980,(R (R Z5136 u84 84) u124 124),Z980,Z980⟩,⟨(R u121 Z2117 121),Z6714,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3418,(R Z7283 u44 44),Z3418,Z3418⟩⟩,⟨⟨Z436,Z4575,Z436,Z436⟩,⟨(R u121 Z1274 121),(R Z5275 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2518 57),(R Z6814 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z7517,Z3642,Z3642⟩⟩,⟨⟨Z594,(R Z4853 u102 102),Z594,Z594⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z5450,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R Z2691 u56 56),Z6919,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3837,(R Z7685 u85 85),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4144 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),Z5047,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1923,(R (R Z5720 u102 102) u107 107),Z1923,Z1923⟩,⟨(R u57 Z3033 57),Z7123,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4375,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R Z5168 u84 84),Z1079,Z1079⟩,⟨Z2209,Z6741,Z2209,Z2209⟩,⟨Z3456,(R (R Z7358 u28 28) u44 44),Z3456,Z3456⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z4642 u124 124),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1369,(R Z5315 u90 90),Z1369,Z1369⟩,⟨(R Z2584 u34 34),(R (R Z6839 u28 28) u31 31),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3677,(R Z7576 u85 85),Z3677,Z3677⟩⟩,⟨⟨Z638,(R Z4909 u84 84),Z638,Z638⟩,⟨(R u98 Z1741 98),Z5494,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6954,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3876,(R Z7727 u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4206,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z887,(R (R Z5076 u84 84) u90 90),Z887,Z887⟩,⟨(R u7 Z1992 7),Z5762,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3320,(R Z7168 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z340 7),(R Z4416 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5204 u90 90),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R Z2321 u61 61),Z6761,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,(R Z7427 u85 85),Z3524,Z3524⟩⟩,⟨⟨Z531,(R Z4735 u90 90),Z531,Z531⟩,⟨Z1389,(R Z5359 u90 90),Z1389,Z1389⟩,⟨Z2632,Z6866,Z2632,Z2632⟩,⟨Z3739,(R Z7599 u31 31),Z3739,Z3739⟩⟩,⟨⟨Z679,(R Z4940 u90 90),Z679,Z679⟩,⟨Z1790,(R Z5542 u107 107),Z1790,Z1790⟩,⟨(R Z2848 u56 56),(R Z6994 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z3967 u124 124),(R (R Z7755 u28 28) u44 44),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4259 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z941,(R Z5103 u84 84),Z941,Z941⟩,⟨Z2030,Z5824,Z2030,Z2030⟩,⟨Z3372,(R Z7233 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z387,(R Z4531 u102 102),Z387,Z387⟩,⟨(R u32 Z1187 32),(R Z5247 u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u63 Z2413 63),Z6787,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3574,Z7472,Z3574,Z3574⟩⟩,⟨⟨Z578,(R Z4787 u90 90),Z578,Z578⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z5388 u90 90) u107 107) u124 124),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨Z2663,Z6887,Z2663,Z2663⟩,⟨Z3795,Z7630,Z3795,Z3795⟩⟩,⟨⟨(R u71 Z733 71),Z4971,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1845 98),(R Z5575 u124 124),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u120 Z2923 120),Z7051,(R u120 Z2923 120),(R u120 Z2923 120)⟩,⟨(R Z4042 u124 124),(R (R Z7787 u31 31) u44 44),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4108,(R Z7837 u44 44),(R u1 Z14 1)⟩,⟨Z795,Z5016,Z795,Z795⟩,⟨Z1869,Z5694,Z1869,Z1869⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7080,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R (R Z4306 u90 90) u124 124),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z989,(R (R Z5143 u84 84) u102 102),Z989,Z989⟩,⟨(R Z2131 u107 107),Z6720,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3427,Z7290,Z3427,Z3427⟩⟩,⟨⟨Z453,(R Z4590 u107 107),Z453,Z453⟩,⟨(R u121 Z1280 121),(R Z5281 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2538 121),(R Z6822 u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,(R Z7526 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z598,(R Z4866 u124 124),Z598,Z598⟩,⟨(R u1 Z1677 1),(R Z5456 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 Z2698 120),Z6925,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3858,(R (R Z7693 u28 28) u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4160 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5058 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1940,(R Z5728 u102 102),Z1940,Z1940⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7132 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4383,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1086,(R (R Z5181 u84 84) u124 124),Z1086,Z1086⟩,⟨Z2283,Z6746,Z2283,Z2283⟩,⟨Z3495,Z7378,Z3495,Z3495⟩⟩,⟨⟨Z499,Z4676,Z499,Z499⟩,⟨Z1374,(R Z5322 u90 90),Z1374,Z1374⟩,⟨(R u98 Z2596 98),(R (R Z6844 u28 28) u44 44),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3707,(R Z7584 u44 44),Z3707,Z3707⟩⟩,⟨⟨Z647,(R Z4917 u84 84),Z647,Z647⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u102 102),(R Z5504 u124 124),(R (R u98 (R Z1761 u66 66) 98) u102 102),(R (R u98 (R Z1761 u66 66) 98) u102 102)⟩,⟨(R u62 Z2777 62),(R Z6962 u31 31),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3880,(R (R Z7734 u28 28) u31 31),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z160,Z4215,Z160,Z160⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z5781 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,Z7189,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),Z4484,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5213 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6766,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3534,(R (R Z7444 u28 28) u31 31),Z3534,Z3534⟩⟩,⟨⟨(R Z544 u107 107),(R Z4751 u84 84),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1393,(R (R Z5365 u90 90) u102 102),Z1393,Z1393⟩,⟨Z2642,Z6872,Z2642,Z2642⟩,⟨Z3759,Z7612,Z3759,Z3759⟩⟩,⟨⟨(R Z700 u110 110),(R Z4944 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1803,Z5547,Z1803,Z1803⟩,⟨(R u120 Z2857 120),Z7017,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z3986 u90 90),(R (R Z7763 u28 28) u44 44),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4271 u90 90) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z5107 u84 84),Z958,Z958⟩,⟨(R Z2053 u56 56),Z5853,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3378,(R (R Z7248 u28 28) u31 31),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z396 1),(R Z4539 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1205 u56 56),Z5254,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6791,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3591,(R Z7483 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z582,(R Z4793 u90 90),Z582,Z582⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z5395 u90 90) u124 124),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨Z2668,(R Z6891 u28 28),Z2668,Z2668⟩,⟨Z3803,(R Z7641 u85 85),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z742 71),(R Z4991 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1849,(R Z5657 u102 102),Z1849,Z1849⟩,⟨(R u57 Z2935 57),(R Z7059 u31 31),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4058 u90 90),(R (R Z7793 u31 31) u44 44),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4124 u84 84),(R Z7843 u44 44),(R u1 Z18 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5023 u107 107),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1893,(R Z5703 u124 124),Z1893,Z1893⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7097 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4322,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,(R Z5149 u84 84),Z1032,Z1032⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),Z6728,(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,⟨Z3443,(R Z7298 u31 31),Z3443,Z3443⟩⟩,⟨⟨Z462,(R (R Z4614 u107 107) u124 124),Z462,Z462⟩,⟨(R Z1312 u28 28),Z5288,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2547 121),(R Z6829 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,(R Z7548 u44 44),Z3658,Z3658⟩⟩,⟨⟨Z621,(R (R Z4874 u107 107) u124 124),Z621,Z621⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5462 u102 102) u124 124),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2722,(R Z6934 u85 85),Z2722,Z2722⟩,⟨Z3862,(R Z7703 u31 31),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4172 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R Z5063 u84 84),Z864,Z864⟩,⟨(R (R Z1949 u34 34) u46 46),(R (R Z5741 u102 102) u124 124),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7140 u31 31),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4391,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1095,(R Z5194 u90 90),Z1095,Z1095⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z6752 u85 85),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3503,Z7406,Z3503,Z3503⟩⟩,⟨⟨Z512,(R Z4688 u124 124),Z512,Z512⟩,⟨Z1378,(R (R Z5331 u90 90) u107 107),Z1378,Z1378⟩,⟨Z2616,(R Z6850 u31 31),Z2616,Z2616⟩,⟨Z3715,(R Z7590 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z653,Z4927,Z653,Z653⟩,⟨Z1765,(R Z5530 u124 124),Z1765,Z1765⟩,⟨(R u62 Z2790 62),(R Z6975 u85 85),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3884,(R (R Z7738 u28 28) u31 31),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z164,Z4231,Z164,Z164⟩,⟨Z919,(R Z5088 u84 84),Z919,Z919⟩,⟨(R u71 Z2013 71),(R Z5792 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3339,Z7197,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z364 71),Z4500,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R Z5220 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2347 u125 125),Z6774,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3550,(R (R Z7449 u28 28) u44 44),Z3550,Z3550⟩⟩,⟨⟨Z548,(R (R Z4757 u84 84) u102 102),Z548,Z548⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z5371 u90 90) u102 102) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2649,(R Z6878 u44 44),Z2649,Z2649⟩,⟨Z3764,Z7616,Z3764,Z3764⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4950 u90 90) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1816 u107 107),(R Z5554 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u128 (R u120 Z2909 120) 128),Z7029,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩,⟨Z4010,(R Z7768 u28 28),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4278 u90 90) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5113 u84 84) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z6029,Z2083,Z2083⟩,⟨Z3385,(R Z7255 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4547 u102 102) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z5260 u102 102),Z1235,Z1235⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z6801,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3614,(R Z7491 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z586,(R Z4804 u107 107),Z586,Z586⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5413 u90 90) u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2675,Z6896,Z2675,Z2675⟩,⟨Z3818,(R (R Z7650 u28 28) u85 85),Z3818,Z3818⟩⟩,⟨⟨(R u71 Z749 71),Z4997,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1853,(R Z5663 u107 107),Z1853,Z1853⟩,⟨(R u57 Z2945 57),(R Z7064 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4067,Z7821,Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4134 u84 84),(R Z7851 u44 44),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z5032,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,(R Z5713 u102 102),Z1914,Z1914⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7105,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4347,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,(R (R Z5159 u84 84) u107 107),Z1046,Z1046⟩,⟨(R (R Z2185 u110 110) u122 122),Z6733,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3451,Z7305,Z3451,Z3451⟩⟩,⟨⟨Z473,Z4628,Z473,Z473⟩,⟨Z1361,Z5303,Z1361,Z1361⟩,⟨Z2560,Z6834,Z2560,Z2560⟩,⟨Z3666,Z7564,Z3666,Z3666⟩⟩,⟨⟨Z631,(R Z4904 u84 84),Z631,Z631⟩,⟨(R u65 Z1701 65),(R Z5477 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2740 u61 61),Z6940,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3868,Z7716,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4184 u84 84) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z877,(R Z5068 u84 84),Z877,Z877⟩,⟨(R u7 Z1984 7),(R Z5753 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7163 u44 44),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4407,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R (R Z5199 u90 90) u107 107),Z1114,Z1114⟩,⟨(R (R Z2316 u46 46) u61 61),Z6757,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3512,Z7416,Z3512,Z3512⟩⟩,⟨⟨Z519,(R Z4704 u124 124),Z519,Z519⟩,⟨Z1385,(R Z5353 u90 90),Z1385,Z1385⟩,⟨Z2623,(R Z6854 u31 31),Z2623,Z2623⟩,⟨Z3722,(R Z7594 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4932,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1773,(R Z5536 u102 102),Z1773,Z1773⟩,⟨(R u63 Z2836 63),Z6985,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z3903 u84 84),(R (R Z7750 u28 28) u44 44),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4247 u124 124),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z932,(R Z5094 u84 84),Z932,Z932⟩,⟨(R u71 Z2021 71),(R (R Z5805 u107 107) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3353,Z7210,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4518 u102 102) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z5227,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6780,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3568,(R Z7459 u31 31),Z3568,Z3568⟩⟩,⟨⟨Z574,(R Z4768 u90 90),Z574,Z574⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5382 u90 90) u107 107),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2658,Z6882,Z2658,Z2658⟩,⟨Z3780,Z7625,Z3780,Z3780⟩⟩,⟨⟨(R u7 Z714 7),(R Z4964 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1825,Z5562,Z1825,Z1825⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7036,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩,⟨Z4028,(R Z7780 u31 31),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z268,(R Z4284 u90 90),Z268,Z268⟩,⟨Z973,(R Z5130 u84 84),Z973,Z973⟩,⟨(R u57 Z2095 57),Z6081,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3412,(R Z7274 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z427 65),Z4567,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5266 u102 102) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z6809 u31 31),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3618,(R Z7501 u85 85),Z3618,Z3618⟩⟩,⟨⟨Z590,(R Z4824 u124 124),Z590,Z590⟩,⟨(R Z1605 u127 127),(R Z5445 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2682,Z6900,Z2682,Z2682⟩,⟨Z3825,(R Z7668 u85 85),Z3825,Z3825⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R (R Z5003 u102 102) u107 107),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u98 Z1857 98),(R Z5674 u107 107),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2955 121),(R Z7070 u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4084,Z7825,Z4084,Z4084⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4100,Z7831,(R u1 Z7 1)⟩,⟨(R u48 (R u32 Z777 32) 48),(R (R Z5010 u102 102) u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1862,Z5683,Z1862,Z1862⟩,⟨(R u121 Z2963 121),Z7077,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4296 u90 90),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z982,(R (R Z5138 u84 84) u102 102),Z982,Z982⟩,⟨(R u121 Z2119 121),Z6715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,Z7285,Z3422,Z3422⟩⟩,⟨⟨Z440,Z4576,Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5277 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2521 57),Z6815,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,(R Z7518 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z595,(R Z4854 u102 102),Z595,Z595⟩,⟨Z1659,(R Z5452 u124 124),Z1659,Z1659⟩,⟨(R Z2692 u56 56),(R Z6920 u85 85),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3839,(R (R Z7688 u28 28) u31 31),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4148 u84 84) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z828 1),(R Z5049 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1927,(R (R Z5721 u102 102) u107 107),Z1927,Z1927⟩,⟨(R u57 Z3034 57),Z7126,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4376,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1080,(R (R Z5170 u84 84) u124 124),Z1080,Z1080⟩,⟨(R Z2210 u44 44),Z6743,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3458,(R Z7360 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z4643 u124 124),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1370,(R (R Z5318 u90 90) u107 107),Z1370,Z1370⟩,⟨(R Z2585 u34 34),(R Z6841 u28 28),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3689,(R Z7578 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z641,(R (R Z4910 u84 84) u102 102),Z641,Z641⟩,⟨(R u98 Z1746 98),Z5495,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z6955 u44 44),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,⟨Z3877,(R Z7728 u44 44),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4210 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R (R (R Z5077 u84 84) u90 90) u102 102),Z897,Z897⟩,⟨(R u7 Z1993 7),Z5764,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,Z7170,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z341 7),(R Z4470 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5206 u90 90) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2332,Z6762,Z2332,Z2332⟩,⟨Z3525,(R Z7434 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z540,Z4745,Z540,Z540⟩,⟨Z1390,(R (R Z5361 u90 90) u124 124),Z1390,Z1390⟩,⟨Z2634,Z6867,Z2634,Z2634⟩,⟨Z3741,(R (R Z7601 u31 31) u44 44),Z3741,Z3741⟩⟩,⟨⟨Z680,(R (R Z4941 u90 90) u102 102),Z680,Z680⟩,⟨Z1791,Z5543,Z1791,Z1791⟩,⟨(R u120 Z2852 120),(R (R Z6997 u28 28) u44 44),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3976,(R Z7757 u28 28),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z194,(R Z4260 u90 90),Z194,Z194⟩,⟨Z942,(R (R Z5104 u84 84) u102 102),Z942,Z942⟩,⟨(R u48 Z2035 48),(R Z5826 u124 124),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3373,(R Z7236 u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),(R Z4532 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1193 32),(R Z5249 u107 107),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6788,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3575,Z7477,Z3575,Z3575⟩⟩,⟨⟨Z579,(R (R Z4788 u90 90) u102 102),Z579,Z579⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5391 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2664,Z6888,Z2664,Z2664⟩,⟨Z3799,Z7631,Z3799,Z3799⟩⟩,⟨⟨(R u71 Z736 71),Z4974,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1846 98),(R Z5579 u124 124),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u128 (R u120 Z2924 120) 128),Z7055,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩,⟨(R Z4044 u124 124),(R Z7789 u31 31),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4114 u124 124),(R Z7838 u44 44),(R u1 Z15 1)⟩,⟨(R Z805 u96 96),Z5017,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1871,(R Z5696 u124 124),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7081,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4307 u90 90) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z991 u28 28),(R (R Z5144 u84 84) u102 102),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2136,(R Z6722 u31 31),Z2136,Z2136⟩,⟨Z3428,Z7294,Z3428,Z3428⟩⟩,⟨⟨Z456,(R Z4592 u107 107),Z456,Z456⟩,⟨(R Z1282 u90 90),(R (R Z5283 u107 107) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2541 121),(R Z6823 u85 85),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R (R Z7527 u28 28) u44 44),Z3651,Z3651⟩⟩,⟨⟨Z599,(R Z4868 u107 107),Z599,Z599⟩,⟨(R Z1680 u34 34),(R Z5458 u102 102),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R u120 Z2704 120),Z6926,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3859,(R Z7694 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4167 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R Z5059 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5730 u102 102) u124 124),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7133 u28 28) u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4384,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R Z5183 u84 84),Z1088,Z1088⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z6748,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3498,Z7381,Z3498,Z3498⟩⟩,⟨⟨Z500,Z4679,Z500,Z500⟩,⟨Z1375,(R (R Z5325 u90 90) u124 124),Z1375,Z1375⟩,⟨(R u98 Z2602 98),(R Z6845 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3708,Z7585,Z3708,Z3708⟩⟩,⟨⟨Z649,(R (R Z4919 u84 84) u124 124),Z649,Z649⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z5523 u107 107),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R u62 Z2780 62),Z6964,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3881,(R (R Z7735 u28 28) u31 31),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z161,Z4221,Z161,Z161⟩,⟨(R (R Z915 u66 66) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u71 Z2007 71),(R Z5784 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3328,(R Z7190 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z361 71),Z4494,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6767 u85 85),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3545,(R Z7446 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4752 u84 84) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5367 u90 90) u102 102),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2645,(R Z6874 u44 44),Z2645,Z2645⟩,⟨Z3760,Z7613,Z3760,Z3760⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4946 u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1813 u107 107),(R Z5549 u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2858 120),Z7019,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z3988 u90 90),(R (R Z7764 u28 28) u44 44),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4272 u90 90) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R Z5109 u84 84),Z961,Z961⟩,⟨(R u120 Z2062 120),(R Z5855 u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3380,(R Z7250 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z398 1),(R Z4540 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1212 120),(R Z5256 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6796 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3593,(R Z7484 u44 44),Z3593,Z3593⟩⟩,⟨⟨Z583,(R Z4794 u90 90),Z583,Z583⟩,⟨Z1590,(R Z5404 u90 90),Z1590,Z1590⟩,⟨Z2669,(R Z6892 u31 31),Z2669,Z2669⟩,⟨Z3805,(R (R (R Z7643 u28 28) u31 31) u85 85),Z3805,Z3805⟩⟩,⟨⟨(R u71 Z745 71),(R Z4993 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1850,(R Z5658 u102 102),Z1850,Z1850⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4059 u90 90),(R Z7794 u31 31),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4126 u84 84) u90 90),(R Z7844 u44 44),(R u65 Z24 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5025 u107 107),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1894,(R (R Z5708 u102 102) u107 107),Z1894,Z1894⟩,⟨(R u57 Z3020 57),Z7100,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4327 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1038,(R Z5152 u84 84),Z1038,Z1038⟩,⟨(R u98 Z2164 98),Z6729,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3445,Z7300,Z3445,Z3445⟩⟩,⟨⟨Z464,(R (R Z4615 u107 107) u124 124),Z464,Z464⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5290 u124 124),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2548 121),(R Z6830 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z7549,Z3661,Z3661⟩⟩,⟨⟨Z626,(R Z4881 u124 124),Z626,Z626⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5469,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2723,(R Z6936 u28 28),Z2723,Z2723⟩,⟨Z3863,Z7713,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4176 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z866,(R (R Z5064 u84 84) u107 107),Z866,Z866⟩,⟨(R (R Z1950 u34 34) u46 46),(R Z5743 u102 102),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7153,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4399,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1098 u30 30),(R Z5196 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6753,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3505,Z7409,Z3505,Z3505⟩⟩,⟨⟨Z514,Z4695,Z514,Z514⟩,⟨Z1379,(R Z5335 u90 90),Z1379,Z1379⟩,⟨Z2617,(R Z6851 u31 31),Z2617,Z2617⟩,⟨Z3716,(R Z7591 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z654,(R Z4928 u107 107),Z654,Z654⟩,⟨Z1767,(R Z5532 u102 102),Z1767,Z1767⟩,⟨(R u62 Z2792 62),(R (R Z6978 u44 44) u85 85),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3885,(R (R Z7739 u28 28) u31 31),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z165,Z4232,Z165,Z165⟩,⟨Z922,(R Z5090 u84 84),Z922,Z922⟩,⟨(R u71 Z2016 71),(R (R Z5794 u107 107) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3341,(R Z7198 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z365 71),(R Z4506 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R Z5224 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2401,(R Z6775 u44 44),Z2401,Z2401⟩,⟨Z3563,(R Z7451 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z551,(R Z4762 u84 84),Z551,Z551⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5377 u90 90),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2652,(R Z6879 u44 44),Z2652,Z2652⟩,⟨Z3775,Z7621,Z3775,Z3775⟩⟩,⟨⟨Z705,Z4954,Z705,Z705⟩,⟨(R Z1817 u107 107),(R Z5555 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2910 120),(R Z7031 u44 44),(R u120 Z2910 120),(R u120 Z2910 120)⟩,⟨Z4012,(R Z7777 u31 31),Z4012,Z4012⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4279 u90 90) u107 107),Z247,Z247⟩,⟨(R Z968 u84 84),(R (R Z5127 u84 84) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2086 57),Z6041,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3386,(R (R Z7261 u31 31) u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4548 u102 102) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5262 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z6803,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3615,Z7496,Z3615,Z3615⟩⟩,⟨⟨Z587,Z4807,Z587,Z587⟩,⟨(R (R Z1602 u96 96) u127 127),Z5426,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2676,(R Z6897 u44 44),Z2676,Z2676⟩,⟨Z3821,(R (R (R Z7656 u31 31) u44 44) u85 85),Z3821,Z3821⟩⟩,⟨⟨(R u71 Z751 71),Z4998,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1854,Z5667,Z1854,Z1854⟩,⟨(R u57 Z2946 57),Z7067,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4068,Z7822,Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4135 u84 84),Z7852,(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z5034 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u102 102),(R (R Z5715 u102 102) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7115 u85 85),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4350,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,(R (R Z5160 u84 84) u107 107),Z1049,Z1049⟩,⟨Z2202,Z6735,Z2202,Z2202⟩,⟨Z3452,(R Z7322 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z479,Z4632,Z479,Z479⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5305 u124 124),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2573,(R Z6835 u44 44),Z2573,Z2573⟩,⟨Z3670,Z7565,Z3670,Z3670⟩⟩,⟨⟨Z632,(R (R Z4905 u84 84) u90 90),Z632,Z632⟩,⟨(R u65 Z1703 65),(R (R Z5479 u107 107) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2744 u61 61),Z6941,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3873,Z7721,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z879,(R Z5069 u84 84),Z879,Z879⟩,⟨(R u7 Z1986 7),(R Z5756 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3317,Z7165,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z337 7),Z4408,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z5200 u90 90),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6758,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,Z7418,Z3517,Z3517⟩⟩,⟨⟨Z520,(R Z4715 u124 124),Z520,Z520⟩,⟨Z1386,(R (R Z5354 u90 90) u107 107),Z1386,Z1386⟩,⟨Z2625,Z6863,Z2625,Z2625⟩,⟨Z3733,(R Z7595 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4933,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1787,(R Z5537 u102 102),Z1787,Z1787⟩,⟨Z2838,(R Z6988 u44 44),Z2838,Z2838⟩,⟨(R Z3931 u102 102),(R Z7751 u28 28),(R Z3931 u102 102),(R Z3931 u102 102)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4248 u124 124),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z935,(R Z5096 u84 84),Z935,Z935⟩,⟨(R u71 Z2022 71),(R Z5807 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3355,(R Z7217 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4519 u102 102) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),Z5230,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2408 48),Z6782,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3569,Z7469,Z3569,Z3569⟩⟩,⟨⟨Z575,(R Z4773 u102 102),Z575,Z575⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5384 u90 90) u107 107),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2660,Z6884,Z2660,Z2660⟩,⟨Z3787,Z7626,Z3787,Z3787⟩⟩,⟨⟨(R u7 Z716 7),Z4967,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,(R Z5564 u124 124),Z1828,Z1828⟩,⟨(R u120 Z2914 120),(R Z7043 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z4032,(R (R Z7783 u31 31) u44 44),Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z269,(R Z4291 u90 90),Z269,Z269⟩,⟨Z974,(R Z5132 u84 84),Z974,Z974⟩,⟨(R u57 Z2097 57),(R Z6257 u31 31),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3413,Z7275,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z428 65),Z4568,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),Z5269,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2507,Z6811,Z2507,Z2507⟩,⟨Z3619,(R (R Z7508 u44 44) u85 85),Z3619,Z3619⟩⟩,⟨⟨Z591,Z4841,Z591,Z591⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z5446,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨Z2686,Z6910,Z2686,Z2686⟩,⟨Z3830,(R Z7676 u85 85),Z3830,Z3830⟩⟩,⟨⟨(R u32 Z770 32),(R Z5004 u102 102),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u98 Z1858 98),(R Z5675 u107 107),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u121 Z2956 121),(R Z7072 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4086 u107 107),Z7826,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32674 ok32674)
