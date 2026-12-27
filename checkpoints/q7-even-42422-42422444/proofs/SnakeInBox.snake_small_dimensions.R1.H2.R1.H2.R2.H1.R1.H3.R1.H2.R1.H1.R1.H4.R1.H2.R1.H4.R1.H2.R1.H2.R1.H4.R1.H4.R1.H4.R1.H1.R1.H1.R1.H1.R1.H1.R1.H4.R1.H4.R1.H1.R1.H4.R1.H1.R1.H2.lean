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
private def s28969 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960491499572) (lf 90117) (lf 90117)) (node (lf 725166411895472272) (lf 8486340038001930223660) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15772377291) (lf 972888579313844232) (lf 15772377291) (lf 15772377291)) (node (lf 1693419988264583272) (lf 118759605190694) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95118293082253) (lf 125352379449355) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940892388331913224) (lf 126451891093556) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12618104422856248672278) (lf 8191147079233580695564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260711) (lf 909835988728627270) (lf 3260711) (lf 3260711))) (node (node (lf 14161240211) (lf 85765396955164) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 116556286312532) (lf 1499191) (lf 1499191)) (node (lf 13134604257418583777378) (lf 8560289130689348747284) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3490135)) (node (node (lf 7969822190145161576584) (lf 94561490010152) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1646787) (lf 972859992011096072) (lf 1646787) (lf 1646787)) (node (lf 13355938164155175485482) (lf 972868789714862112) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 9060401163))) (node (node (node (lf 1335435) (lf 1026920777309929483) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 981879282807259180) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 666609713483513868) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 8191291208715307974694) (lf 3318163) (lf 3318163))) (node (node (lf 1302667) (lf 8412417942723020161048) (lf 1302667) (lf 1302667)) (node (lf 59926403915789) (lf 100063611895862) (lf 59926403915789) (lf 59926403915789)) (node (lf 122610245001371) (lf 1044953870201847820) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326257) (lf 118760544911430) (lf 3326257) (lf 3326257))) (node (node (lf 85772108734610) (lf 774704905868115996) (lf 85772108734610) (lf 85772108734610)) (node (lf 105015642841239) (lf 126451891093590) (lf 105015642841239) (lf 105015642841239)) (node (lf 56631493189671) (lf 8560036930209727168534) (lf 56631493189671) (lf 56631493189671)) (lf 3457381)) (node (node (lf 8043492070650799079562) (lf 1026920777309929512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98530627489893313900199942) (lf 7305631303900850290696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943823) (lf 972886381901168672) (lf 16040943823) (lf 16040943823)) (lf 954848891969896476))) (node (node (node (lf 581639) (lf 954873081225707592) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 1026920777309929524) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 693631311247785996) (lf 5436465225) (lf 5436465225)) (node (lf 3293453) (lf 909835981346619434) (lf 3293453) (lf 3293453))) (node (node (lf 3288473609) (lf 819738698689445912) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 954865383637680186) (lf 7449468971) (lf 7449468971)) (node (lf 14967062734) (lf 8560009907512451268628) (lf 14967062734) (lf 14967062734)) (node (lf 3408193) (lf 8781695123058330501190) (lf 3408193) (lf 3408193))) (node (node (lf 6715326495144419672198) (lf 8633895967397272535068) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 6124949611188743929864) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266394278) (lf 972891878788300822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342703)) (node (node (lf 87971467575444) (lf 109959216431144) (lf 87971467575444) (lf 87971467575444)) (node (lf 57729796874249) (lf 972868788104249352) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857454665904) (lf 891802890870800420) (lf 130857454665904) (lf 130857454665904)) (lf 116557292929064))) (node (node (node (lf 109960827576454) (lf 119855827861590) (lf 109960827576454) (lf 109960827576454)) (node (lf 1035923583015338118) (lf 1035944469373550644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 828753600296828940) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 7674737344151785357360) (lf 3293463) (lf 3293463))) (node (node (lf 1204243) (lf 8412616101106624823320) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1026930672914841672) (lf 1466419) (lf 1466419)) (node (lf 6913024067) (lf 8560081965106489327636) (lf 6913024067) (lf 6913024067)) (lf 3244363)) (node (node (lf 101715094462601) (lf 8634031075386093895708) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015844126878) (lf 828743704423596040) (lf 105015844126878) (lf 105015844126878)) (node (lf 13282128667113555558440) (lf 118759605092378) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3219847)) (node (node (lf 12819095707) (lf 900814488306352172) (lf 12819095707) (lf 12819095707)) (node (lf 15638012041) (lf 909828288926007304) (lf 15638012041) (lf 15638012041)) (node (lf 958565) (lf 972888581192892452) (lf 958565) (lf 958565)) (lf 837764092583575563)))) (node (node (node (node (lf 155659) (lf 5771788299) (lf 155659) (lf 155659)) (node (lf 88521290481808) (lf 900814489246040108) (lf 88521290481808) (lf 88521290481808)) (node (lf 1712331) (lf 8560226073697495678984) (lf 1712331) (lf 1712331)) (node (lf 7986864223) (lf 891817190964641830) (lf 7986864223) (lf 7986864223))) (node (node (lf 774704907479523466) (lf 126451891093515) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 58827831861283) (lf 7822320307239519846454) (lf 58827831861283) (lf 58827831861283)) (node (lf 14564360344) (lf 936849886958714892) (lf 14564360344) (lf 14564360344)) (node (lf 3457321) (lf 1044943977549987910) (lf 3457321) (lf 3457321))) (node (node (lf 29139004497941) (lf 85767678656540) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396180759362289686) (lf 8486529211176512684116) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 13134604257418583777316) (lf 828750302432985110) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3473755)) (node (node (lf 85231410240267290920763402) (lf 1053936877918584872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369674947) (lf 6125012661583527231496) (lf 15369674947) (lf 15369674947)) (node (lf 15772434634) (lf 1044923081459843104) (lf 15772434634) (lf 15772434634)) (lf 83571943833624))) (node (node (node (lf 1597603) (lf 900822189384204346) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 8412697176895033917484) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027448523) (lf 7305577262904345001996) (lf 14027448523) (lf 14027448523)) (node (lf 3547567) (lf 8560289140584953397286) (lf 3547567) (lf 3547567))) (node (node (lf 1433735) (lf 774702701744554008) (lf 1433735) (lf 1433735)) (node (lf 11068532859376786243596) (lf 8486529194683838267446) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 122060489179290) (lf 7305586274501646270484) (lf 122060489179290) (lf 122060489179290)) (node (lf 3473717) (lf 127557845893224) (lf 3473717) (lf 3473717))) (node (node (lf 30238247673875) (lf 85767678754844) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322647) (lf 1035947769116541018) (lf 135802505322647) (lf 135802505322647)) (node (lf 128108608643271) (lf 972874286601994262) (lf 128108608643271) (lf 128108608643271)) (lf 3457383)) (node (node (lf 18143888236557) (lf 954865381221548072) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 8191075019440519381000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411994831) (lf 972891879459389472) (lf 131407411994831) (lf 131407411994831)) (lf 1035913685262712860))) (node (node (node (lf 1630343) (lf 1035937874786959432) (lf 1630343) (lf 1630343)) (node (lf 30239724199971) (lf 1035930175722176564) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027448521) (lf 6125039685380314759180) (lf 14027448521) (lf 14027448521)) (node (lf 3244303) (lf 936859778536783914) (lf 3244303) (lf 3244303))) (node (node (lf 5436219409) (lf 981868287690702872) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 8412697184591615311930) (lf 16040468655) (lf 16040468655)) (node (lf 14966964382) (lf 8560027921910960783380) (lf 14966964382) (lf 14966964382)) (node (lf 3522881) (lf 8781695125257353756746) (lf 3522881) (lf 3522881))) (node (node (lf 819742003734659206) (lf 8633913981795782049820) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414162721943142426) (lf 855760904141242376) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076870067985174806694) (lf 1044953870872936470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424627)) (node (node (lf 1302559) (lf 1053958868151468072) (lf 1302559) (lf 1302559)) (node (lf 15638012103) (lf 104462731788296) (lf 15638012103) (lf 15638012103)) (node (lf 811091) (lf 7674638258362913259556) (lf 811091) (lf 811091)) (lf 125353386082344))) (node (node (node (lf 106507) (lf 9329115222) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 125351037157428) (lf 26940786663461) (lf 26940786663461)) (node (lf 981901281160872082) (lf 7674593209172499939340) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195163) (lf 7674755358550294872112) (lf 3195163) (lf 3195163))) (node (node (lf 5570207763) (lf 954846689658306584) (lf 5570207763) (lf 5570207763)) (node (lf 3691405347) (lf 8412697192288196706376) (lf 3691405347) (lf 3691405347)) (node (lf 15369789635) (lf 999900282278887444) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 119307817394325) (lf 1035913683047989276) (lf 119307817394325) (lf 119307817394325)) (node (lf 2621472) (lf 8191020976244990836744) (lf 2621472) (lf 2621472)) (node (lf 15638241481) (lf 8191246166121964421146) (lf 15638241481) (lf 15638241481)) (lf 3441021)) (node (node (lf 14966841503) (lf 1026915279751774252) (lf 14966841503) (lf 14966841503)) (node (lf 128107668906121) (lf 1044936277747367944) (lf 128107668906121) (lf 128107668906121)) (node (lf 991351) (lf 1071975469576732708) (lf 991351) (lf 991351)) (lf 1026915279751708679)))) (node (node (node (node (lf 548883) (lf 125351036878859) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 8633977040986658373676) (lf 2885984291) (lf 2885984291)) (node (lf 13960298636) (lf 8560289124092278980616) (lf 13960298636) (lf 13960298636)) (node (lf 25636487262) (lf 7674737338654227218470) (lf 25636487262) (lf 25636487262))) (node (node (lf 647199) (lf 702645107438092312) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 8633977046484216512566) (lf 1417261) (lf 1417261)) (node (lf 1794139) (lf 7674737324360576057356) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 1044946176573243466) (lf 3260715) (lf 3260715))) (node (node (lf 46731190509573) (lf 85769960357916) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717107957911) (lf 1035944470581657684) (lf 101717107957911) (lf 101717107957911)) (node (lf 127558718603428) (lf 8191075027137100775446) (lf 127558718603428) (lf 127558718603428)) (lf 3375457)) (node (node (lf 120407194837147) (lf 116553870114856) (lf 120407194837147) (lf 120407194837147)) (node (lf 1876181) (lf 7305604282303086018568) (lf 1876181) (lf 1876181)) (node (lf 1957999) (lf 972874287273082912) (lf 1957999) (lf 1957999)) (lf 1035911484024225803))) (node (node (node (lf 2483101701) (lf 981886979388424203) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 8486529189186280128556) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 8191020978444014092300) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 118759067353130) (lf 3227913) (lf 3227913))) (node (node (lf 1695919) (lf 954846689523728408) (lf 1695919) (lf 1695919)) (node (lf 11812577420) (lf 1053942376416755766) (lf 11812577420) (lf 11812577420)) (node (lf 6376087639) (lf 855768601528057876) (lf 6376087639) (lf 6376087639)) (node (lf 3424567) (lf 8781560015069509140550) (lf 3424567) (lf 3424567))) (node (node (lf 47830836371475) (lf 1053928081825628188) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 1053968764695822438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108608413863) (lf 1044936278686892054) (lf 128108608413863) (lf 128108608413863)) (lf 3359083)) (node (node (lf 1279039888305635340) (lf 1053944574500093992) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8486430125394151096454) (lf 855774098280972296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927409) (lf 8560289137286418513952) (lf 16040927409) (lf 16040927409)) (lf 85771236081692))) (node (node (node (lf 40134926082057) (lf 116557292945492) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 981894675969933364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 7305631306099873546252) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 1071978764487606314) (lf 3178773) (lf 3178773))) (node (node (lf 14026940557) (lf 7379517368183718068248) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 1026922977675739194) (lf 1450033) (lf 1450033)) (node (lf 23623090208) (lf 7674593213570546450452) (lf 23623090208) (lf 23623090208)) (node (lf 3211591) (lf 1044957173837004894) (lf 3211591) (lf 3211591))) (node (node (lf 18143619768329) (lf 8043681221830785957916) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752216218) (lf 972854494452875272) (lf 12752216218) (lf 12752216218)) (node (lf 57731273498665) (lf 7305631313796454940698) (lf 57731273498665) (lf 57731273498665)) (lf 3375481)) (node (node (lf 2080595991) (lf 8053768232) (lf 2080595991) (lf 2080595991)) (node (lf 128107668906183) (lf 828759097586614280) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023651) (lf 936849888569327652) (lf 2023651) (lf 2023651)) (lf 126453166161960))) (node (node (node (lf 1155211) (lf 1035947767908483083) (lf 1155211) (lf 1155211)) (node (lf 57727649128487) (lf 1026940568519524404) (lf 57727649128487) (lf 57727649128487)) (node (lf 186924762046484) (lf 891789696731267084) (lf 186924762046484) (lf 186924762046484)) (node (lf 3391773) (lf 1044953872617766960) (lf 3391773) (lf 3391773))) (node (node (lf 10134659219) (lf 8634031073187070640152) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 8634103157169387765832) (lf 12550824099) (lf 12550824099)) (node (lf 15504007331) (lf 972886381095862292) (lf 15504007331) (lf 15504007331)) (lf 3375445)) (node (node (lf 101715631349897) (lf 8486484144393913319452) (lf 101715631349897) (lf 101715631349897)) (node (lf 11880144581317376917571) (lf 5903633718300100444168) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 61030211084331) (lf 738678302637850656) (lf 61030211084331) (lf 61030211084331)) (lf 3359103)) (node (node (lf 270367) (lf 8412535047308448284716) (lf 270367) (lf 270367)) (node (lf 12175328513094792527882) (lf 118760007598088) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974951) (lf 104464745054246) (lf 974951) (lf 974951)) (lf 1035922481624170540)))) (node (node (node (node (lf 1204359) (lf 8053489675) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 8412670155297269645356) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 5682263784414951669772) (lf 6376005711) (lf 6376005711)) (node (lf 3219847) (lf 7674755353052736733222) (lf 3219847) (lf 3219847))) (node (node (lf 1187975) (lf 7379400274593406222360) (lf 1187975) (lf 1187975)) (node (lf 59926403964965) (lf 8634031089679745056822) (lf 59926403964965) (lf 59926403964965)) (node (lf 1558297154224275482) (lf 8781541968785162420236) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457325) (lf 127557845844072) (lf 3457325) (lf 3457325))) (node (node (lf 83418980840614172431630340) (lf 774704903586414620) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 119854821228630) (lf 101717107859607) (lf 101717107859607)) (node (lf 61029942616103) (lf 855775198732140566) (lf 61029942616103) (lf 61029942616103)) (lf 3514795)) (node (node (lf 102815008776339) (lf 128649974415400) (lf 102815008776339) (lf 102815008776339)) (node (lf 56629748359235) (lf 6125039683181291503624) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449927759) (lf 936849888300892192) (lf 7449927759) (lf 7449927759)) (lf 85770967089180))) (node (node (node (lf 1105927) (lf 1053944574500093963) (lf 1105927) (lf 1105927)) (node (lf 125355869642914) (lf 1053936878858616876) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714439) (lf 7305586270103599759372) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 14497021994) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 83570937102360) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 954865381355978810) (lf 3288719403) (lf 3288719403)) (node (lf 778319) (lf 7305631310497920057364) (lf 778319) (lf 778319)) (node (lf 3440955) (lf 1044953874094161990) (lf 3440955) (lf 3440955))) (node (node (lf 84023517546408279848181766) (lf 819740899860201500) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515702) (lf 101166210785318) (lf 1515702) (lf 1515702)) (node (lf 135805726941351) (lf 972886381230080022) (lf 135805726941351) (lf 135805726941351)) (lf 3162479)) (node (node (lf 88521223397517) (lf 981894675969933352) (lf 88521223397517) (lf 88521223397517)) (node (lf 1646665) (lf 8781388844198808289288) (lf 1646665) (lf 1646665)) (node (lf 1908945) (lf 7674593222366639472676) (lf 1908945) (lf 1908945)) (lf 9328558120))) (node (node (node (lf 79791760605869319544422404) (lf 1035944469373550603) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100617059360931) (lf 109959216431156) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107619411) (lf 738667307521572876) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 118759605272624) (lf 3162391) (lf 3162391))) (node (node (lf 11879587985) (lf 837753099346460696) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 8486457146985404858440) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1859683) (lf 1044916484390076436) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 119307280507029) (lf 954848888681562140) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911309471) (lf 5682263782215928414216) (lf 105015911309471) (lf 105015911309471)) (node (lf 66527500738633) (lf 7305658335394219212826) (lf 66527500738633) (lf 66527500738633)) (lf 3473785)) (node (node (lf 10805829783) (lf 125352379449384) (lf 10805829783) (lf 10805829783)) (node (lf 15638077641) (lf 972874285662470152) (lf 15638077641) (lf 15638077641)) (node (lf 1859763) (lf 7674737337554715590692) (lf 1859763) (lf 1859763)) (lf 9329115176))) (node (node (node (lf 80999653353768227677749252) (lf 119856096542810) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 1035953265466703924) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834326425623) (lf 999876089398771724) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195173) (lf 14497071288) (lf 3195173) (lf 3195173))) (node (node (lf 10403111059) (lf 981868289704280088) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703204) (lf 981901273039814740) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 59930430972003) (lf 972891878654083092) (lf 59930430972003) (lf 59930430972003)) (lf 3539285)) (node (node (lf 6789122479188201341064) (lf 8634103132980131954716) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1859779) (lf 855766401699463176) (lf 1859779) (lf 1859779)) (node (lf 61030076604459) (lf 6494001599448057430048) (lf 61030076604459) (lf 61030076604459)) (lf 3506559)) (node (node (lf 270361) (lf 7379535393577343860780) (lf 270361) (lf 270361)) (node (lf 14698537163) (lf 972886380290555912) (lf 14698537163) (lf 14698537163)) (node (lf 7986798647) (lf 104465954029606) (lf 7986798647) (lf 7986798647)) (lf 100064618266676))))) (node (node (node (node (node (lf 155653) (lf 116557292929076) (lf 155653) (lf 155653)) (node (lf 725166411895472272) (lf 8633913990591875072044) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129207314800843) (lf 8191264170624869285896) (lf 129207314800843) (lf 129207314800843)) (node (lf 1693419988264583272) (lf 999900283486847014) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537279629) (lf 125353654681700) (lf 10537279629) (lf 10537279629)) (node (lf 58827831877675) (lf 128650914381876) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307448473) (lf 8560081960708442816524) (lf 119311307448473) (lf 119311307448473)) (node (lf 3309863) (lf 936857586492899398) (lf 3309863) (lf 3309863))) (node (node (lf 7748434236364146507923) (lf 837755296490520604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 8412697198885266473044) (lf 30239992635415) (lf 30239992635415)) (node (lf 107598678076773038304280612) (lf 8781650059574266019860) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359067)) (node (node (lf 7969822190145161560200) (lf 819749693805658152) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15369576643) (lf 8191029983444245594120) (lf 15369576643) (lf 15369576643)) (node (lf 130857656139978) (lf 8560036935707285307424) (lf 130857656139978) (lf 130857656139978)) (lf 9060679691))) (node (node (node (lf 1597579) (lf 100063611633675) (lf 1597579) (lf 1597579)) (node (lf 1017911383462019235) (lf 1026915279752052780) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 6375989319) (lf 6493920523659648335884) (lf 6375989319) (lf 6375989319)) (node (lf 3350935) (lf 8560226090190170095654) (lf 3350935) (lf 3350935))) (node (node (lf 1433739) (lf 8486204919017992585240) (lf 1433739) (lf 1433739)) (node (lf 11068262641749675245580) (lf 8412697182392592056374) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120410684874907) (lf 8560289126291302236172) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375413) (lf 999907981678854214) (lf 3375413) (lf 3375413))) (node (node (lf 116558434312338) (lf 819740897712701468) (lf 116558434312338) (lf 116558434312338)) (node (lf 100617327796375) (lf 128650914381910) (lf 100617327796375) (lf 100617327796375)) (node (lf 61029808136231) (lf 909809593067323414) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)) (node (node (lf 8043618172539877081226) (lf 1035927976698888232) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98531217785703672605851654) (lf 7453205256490795139080) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 8191246169420499304480) (lf 16040943791) (lf 16040943791)) (lf 85770967367708))) (node (node (node (lf 1122439) (lf 109960223178824) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 1053942375476805684) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436416017) (lf 855768600991186956) (lf 5436416017) (lf 5436416017)) (node (lf 3326221) (lf 936857579513495594) (lf 3326221) (lf 3326221))) (node (node (lf 5435957257) (lf 900803493190074392) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 981886979388653626) (lf 7449468967) (lf 7449468967)) (node (lf 122610177917086) (lf 8781370836397368541204) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440961) (lf 8560226109981379395658) (lf 3440961) (lf 3440961))) (node (node (lf 711652314142883974) (lf 7379535384781250838556) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 172627285393450) (lf 630578717441228808) (lf 172627285393450) (lf 172627285393450)) (node (lf 8781695141208057757862) (lf 8191291199919214952470) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3482023)) (node (node (lf 87971467575436) (lf 981901273039798312) (lf 87971467575436) (lf 87971467575436)) (node (lf 1477237857751474246) (lf 8191102041038283653128) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 974947) (lf 909817289648717860) (lf 974947) (lf 974947)) (lf 116553870016523))) (node (node (node (lf 109961364447366) (lf 126450683002891) (lf 109961364447366) (lf 109961364447366)) (node (lf 1035927981061849222) (lf 1053958868151468084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916691) (lf 855775198061051916) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 972886382974910512) (lf 3326231) (lf 3326231))) (node (node (lf 1543675923) (lf 8486403077401597247512) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1035937872303800392) (lf 3691421747) (lf 3691421747)) (node (lf 7181459523) (lf 891813891221798932) (lf 7181459523) (lf 7181459523)) (lf 3260747)) (node (node (lf 119307280507017) (lf 954848890963263516) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015575691422) (lf 7453151213295266594824) (lf 105015575691422) (lf 105015575691422)) (node (lf 13282196222757367775272) (lf 118760007745562) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3375485)) (node (node (lf 14966579355) (lf 954857684640104492) (lf 14966579355) (lf 14966579355)) (node (lf 128107668971721) (lf 936849886690279432) (lf 128107668971721) (lf 128107668971721)) (node (lf 958549) (lf 972891879727824932) (lf 958549) (lf 958549)) (lf 900814492534374444)))) (node (node (node (node (lf 286731) (lf 119852807651339) (lf 286731) (lf 286731)) (node (lf 88521156264080) (lf 8043681230626878980140) (lf 88521156264080) (lf 88521156264080)) (node (lf 14027415693) (lf 999917873659625480) (lf 14027415693) (lf 14027415693)) (node (lf 210014640652382) (lf 909831589474156582) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 253969) (lf 126453166309478) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 900819986804178998) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311240331416) (lf 118759604977676) (lf 119311240331416) (lf 119311240331416)) (node (lf 3162411) (lf 1071965575314260038) (lf 3162411) (lf 3162411))) (node (node (lf 46731190542357) (lf 1026906483658653724) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512780695877238806) (lf 8634103163766457532500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15638241507) (lf 7305631311597431685142) (lf 15638241507) (lf 15638241507)) (lf 3490139)) (node (node (lf 85232590831888008332066826) (lf 94566053412904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1745097) (lf 693629112224530440) (lf 1745097) (lf 1745097)) (node (lf 7315742821) (lf 828759099197227040) (lf 7315742821) (lf 7315742821)) (lf 900803497418096664))) (node (node (node (lf 873787397950750854) (lf 954865381221548043) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 29140078370853) (lf 8486484153190006341676) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448519) (lf 7453151215494289850380) (lf 14027448519) (lf 14027448519)) (node (lf 3383707) (lf 8781650069469870669862) (lf 3383707) (lf 3383707))) (node (node (lf 1695879) (lf 83566373699608) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 8634103147273783115830) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410617757850) (lf 7674521155976508391444) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522869) (lf 1071978769856446558) (lf 3522869) (lf 3522869))) (node (node (lf 30238650343447) (lf 981870486713958428) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 1053962167626055770) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 131407277777095) (lf 891813891356016662) (lf 131407277777095) (lf 131407277777095)) (lf 3228009)) (node (node (lf 15944730714125) (lf 102260353220648) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 8560009900915381501960) (lf 127007486189767) (lf 127007486189767)) (node (lf 1076488969238724782) (lf 8560226086891635212320) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1035913683047514123))) (node (node (node (lf 1122313) (lf 1053952273028038728) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 102262634922036) (lf 56628540137507) (lf 56628540137507)) (node (lf 1712329) (lf 720652909012058124) (lf 1712329) (lf 1712329)) (node (lf 3260687) (lf 1044946171204288554) (lf 3260687) (lf 3260687))) (node (node (lf 9731940489) (lf 1026904284635496472) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 981886981401952314) (lf 12819226791) (lf 12819226791)) (node (lf 122610177917086) (lf 6494001592850987663380) (lf 122610177917086) (lf 122610177917086)) (node (lf 3547567) (lf 999917878491463760) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 837755300651417628) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 7305541231908302716936) (lf 105015911276699) (lf 105015911276699)) (node (lf 1908841) (lf 1071975468637208598) (lf 1908841) (lf 1908841)) (lf 3473779)) (node (node (lf 2214846491) (lf 116556286296104) (lf 2214846491) (lf 2214846491)) (node (lf 13490512009) (lf 909801896485928968) (lf 13490512009) (lf 13490512009)) (node (lf 811059) (lf 972874287541518372) (lf 811059) (lf 811059)) (lf 125351036780555))) (node (node (node (lf 221195) (lf 1026940570868416602) (lf 221195) (lf 221195)) (node (lf 22542605918217) (lf 126450683002932) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 8560036924712169029644) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 972891880533131312) (lf 3244315) (lf 3244315))) (node (node (lf 1812127763) (lf 8043735262827291246616) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 8634058121173113978952) (lf 12550856883) (lf 12550856883)) (node (lf 15369789603) (lf 1044936278552674324) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 101715094446217) (lf 1053928081825906716) (lf 101715094446217) (lf 101715094446217)) (node (lf 21475229728) (lf 8559955857719852957704) (lf 21475229728) (lf 21475229728)) (node (lf 128108541542600) (lf 8560181047596826542106) (lf 128108541542600) (lf 128108541542600)) (lf 3473789)) (node (node (lf 8191210140627843104918) (lf 1035922479140732972) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 1071957875511640072) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 8560289139485441769508) (lf 8121147495) (lf 8121147495)) (lf 1026915282100977708)))) (node (node (node (node (lf 548899) (lf 125353654517812) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 900814491527741484) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 8781650052977196253192) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 972886382303821862) (lf 3162371) (lf 3162371))) (node (node (lf 647215) (lf 6346382606463792283672) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 900819989085880374) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232909905947) (lf 972886380558991372) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309867) (lf 118761215950928) (lf 3309867) (lf 3309867))) (node (node (lf 46732801187861) (lf 774704901304713244) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 1053958869091172436) (lf 105015777091751) (lf 105015777091751)) (node (lf 1892455) (lf 8560009908611962896406) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 102814874558611) (lf 119852807651368) (lf 102814874558611) (lf 102814874558611)) (node (lf 125358554284226) (lf 972862191034384392) (lf 125358554284226) (lf 125358554284226)) (node (lf 7449960551) (lf 8560081971703559094304) (lf 7449960551) (lf 7449960551)) (lf 83571944390680))) (node (node (node (lf 1409392645) (lf 1026922976333217803) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 8634103141776224976940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966972619) (lf 8559955859918876213260) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 12752191530) (lf 3260681) (lf 3260681))) (node (node (lf 7600842271574581133446) (lf 83568655400984) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11611177100) (lf 900822185827434554) (lf 11611177100) (lf 11611177100)) (node (lf 778331) (lf 720657307058569236) (lf 778331) (lf 778331)) (node (lf 3522871) (lf 972891882009526342) (lf 3522871) (lf 3522871))) (node (node (lf 47832447049751) (lf 85769960456220) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 666609718516678668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 131407143526567) (lf 118760007712790) (lf 131407143526567) (lf 131407143526567)) (lf 3391851)) (node (node (lf 1279038238836817932) (lf 102262634922024) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1035937878814244998) (lf 7305649318299359805448) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958097) (lf 8781650066171335786528) (lf 1958097) (lf 1958097)) (lf 94567328481320))) (node (node (node (lf 79790579942186610048679940) (lf 981901273039798283) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 1026930672914726964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839167571) (lf 7453205258689818394636) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 104465954111536) (lf 3195157) (lf 3195157))) (node (node (lf 10805715081) (lf 8412535036313332006936) (lf 10805715081) (lf 10805715081)) (node (lf 3288719401) (lf 1035930176930496570) (lf 3288719401) (lf 3288719401)) (node (lf 193520355377184) (lf 8191102047635353419796) (lf 193520355377184) (lf 193520355377184)) (node (lf 3227975) (lf 1071978771601277022) (lf 3227975) (lf 3227975))) (node (node (lf 18143619751945) (lf 8412616103305648078876) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550815898) (lf 8190984947447971807240) (lf 12550815898) (lf 12550815898)) (node (lf 66527500755017) (lf 972867689800564762) (lf 66527500755017) (lf 66527500755017)) (lf 3408249)) (node (node (lf 6375596059) (lf 1053962166686400552) (lf 6375596059) (lf 6375596059)) (node (lf 119310502125705) (lf 855780695350837256) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023635) (lf 118759605174308) (lf 2023635) (lf 2023635)) (lf 128652189450280))) (node (node (node (lf 1269899) (lf 1053962166686400523) (lf 1269899) (lf 1269899)) (node (lf 57727112241161) (lf 1035947767908483124) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564368595) (lf 909804095509184524) (lf 14564368595) (lf 14564368595)) (node (lf 3440925) (lf 108864403341382) (lf 3440925) (lf 3440925))) (node (node (lf 10403094675) (lf 954846691940007960) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1026930674257133640) (lf 12550824083) (lf 12550824083)) (node (lf 15772442819) (lf 8191246162823429537812) (lf 15772442819) (lf 15772442819)) (lf 3391829)) (node (node (lf 119307817394313) (lf 8634058096983858167836) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630403) (lf 6124994647185017716744) (lf 1630403) (lf 1630403)) (node (lf 59930565173323) (lf 6493992592248802672672) (lf 59930565173323) (lf 59930565173323)) (lf 3383707)) (node (node (lf 2214830105) (lf 8486322023603420708908) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519692063694858) (lf 999903580008464392) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974935) (lf 828759099599880230) (lf 974935) (lf 974935)) (lf 1053936880133685292)))) (node (node (node (node (lf 1335431) (lf 9329115188) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 8486457131592242069548) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 5903624713299868942348) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 8560199068592405823526) (lf 3227907) (lf 3227907))) (node (node (lf 1302673) (lf 7822122132363240767512) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 981884780365398070) (lf 26941055082509) (lf 26941055082509)) (node (lf 1558297154224209946) (lf 8191291194421656813580) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178801) (lf 130856380727406) (lf 3178801) (lf 3178801))) (node (node (lf 86321931657363) (lf 8412490002516081475612) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 1035953265466703958) (lf 135802102669479) (lf 135802102669479)) (node (lf 57731273252903) (lf 7305658333195195957270) (lf 57731273252903) (lf 57731273252903)) (lf 3539297)) (node (node (lf 120409073901723) (lf 8053489704) (lf 120409073901723) (lf 120409073901723)) (node (lf 47834058006599) (lf 720650709988802568) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927727) (lf 118759605141536) (lf 7449927727) (lf 7449927727)) (lf 85765396856843))) (node (node (node (lf 73735) (lf 102263642062906) (lf 73735) (lf 73735)) (node (lf 15302172834) (lf 900819985864507444) (lf 15302172834) (lf 15302172834)) (node (lf 16040845519) (lf 7674521151578461880332) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 127555697705002) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 774702702281457688) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 8043735281518988918842) (lf 3288719399) (lf 3288719399)) (node (lf 778271) (lf 7674566191972782178324) (lf 778271) (lf 778271)) (node (lf 3522875) (lf 1071975471858434118) (lf 3522875) (lf 3522875))) (node (node (lf 84023517546408279781031942) (lf 8043600157037493141532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416630936) (lf 5460866824533992112136) (lf 12416630936) (lf 12416630936)) (node (lf 131407143297191) (lf 8191246163922941165590) (lf 131407143297191) (lf 131407143297191)) (lf 3244399)) (node (node (lf 86322065875085) (lf 1026930672914726952) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874311) (lf 828753600028393480) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908913) (lf 972868789983297572) (lf 1908913) (lf 1908913)) (lf 102258474024971))) (node (node (node (lf 79791760605869320014209030) (lf 1053958870097805396) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127005875298467) (lf 116554004594740) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151171) (lf 6493992581253686394892) (lf 5839151171) (lf 5839151171)) (node (lf 3211543) (lf 999900284157935664) (lf 3211543) (lf 3211543))) (node (node (lf 14027071633) (lf 8412553050711841521688) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 8634031099575349706824) (lf 11879702701) (lf 11879702701)) (node (lf 6913040483) (lf 828759098391920660) (lf 6913040483) (lf 6913040483)) (lf 3490121)) (node (node (lf 88520954929289) (lf 8043735265026314502172) (lf 88520954929289) (lf 88520954929289)) (node (lf 860289795624386718) (lf 5903624711100845686792) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66527500738601) (lf 909811792090578970) (lf 66527500738601) (lf 66527500738601)) (lf 3506553)) (node (node (lf 12819112095) (lf 126451891093544) (lf 12819112095) (lf 12819112095)) (node (lf 14027399305) (lf 8191147077034557440008) (lf 14027399305) (lf 14027399305)) (node (lf 1728691) (lf 972886382169604132) (lf 1728691) (lf 1728691)) (lf 94561490010119))) (node (node (node (lf 9887580933094851559428) (lf 1035953267681312868) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 57727649128457) (lf 1053967664244621364) (lf 57727649128457) (lf 57727649128457)) (node (lf 52232641372183) (lf 1044912086343565324) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227941) (lf 122058542874718) (lf 3227941) (lf 3227941))) (node (node (lf 12013723795) (lf 8634103130781108699160) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703188) (lf 1026937269984608340) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 57731139264549) (lf 8560226080294565445652) (lf 57731139264549) (lf 57731139264549)) (lf 3359063)) (node (node (lf 7969714099905612644488) (lf 1026906485001322524) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13624729795) (lf 7305586267904576503816) (lf 13624729795) (lf 13624729795)) (node (lf 58830516477995) (lf 828753601639006240) (lf 58830516477995) (lf 58830516477995)) (lf 3539327)) (node (node (lf 270353) (lf 7822257251347178405932) (lf 270353) (lf 270353)) (node (lf 15772278987) (lf 8191246156226359771144) (lf 15772278987) (lf 15772278987)) (node (lf 7986667575) (lf 891813892429758502) (lf 7986667575) (lf 7986667575)) (lf 102258474123275))))) (node (node (node (node (node (lf 286725) (lf 116553870114827) (lf 286725) (lf 286725)) (node (lf 88521290514584) (lf 837764096744439852) (lf 88521290514584) (lf 88521290514584)) (node (lf 129207314768067) (lf 972891877848776712) (lf 129207314768067) (lf 129207314768067)) (node (lf 206716307161204) (lf 1044936279760633894) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11611021453) (lf 1053968763756265483) (lf 11611021453) (lf 11611021453)) (node (lf 58827026554915) (lf 8486340043499488362550) (lf 58827026554915) (lf 58827026554915)) (node (lf 14564360392) (lf 104465953816588) (lf 14564360392) (lf 14564360392)) (node (lf 3326247) (lf 118760544862278) (lf 3326247) (lf 3326247))) (node (node (lf 1220629) (lf 900805692213231644) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 8634058127770183745620) (lf 65424633159703) (lf 65424633159703)) (node (lf 13134604255219359170596) (lf 8781695095570539806740) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3391835)) (node (node (lf 1269787) (lf 900814488306286632) (lf 1269787) (lf 1269787)) (node (lf 1745091) (lf 8559964864919107715080) (lf 1745091) (lf 1745091)) (node (lf 15973834978) (lf 891800691847544864) (lf 15973834978) (lf 15973834978)) (lf 702645113813434392))) (node (node (node (lf 1335443) (lf 100064887242806) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1053936877918928940) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 828743704692031500) (lf 7449731143) (lf 7449731143)) (node (lf 3449251) (lf 999917875672891430) (lf 3449251) (lf 3449251))) (node (node (lf 1695883) (lf 8633778871607937433624) (lf 1695883) (lf 1695883)) (node (lf 11068532859376786292772) (lf 8486484158687564480566) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122060489244874) (lf 6124994653782087483412) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391797) (lf 999910180702109770) (lf 3391797) (lf 3391797))) (node (node (lf 116558702747794) (lf 900805692213329948) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642742935) (lf 8634103167064992415834) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427854647335) (lf 7305703369191469744150) (lf 65427854647335) (lf 65427854647335)) (lf 3359079)) (node (node (lf 1286173) (lf 100063611633704) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 7674566185375712411656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 8560181050895361425440) (lf 16040911055) (lf 16040911055)) (lf 981870486713761803))) (node (node (node (lf 1237127) (lf 981894678989979720) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 100063611633716) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513254010252492816) (lf 7305604284502109274124) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3162383) (lf 118760543928362) (lf 3162383) (lf 3162383))) (node (node (lf 3288604689) (lf 954846689523826712) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 1026922976333447226) (lf 11879702695) (lf 11879702695)) (node (lf 14967062686) (lf 828752501322055700) (lf 14967062686) (lf 14967062686)) (node (lf 3473729) (lf 999917878088810570) (lf 3473729) (lf 3473729))) (node (node (lf 819738705199775878) (lf 837755298369716252) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 172627285393434) (lf 6493884492663606050824) (lf 172627285393434) (lf 172627285393434)) (node (lf 9076843046387410583718) (lf 8560226081394077073430) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359091)) (node (node (lf 86321998758028) (lf 1026937269984591912) (lf 86321998758028) (lf 86321998758028)) (node (lf 14027399367) (lf 8781397851398063046664) (lf 14027399367) (lf 14027399367)) (node (lf 974931) (lf 118758261997604) (lf 974931) (lf 974931)) (lf 9060401192))) (node (node (node (lf 900803498022609030) (lf 9060679766) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1035927981531652230) (lf 116556286296116) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698569923) (lf 7305658327697637818380) (lf 14698569923) (lf 14698569923)) (node (lf 3490073) (lf 8191246178216592326704) (lf 3490073) (lf 3490073))) (node (node (lf 1812111379) (lf 8633977029991542095896) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1053952271081717832) (lf 3959857203) (lf 3959857203)) (node (lf 15504023779) (lf 936849887495585812) (lf 15504023779) (lf 15504023779)) (lf 3293515)) (node (node (lf 119309428007063) (lf 981870486714236956) (lf 119309428007063) (lf 119309428007063)) (node (lf 860289795624386718) (lf 7674512142180183867400) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15638257893) (lf 7453376403172240179226) (lf 15638257893) (lf 15638257893)) (lf 3391869)) (node (node (lf 12819095703) (lf 94563771777068) (lf 12819095703) (lf 12819095703)) (node (lf 119311039013001) (lf 118759604944904) (lf 119311039013001) (lf 119311039013001)) (node (lf 958517) (lf 8560226089090658467876) (lf 958517) (lf 958517)) (lf 954857684640038923)))) (node (node (node (node (lf 548875) (lf 125351036878855) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 8412616112101741101100) (lf 1335331) (lf 1335331)) (node (lf 1663117) (lf 1044953869933412360) (lf 1663117) (lf 1663117)) (node (lf 25636552814) (lf 999903582021730342) (lf 25636552814) (lf 25636552814))) (node (node (lf 385041) (lf 128650914381835) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 8043681236124437119030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564262040) (lf 1044936278015803404) (lf 14564262040) (lf 14564262040)) (node (lf 3195179) (lf 936859785516154954) (lf 3195179) (lf 3195179))) (node (node (lf 46732801155093) (lf 1035913683047612444) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091763) (lf 1026937271326900308) (lf 105015777091763) (lf 105015777091763)) (node (lf 15369789605) (lf 7674566193072293806102) (lf 15369789605) (lf 15369789605)) (lf 3539291)) (node (node (lf 87421711769747) (lf 100059182432296) (lf 87421711769747) (lf 87421711769747)) (node (lf 1876169) (lf 828747002958528520) (lf 1876169) (lf 1876169)) (node (lf 7315742765) (lf 7305703374689027883040) (lf 7315742765) (lf 7315742765)) (lf 954846692946640920))) (node (node (node (lf 872488965) (lf 954865384912748602) (lf 872488965) (lf 872488965)) (node (lf 55528357437477) (lf 8634058105779951190060) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966989007) (lf 7674512144379207122956) (lf 14966989007) (lf 14966989007)) (node (lf 3178761) (lf 8781695105466144456742) (lf 3178761) (lf 3178761))) (node (node (lf 1433759) (lf 819738698689347608) (lf 1433759) (lf 1433759)) (node (lf 11812577444) (lf 1026920778652483638) (lf 11812577444) (lf 11812577444)) (node (lf 999919527894007962) (lf 972859992816402452) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3359031) (lf 972888583474593862) (lf 3359031) (lf 3359031))) (node (node (lf 47830836387863) (lf 1026906483658752028) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 1035953266674679908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131407277777063) (lf 936849887629803542) (lf 131407277777063) (lf 131407277777063)) (lf 3309929)) (node (node (lf 18143888187405) (lf 1026922976333217832) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486173379) (lf 8781370829800298774536) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958121) (lf 999917875270238240) (lf 1958121) (lf 1958121)) (lf 85770967646236))) (node (node (node (lf 40133852209157) (lf 109960223457352) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540203047) (lf 954873077803057204) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712273) (lf 6493974566855176880140) (lf 1712273) (lf 1712273)) (node (lf 3293455) (lf 127557845188650) (lf 3293455) (lf 3293455))) (node (node (lf 10805715085) (lf 1035911484024455192) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 8486529196882861523002) (lf 16040452263) (lf 16040452263)) (node (lf 6376005665) (lf 828753600833699860) (lf 6376005665) (lf 6376005665)) (node (lf 3457347) (lf 1044953874765250640) (lf 3457347) (lf 3457347))) (node (node (lf 18143619768341) (lf 7822320292945868685340) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752216242) (lf 7453115184498247565320) (lf 12752216242) (lf 12752216242)) (node (lf 66527500755045) (lf 8781695096670051434518) (lf 66527500755045) (lf 66527500755045)) (lf 3506547)) (node (node (lf 2214846487) (lf 125351037157416) (lf 2214846487) (lf 2214846487)) (node (lf 119311039013063) (lf 936823494652805128) (lf 119311039013063) (lf 119311039013063)) (node (lf 679987) (lf 104465954013220) (lf 679987) (lf 679987)) (lf 125353654517800))) (node (node (node (lf 352267) (lf 1026940568519524363) (lf 352267) (lf 352267)) (node (lf 57727112241189) (lf 128649974693940) (lf 57727112241189) (lf 57727112241189)) (node (lf 186924762046546) (lf 101164465340428) (lf 186924762046546) (lf 186924762046546)) (node (lf 3277083) (lf 8560226095687728234544) (lf 3277083) (lf 3277083))) (node (node (lf 3422740499) (lf 8412670144302153367576) (lf 3422740499) (lf 3422740499)) (node (lf 12282388643) (lf 981894677983346760) (lf 12282388643) (lf 12282388643)) (node (lf 15772475619) (lf 936853186030469140) (lf 15772475619) (lf 15772475619)) (lf 3244369)) (node (node (lf 119307280490633) (lf 85769960734748) (lf 119307280490633) (lf 119307280490633)) (node (lf 21475229728) (lf 8781316786604770230280) (lf 21475229728) (lf 21475229728)) (node (lf 1925227) (lf 999917874867585050) (lf 1925227) (lf 1925227)) (lf 3506557)) (node (node (lf 1318945) (lf 1053936877918650412) (lf 1318945) (lf 1318945)) (node (lf 58829174300739) (lf 891817188951375880) (lf 58829174300739) (lf 58829174300739)) (node (lf 8121147479) (lf 8781695104366632828964) (lf 8121147479) (lf 8121147479)) (lf 1026915282369413164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128651921014836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 954857684774584364) (lf 3422871587) (lf 3422871587)) (node (lf 5436465227) (lf 8781695088973470040072) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 8191246172719034187814) (lf 3187075) (lf 3187075))) (node (node (lf 81605370723245044590002182) (lf 702645108243398680) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 954863182332723254) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909840411) (lf 8191246158425383026700) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326251) (lf 1044949475108126800) (lf 3326251) (lf 3326251))) (node (node (lf 46732801122309) (lf 6862963500321660567580) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091735) (lf 1026940568519524438) (lf 105015777091735) (lf 105015777091735)) (node (lf 57731273482311) (lf 972867689532129302) (lf 57731273482311) (lf 57731273482311)) (lf 3440993)) (node (node (lf 120407060603027) (lf 125351036878888) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 8191047997842755108872) (lf 1630279) (lf 1630279)) (node (lf 61030076833839) (lf 104465953980448) (lf 61030076833839) (lf 61030076833839)) (lf 83572212826136))) (node (node (node (lf 2483134469) (lf 1026922978950807610) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 1026915281094344748) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714443) (lf 8781316788803793485836) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 108863999754282) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 1026904284635398168) (lf 1187857) (lf 1187857)) (node (lf 96768634421388) (lf 8043681238323460374586) (lf 96768634421388) (lf 96768634421388)) (node (lf 778327) (lf 828750302298767380) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 8560226107782356140102) (lf 3359035) (lf 3359035))) (node (node (lf 84022336846697872777953286) (lf 7379517370382741323804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 891789699885613068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 127008828350631) (lf 7453376400973216923670) (lf 127008828350631) (lf 127008828350631)) (lf 3441003)) (node (node (lf 1279039888305586188) (lf 954873077803057192) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1035941177416278150) (lf 7674584199774221926408) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958065) (lf 8781695102167609573408) (lf 1958065) (lf 1958065)) (lf 9060122664))) (node (node (node (lf 79791760533807327459983364) (lf 1026937272333533268) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952419553286) (lf 1035937872303685684) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107603027) (lf 7674566187574735667212) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 891813893100847152) (lf 3227925) (lf 3227925))) (node (node (lf 11879456905) (lf 8633895965198249279512) (lf 11879456905) (lf 11879456905)) (node (lf 3288703017) (lf 1053944575440011322) (lf 3288703017) (lf 3288703017)) (node (lf 193520355377184) (lf 8560036929110215540756) (lf 193520355377184) (lf 193520355377184)) (node (lf 3260743) (lf 8781695136252470034526) (lf 3260743) (lf 3260743))) (node (node (lf 1261025489527685128) (lf 8486403079600620503068) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 104466155454618) (lf 8559919828922833928200) (lf 104466155454618) (lf 104466155454618)) (node (lf 66527500754985) (lf 828753601236353050) (lf 66527500754985) (lf 66527500754985)) (lf 3424633)) (node (node (lf 6375596055) (lf 119854821228584) (lf 6375596055) (lf 6375596055)) (node (lf 128106595147913) (lf 7305703361494888349704) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023603) (lf 1044936279626416164) (lf 2023603) (lf 2023603)) (lf 9060679720))) (node (node (node (lf 1663115) (lf 119855828107354) (lf 1663115) (lf 1663115)) (node (lf 26940786647049) (lf 1053962166686400564) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564368533) (lf 936825693676060684) (lf 14564368533) (lf 14564368533)) (node (lf 3490077) (lf 111063426596938) (lf 3490077) (lf 3490077))) (node (node (lf 12013707411) (lf 981868287690981400) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 1035937873511891016) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15772442787) (lf 7674755343157132083220) (lf 15772442787) (lf 15772442787)) (lf 3424597)) (node (node (lf 119309428072601) (lf 981870488727535644) (lf 119309428072601) (lf 119309428072601)) (node (lf 1663171) (lf 675614713715015688) (lf 1663171) (lf 1663171)) (node (lf 59930564976683) (lf 7305649331493499338784) (lf 59930564976683) (lf 59930564976683)) (lf 3408255)) (node (node (lf 2214830097) (lf 8633895976193365557292) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 7453376393276635529224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974903) (lf 7674638259462424887334) (lf 974903) (lf 974903)) (lf 94566053412875)))) (node (node (node (node (lf 1597575) (lf 837769590141796363) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 8634031084182186917932) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 6051198665889813790732) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 8781559997477323096102) (lf 3252619) (lf 3252619))) (node (node (lf 1433745) (lf 702645110525100056) (lf 1433745) (lf 1433745)) (node (lf 59926672416805) (lf 1026920777310191670) (lf 59926672416805) (lf 59926672416805)) (node (lf 1558295504352788506) (lf 8560226075896518934540) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 1071984267011932264) (lf 3211569) (lf 3211569))) (node (node (lf 117108525670547) (lf 8486276978811053899804) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 1053967664244621398) (lf 135802102669463) (lf 135802102669463)) (node (lf 61029808365639) (lf 7674593214670058078230) (lf 61029808365639) (lf 61029808365639)) (lf 3391845)) (node (node (lf 120409073868947) (lf 900819985864507432) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630151028807) (lf 6493974564656153624584) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503516619794991923246) (lf 1044936279357980704) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 837755296490422283))) (node (node (node (lf 188423) (lf 102262634921995) (lf 188423) (lf 188423)) (node (lf 125355869642914) (lf 954863182198259764) (lf 125355869642914) (lf 125355869642914)) (node (lf 8781650092566125297862) (lf 972859992279531532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3244301) (lf 14497071146) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 8412490000317058220056) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 8412670162993851039802) (lf 7449485359) (lf 7449485359)) (node (lf 6376087639) (lf 972865490374623252) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 8560289158177139441734) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834835) (lf 8412535038512355262492) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416630936) (lf 5534653800828964536328) (lf 12416630936) (lf 12416630936)) (node (lf 135805189808295) (lf 8560181045397803286550) (lf 135805189808295) (lf 135805189808295)) (lf 3285391)) (node (node (lf 88521223348365) (lf 1035937872303685672) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453641) (lf 7305658325498614562824) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638077617) (lf 8781397866791225835556) (lf 15638077617) (lf 15638077617)) (lf 102263909990440))) (node (node (node (lf 83572548509830) (lf 116557293224020) (lf 83572548509830) (lf 83572548509830)) (node (lf 127005875364007) (lf 981901273039798324) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839151123) (lf 7674584201973245181964) (lf 5839151123) (lf 5839151123)) (node (lf 3227927) (lf 1044936280431722544) (lf 3227927) (lf 3227927))) (node (node (lf 14027202705) (lf 837753101628162072) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 954873080219074632) (lf 11879686289) (lf 11879686289)) (node (lf 7181475939) (lf 7305703368091958116372) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 101715631349911) (lf 8412670146501176623132) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015844192430) (lf 6124985639985762959368) (lf 105015844192430) (lf 105015844192430)) (node (lf 57731139051561) (lf 7305703371390492999706) (lf 57731139051561) (lf 57731139051561)) (lf 3539321)) (node (node (lf 14966595743) (lf 128650914381864) (lf 14966595743) (lf 14966595743)) (node (lf 15638143177) (lf 104465953783816) (lf 15638143177) (lf 15638143177)) (node (lf 135255098540210) (lf 8191246171619522560036) (lf 135255098540210) (lf 135255098540210)) (lf 94567060111404))) (node (node (node (lf 9887652990688889487364) (lf 1035953265466703883) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10920688686960707141640) (lf 125352379449396) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 65426780905495) (lf 7305703363693911605260) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162407) (lf 127556101013608) (lf 3162407) (lf 3162407))) (node (node (lf 14161207443) (lf 1026904285978066968) (lf 14161207443) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 1035944469373567060) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 59930162520101) (lf 8781587009179482718228) (lf 59930162520101) (lf 59930162520101)) (lf 3408215)) (node (node (lf 7969822190145161576596) (lf 1035913684256079900) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161600707) (lf 7453160220494521352200) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164705535475786) (lf 7305658338692754096160) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 83571943604235)) (node (node (lf 88521357631641) (lf 837764094462738476) (lf 88521357631641) (lf 88521357631641)) (node (lf 14698504387) (lf 8560181037701221892104) (lf 14698504387) (lf 14698504387)) (node (lf 16577781943) (lf 909828290939273254) (lf 16577781943) (lf 16577781943)) (lf 102263909990452))))) (node (node (node (node (node (lf 548869) (lf 9060401204) (lf 548869) (lf 548869)) (node (lf 88521290514576) (lf 7822320301741961707564) (lf 88521290514576) (lf 88521290514576)) (node (lf 8634058124478159274122) (lf 8191291192222633558024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 25502318700) (lf 1071957877524906022) (lf 25502318700) (lf 25502318700))) (node (node (lf 11611119757) (lf 126452897874022) (lf 11611119757) (lf 11611119757)) (node (lf 58827831894059) (lf 837769594302578742) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311240331416) (lf 891813890684928012) (lf 119311240331416) (lf 119311240331416)) (node (lf 3375401) (lf 999907981276201030) (lf 3375401) (lf 3375401))) (node (node (lf 46732801122323) (lf 954848888546983964) (lf 46732801122323) (lf 46732801122323)) (node (lf 1396180759362289702) (lf 981901275053113428) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 13134604257418382426148) (lf 7305604289999667413014) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440987)) (node (node (lf 50031738724379) (lf 1035922479140667432) (lf 50031738724379) (lf 50031738724379)) (node (lf 1876163) (lf 5903651732698609958920) (lf 1876163) (lf 1876163)) (node (lf 15973834954) (lf 909815090625462304) (lf 15973834954) (lf 15973834954)) (lf 83571943735320))) (node (node (node (lf 1597587) (lf 900822189115768890) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 94566053756972) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449862223) (lf 855765302456254476) (lf 7449862223) (lf 7449862223)) (node (lf 3514795) (lf 1044953871946678310) (lf 3514795) (lf 3514795))) (node (node (lf 1302663) (lf 702645112806801432) (lf 1302663) (lf 1302663)) (node (lf 11068532857727317475340) (lf 981884782378696758) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122060489244826) (lf 828744804740546580) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424565) (lf 118761216000080) (lf 3424565) (lf 3424565))) (node (node (lf 116558702772373) (lf 954848888547082268) (lf 116558702772373) (lf 116558702772373)) (node (lf 135802505322663) (lf 1026940569861783642) (lf 135802505322663) (lf 135802505322663)) (node (lf 108203214782563847118798886) (lf 7674638250666331865110) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424615)) (node (node (lf 18143888236565) (lf 900822184887795752) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 972865489569316872) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911023) (lf 7674755349754201849888) (lf 16040911023) (lf 16040911023)) (lf 1026906486007955484))) (node (node (node (lf 1368199) (lf 1035937874518523976) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 954865381221548084) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712335) (lf 6051252709085342334988) (lf 1712335) (lf 1712335)) (node (lf 3211535) (lf 1044943972181000234) (lf 3211535) (lf 3211535))) (node (node (lf 5436088337) (lf 83568655499288) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 102262635151418) (lf 12819243183) (lf 12819243183)) (node (lf 122610177917086) (lf 7674584206371291693076) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506497) (lf 8560289160376162697290) (lf 3506497) (lf 3506497))) (node (node (lf 819742003801809030) (lf 8486340029205837201436) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 172627285327898) (lf 828739306377019400) (lf 172627285327898) (lf 172627285327898)) (node (lf 9076870068535266164902) (lf 999917874599149590) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391859)) (node (node (lf 87971467526284) (lf 1035944469373550632) (lf 87971467526284) (lf 87971467526284)) (node (lf 14564270279) (lf 101164196904968) (lf 14564270279) (lf 14564270279)) (node (lf 974899) (lf 828759099465662500) (lf 974899) (lf 974899)) (lf 119852807553035))) (node (node (node (lf 1138699) (lf 8053768203) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 119852807929908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 7453232280287582666764) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 8560181059691454447664) (lf 3162395) (lf 3162395))) (node (node (lf 3422724115) (lf 900803496411463704) (lf 3422724115) (lf 3422724115)) (node (lf 3959873587) (lf 109959216545864) (lf 3959873587) (lf 3959873587)) (node (lf 15772459235) (lf 118759605043220) (lf 15772459235) (lf 15772459235)) (lf 3342667)) (node (node (lf 101715631349909) (lf 1026906483659030556) (lf 101715631349909) (lf 101715631349909)) (node (lf 2621488) (lf 972858892499451912) (lf 2621488) (lf 2621488)) (node (lf 15638257865) (lf 7674737332057157451802) (lf 15638257865) (lf 15638257865)) (lf 3416479)) (node (node (lf 14966579351) (lf 981879282806980652) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035209) (lf 999900281473581064) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023543) (lf 999917875538673700) (lf 2023543) (lf 2023543)) (lf 981879282806915083)))) (node (node (node (node (lf 286739) (lf 125353386082356) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 8486403088396713525292) (lf 2617548835) (lf 2617548835)) (node (lf 1712269) (lf 1071975467697684488) (lf 1712269) (lf 1712269)) (node (lf 25636552798) (lf 7453376409769309945894) (lf 25636552798) (lf 25636552798))) (node (node (lf 385055) (lf 128652189565034) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 8412616117599299239990) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311240331416) (lf 7453376395475658784780) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244331) (lf 118760813297738) (lf 3244331) (lf 3244331))) (node (node (lf 29139004465157) (lf 1053928081825529884) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 8634112170965712289876) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638241445) (lf 972865490508840982) (lf 15638241445) (lf 15638241445)) (lf 3318163)) (node (node (lf 102815008792731) (lf 109955995041832) (lf 102815008792731) (lf 102815008792731)) (node (lf 15369674953) (lf 855768600722751496) (lf 15369674953) (lf 15369674953)) (node (lf 7315693613) (lf 7674638256163890004000) (lf 7315693613) (lf 7315693613)) (lf 83571944112152))) (node (node (node (lf 1409359877) (lf 102263641784378) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 981879284820557868) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040730831) (lf 972858892767887372) (lf 16040730831) (lf 16040730831)) (node (lf 3211529) (lf 891809487940616234) (lf 3211529) (lf 3211529))) (node (node (lf 1695903) (lf 900803493189976088) (lf 1695903) (lf 1695903)) (node (lf 96768634421388) (lf 1035927977907241014) (lf 96768634421388) (lf 96768634421388)) (node (lf 1826911) (lf 8559964871516177481748) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 8560199086184591867974) (lf 3408183) (lf 3408183))) (node (node (lf 47832447000599) (lf 1035913683047710748) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 1053967665184194660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135805324288199) (lf 118759605059606) (lf 135805324288199) (lf 135805324288199)) (lf 3342697)) (node (node (lf 1279039888305635348) (lf 1035930175722176552) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 927851487757353094) (lf 828752500516749320) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040927441) (lf 1044953871544025120) (lf 16040927441) (lf 16040927441)) (lf 85769960259595))) (node (node (node (lf 40134926016521) (lf 109960491892808) (lf 40134926016521) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 109956934729780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399313) (lf 855771899526119436) (lf 14027399313) (lf 14027399313)) (node (lf 3326223) (lf 1044957166320730154) (lf 3326223) (lf 3326223))) (node (node (lf 11879456909) (lf 83570937200664) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 8634103149472806371386) (lf 16040583343) (lf 16040583343)) (node (lf 23623090256) (lf 7305658332095684329492) (lf 23623090256) (lf 23623090256)) (node (lf 3162439) (lf 8781695128555888640080) (lf 3162439) (lf 3162439))) (node (node (lf 13745439023113) (lf 900805693153017884) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155454618) (lf 7674476113383164837896) (lf 104466155454618) (lf 104466155454618)) (node (lf 57731273498697) (lf 855771900465643546) (lf 57731273498697) (lf 57731273498697)) (lf 3252619)) (node (node (lf 6375612447) (lf 126450683002920) (lf 6375612447) (lf 6375612447)) (node (lf 128107132035271) (lf 999873890375516168) (lf 128107132035271) (lf 128107132035271)) (node (lf 13651122103079349665842) (lf 891813892295540772) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 126452897726504))) (node (node (node (lf 614411) (lf 1026940571136852058) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 8053768244) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531287650685304852) (lf 104463000223756) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3375389) (lf 999917876343980080) (lf 3375389) (lf 3375389))) (node (node (lf 5570224147) (lf 8486457120597125791768) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 8486529204579442917448) (lf 12282388627) (lf 12282388627)) (node (lf 15504007363) (lf 7674737328758622568468) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 119309428007061) (lf 8412697168098940895260) (lf 119309428007061) (lf 119309428007061)) (node (lf 5033746499) (lf 5682272789415183171592) (lf 5033746499) (lf 5033746499)) (node (lf 61030211084363) (lf 6125057710773940551712) (lf 61030211084363) (lf 61030211084363)) (lf 3539325)) (node (node (lf 2214846493) (lf 94566053478444) (lf 2214846493) (lf 2214846493)) (node (lf 12175256455500754599946) (lf 909831587460890632) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147447) (lf 101166210170918) (lf 8121147447) (lf 8121147447)) (lf 1035922479140667403)))) (node (node (node (node (lf 1138823) (lf 9060679732) (lf 1138823) (lf 1138823)) (node (lf 6644097059) (lf 8043735273822407524396) (lf 6644097059) (lf 6644097059)) (node (lf 5436465223) (lf 5534689831825006821388) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 8560181054193896308774) (lf 3195139) (lf 3195139))) (node (node (lf 1187979) (lf 6715317487938654404632) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 8412670160794827784246) (lf 24741897609229) (lf 24741897609229)) (node (lf 1558297154224275530) (lf 8560181039900245147660) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391789) (lf 122060287705182) (lf 3391789) (lf 3391789))) (node (node (lf 83418980732527781374738436) (lf 7822194192156302082076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802505339063) (lf 1053962166686400598) (lf 135802505339063) (lf 135802505339063)) (node (lf 61029942616135) (lf 828753600967917590) (lf 61029942616135) (lf 61029942616135)) (lf 3490145)) (node (node (lf 120409073885339) (lf 126450682724392) (lf 120409073885339) (lf 120409073885339)) (node (lf 47833655337027) (lf 6051252706886319079432) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449960527) (lf 891813892027105312) (lf 7449960527) (lf 7449960527)) (lf 774704900767711243))) (node (node (node (lf 2483200005) (lf 1035930175722176523) (lf 2483200005) (lf 2483200005)) (node (lf 11544076450) (lf 1035922480349102124) (lf 11544076450) (lf 11544076450)) (node (lf 14966972615) (lf 675616912738271244) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 114361557975082) (lf 3326217) (lf 3326217))) (node (node (lf 1140957193) (lf 1053925882802274328) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 900822188109135930) (lf 1433647) (lf 1433647)) (node (lf 6376054815) (lf 855771900062990356) (lf 6376054815) (lf 6376054815)) (node (lf 3391803) (lf 999917877820375110) (lf 3391803) (lf 3391803))) (node (node (lf 84023517438318590189256710) (lf 7822239228152575868956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416630936) (lf 936830094205911060) (lf 12416630936) (lf 12416630936)) (node (lf 135805726941383) (lf 7674737329858134196246) (lf 135805726941383) (lf 135805726941383)) (lf 3457387)) (node (node (lf 88521223397525) (lf 109956934729768) (lf 88521223397525) (lf 88521223397525)) (node (lf 1035941177349128326) (lf 972867688592605192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040730801) (lf 828753601907441700) (lf 16040730801) (lf 16040730801)) (lf 3489988619))) (node (node (node (lf 79791760605864921497911300) (lf 1026937269984591883) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 1053952271081603124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704933443) (lf 8560009903114404757516) (lf 5704933443) (lf 5704933443)) (node (lf 3277077) (lf 936849889374634032) (lf 3277077) (lf 3277077))) (node (node (lf 14026940553) (lf 819738703118647320) (lf 14026940553) (lf 14026940553)) (node (lf 26941055115281) (lf 954873077937373256) (lf 26941055115281) (lf 26941055115281)) (node (lf 23622975520) (lf 909808493555695636) (lf 23622975520) (lf 23622975520)) (lf 3293511)) (node (node (lf 101715094462613) (lf 900805695434719260) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309487) (lf 5534689829625983565832) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273269289) (lf 855775199000576026) (lf 57731273269289) (lf 57731273269289)) (lf 3449251)) (node (node (lf 10805829787) (lf 1035953265466703912) (lf 10805829787) (lf 10805829787)) (node (lf 14564335817) (lf 7674638242969750470664) (lf 14564335817) (lf 14564335817)) (node (lf 1859795) (lf 118760007827492) (lf 1859795) (lf 1859795)) (lf 8053391371))) (node (node (node (lf 1155085) (lf 119854821228555) (lf 1155085) (lf 1155085)) (node (lf 57727649128485) (lf 119854821228596) (lf 57727649128485) (lf 57727649128485)) (node (lf 118761551708308) (lf 118756651384844) (lf 118761551708308) (lf 118761551708308)) (node (lf 3522845) (lf 114361961480272) (lf 3522845) (lf 3522845))) (node (node (lf 14161191059) (lf 83570937479192) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 1053952272021405768) (lf 29140480991253) (lf 29140480991253)) (node (lf 1876069) (lf 8560199058696801173524) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 119309428007049) (lf 8486529180390187106332) (lf 119309428007049) (lf 119309428007049)) (node (lf 1728707) (lf 828744803935240200) (lf 1728707) (lf 1728707)) (node (lf 61030076801099) (lf 7674584212968361459744) (lf 61030076801099) (lf 61030076801099)) (lf 3441023)) (node (node (lf 270365) (lf 819749698234925100) (lf 270365) (lf 270365)) (node (lf 13893198019) (lf 7674737322161552801800) (lf 13893198019) (lf 13893198019)) (node (lf 7986798679) (lf 972874287675736102) (lf 7986798679) (lf 7986798679)) (lf 94567329103916)))) (node (node (node (node (lf 1204363) (lf 100061329932299) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 954857687056285740) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 6124985642184786214924) (lf 6375989323) (lf 6375989323)) (node (lf 3293443) (lf 972891879862042662) (lf 3293443) (lf 3293443))) (node (node (lf 1695889) (lf 8043483061248158040088) (lf 1695889) (lf 1695889)) (node (lf 59926672416781) (lf 1053942375477067830) (lf 59926672416781) (lf 59926672416781)) (node (lf 122610245066907) (lf 999917873928060940) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309873) (lf 936857586895552582) (lf 3309873) (lf 3309873))) (node (node (lf 117108525703317) (lf 8633850931400998748188) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642841255) (lf 125352379449430) (lf 105015642841255) (lf 105015642841255)) (node (lf 61029808365607) (lf 972868789043773462) (lf 61029808365607) (lf 61029808365607)) (lf 3424613)) (node (node (lf 6862900449933387776138) (lf 954863182198259752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 56630687899719) (lf 828750301493461000) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943847) (lf 7674737335355692335136) (lf 16040943847) (lf 16040943847)) (lf 837755301926486044))) (node (node (node (lf 319495) (lf 102263910498362) (lf 319495) (lf 319495)) (node (lf 15302230181) (lf 100061329932340) (lf 15302230181) (lf 15302230181)) (node (lf 1712209) (lf 8559964867118130970636) (lf 1712209) (lf 1712209)) (node (lf 3260685) (lf 122058542137386) (lf 3260685) (lf 3260685))) (node (node (lf 2214731785) (lf 774702706844860440) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 8634031091878768312378) (lf 3154468903) (lf 3154468903)) (node (lf 6376054815) (lf 8191075026037589147668) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 8781650087062056714310) (lf 3375425) (lf 3375425))) (node (node (lf 100615985504407) (lf 8486322014807327686684) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515672) (lf 5903588682303826657288) (lf 1515672) (lf 1515672)) (node (lf 9076870068535266394310) (lf 7674755344256643710998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309935)) (node (node (lf 720662262378037388) (lf 1053952271081603112) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259986953) (lf 7674593206973476683784) (lf 57729259986953) (lf 57729259986953)) (node (lf 1712305) (lf 792723697592254500) (lf 1712305) (lf 1712305)) (lf 109960491499560))) (node (node (node (lf 900803498022609030) (lf 116556286296075) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 819750800901554310) (lf 1026937269984591924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698586323) (lf 972867688861040652) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 118760007925808) (lf 3277079) (lf 3277079))) (node (node (lf 7674638256168252833928) (lf 8043681219631762702360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318457409680) (lf 981894675970048072) (lf 97318457409680) (lf 97318457409680)) (node (lf 7181492323) (lf 7674638249566820237332) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 119307817394327) (lf 8486457122796149047324) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015844192414) (lf 6493920521460625080328) (lf 105015844192414) (lf 105015844192414)) (node (lf 66527500509225) (lf 891813891624452122) (lf 66527500509225) (lf 66527500509225)) (lf 3187075)) (node (node (lf 10671579287) (lf 819749693805723692) (lf 10671579287) (lf 10671579287)) (node (lf 14564270217) (lf 891813890416492552) (lf 14564270217) (lf 14564270217)) (node (lf 991349) (lf 8560181053094384680996) (lf 991349) (lf 991349)) (lf 94561490010123))) (node (node (node (lf 9887652997286160605194) (lf 125353386246244) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 10920940892388331929636) (lf 1053968763756265524) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12618104422856248672326) (lf 972874285930905612) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227943) (lf 130854635896942) (lf 3227943) (lf 3227943))) (node (node (lf 12013756563) (lf 1053925883742339096) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461588500) (lf 1053958868151484500) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 59930430971941) (lf 999917874464931860) (lf 59930430971941) (lf 59930430971941)) (lf 3424599)) (node (node (lf 7969822186296669536392) (lf 1053928082765594652) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15235342531) (lf 7674521149379438624776) (lf 15235342531) (lf 15235342531)) (node (lf 13355929156955920744490) (lf 7674593220167616217120) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 9060024331)) (node (node (lf 88521223381137) (lf 8412553061706957799468) (lf 88521223381137) (lf 88521223381137)) (node (lf 15772246211) (lf 7674755336560062316552) (lf 15772246211) (lf 15772246211)) (node (lf 16577773750) (lf 936849888703545382) (lf 16577773750) (lf 16577773750)) (lf 109960223064116))))))
set_option maxRecDepth 524288 in
private def p28969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a405d829b006a01e230fc0150c3e1a0a802c0e3029a04d2801c07303c63ff27cfc2190471192e1dd8f9e80c3010c03040958c960252800c3d500c13ffe06e842b01653ff606e873d885a02ca33ec67d00f9195e39e86569ff70a4416c46e98d9e18b2322c0950dd21912310c03b00de18847f64fe786de3f9a58bc4b5162d3e3e7c780949edf0afc7b746df8ec21b7a7fcc03b012a19143af862d00ae00147e44ff785ba02ca7c8c0951f2204da203c075080d3fd602382c501653fce016807c9fe318c43474fe5818210747f24fed882a00ec1b78fec9fdf00ec7f6c3bd07453fae06084230a363f92324c0950c9218c402b464f8c9e0252243c475090d3fa601d8151026d3f9e2bc83f48ddb18c43764fe584f60efc30ec03b0c393f8e32280949f933dc412847478ece1d1c2e74f959f921a0a7bdc03b04d600c4029466182a202fc13782bb007619843878683049e003c0028f7a8cc300ec31a86611f293e3e7c782549fc30a4416f4fdf8cba19aa340c015012a1a0430b46938e1e1a4a0a2c04502891b6635e86d88cfb19f404a46478c8e02527eec8f106d93f6e06782de9f0b08647c24fd982ce0cfa7ebc03b016e01e402a8fd58c6218f27e9c459096212627b4c0471ed10a2e036828a84ff3efc13f86890eb13efe2ef8fbe9fa30b541b64fcf8eea1ade3b386b68d231cf43484fcd8dde1af432143af809210ac1b983ae9f971a4c7e4c70f0c813f1e06782ab05bd022603880cf05560222478c7550d8522964528109021a2582452c8f10226229230fc70f0c3d3f16162825e8c07180c7e1c6070ea61d9c3b246898e861a22313c6270ded3da61628f689f833c942684fbf8bd2180a7dec7750e0b1d9c3824fbb8b2215027dcc4bd14d93ede2f78603060e09c41b347558eae1d52326c64d01291bce3b386f29e9b179417282fa8d6b0d9c7a686b49f6b17cc25a860e9f670b9417c4fb185ce0d123b8c7730ee23d727d7c42f01653eb606586229f5317941728fa88d1b0a3404a86810d191a2e3af868a8cff1d3c33f46318e9e18c27d1c03f04de3e8a7d5c03d012a3e4409d4fa985f23cf41a24fa78ee61ad27d2c0db04111a76346869d05b13e8e01780528c771d8431d469b8d360b62776c5cf0c0e3bb43a2462b8c56183a7d0c5df0c563d727ccc7610d193e3e7c7867e9f1700fc7cc467d8c8a1d7c31c462380e20222310c6d9012a188c32746158cfa1a0c30a86210c5a1b5c7c546d38c92025230ec0950c8a192430a861d0c5a1b4c7c5cf8b00ad3e7e04a83a30c923e763a786d29f371a0c38786d69f33084c1284f9786de11ec1d44f9580a6000c09a469d8ec21a727c9c075085202ca7c6cf8d012919763a7865c9f2319747c7c74f0c913e363258f1102691a7e310869e9f17001c1d149eb8b2627aa32cc75f0cb1186601e861880bb052c02e4f89807a00c405f81511f0f014c7b6c0951eda18b27c2c2cb008e0c4c12f4f838e7a19b27bbcf770cf93e060e881349eff1d7c33e4f7d80860172334c7610cd11b3e3af86ce8d031d84323461981d6025432386490c321874334865d031612c409b465f8cbe1cf43404f7b826a014c7bcc6591eef1d7c31646538ec2194a780c0751e013dd631086829ee71dd4399c7670e653dc634180950c4219327b7c213049d1a6e04a869b1edb1d7c3224f6b808e0b2c7b4c21904bd018e02180629ecf17a43068f659dca18027b1c04906e60eca3b1c029046d1ace2f8860d0c571dc4315835f8ec6181a0d1c07303450d761af80ad06b918a631486b29e7b3cf435a4f61843e08842ee46278c4e1d6a7afc5eb0aa618027aec5e90c1d3cbe79786b48d4b1d9c35246258eaa189436183669eb70b441b346e98c2a1ba42224f5981b6081a7abc5f7073e11fa7aac1e906c23d1605884c889a7181c2698f450ec93d4e38b86271ea31b1c1b44f4f9e0a00aa7a6c62b0d7d3d2e2fa860e9e931afc7a3c1f906d11ab63b986ac9e8b1d9c3894f4383ee0da27a0c11f03811a9e35383690c4a1b0a79fc7711e7b1dcc3514f3b85f63c1e3038f070d4d18162ef86049d770e7c75d4f39825e0c2279bc247060d1d263a485ce9e6b19cc37ac7570de9199631386649e671bc4381c7730e053cc63818f2f8ee61d42796c0d905bd1bee3b986fa9e571d5c3534f298c023c9e2678f258eaa1d5c38a4f238bea0c1a790c5e308a611b278fc21b06a53c7602180d500b90fa602183e900c53c6e03a843106f6101a78ccc0507762fe278bc09b013e130a78ac049075d3c4e36a8f118e7a197a787c5290a5e1772786c0a5015600aa785c5e10a123c26303871f1e0f1d5c3b44f05843608742ee4f03809210c41d74f018866101a77fc43b01653bf607b84689df707742614ef9804e04920b8c0d3008605c402e405f81a6010c0b983df00bd082e04c80a7040d0816105809b04090f9e02183e700c13bde0568206898b010c06a806087c3010c1f080608403077410044c1898a02bc26043db8086035c1ed80609deb010c06b83db00bd3bce30383670eca1d9c3604ef1892e3bbe30387031ddb1dcc3b14eeb8bbe180c2818ee98ea61c763b3871c9dcf1834772c7511dc71dcc3b84ee18bbe17b43024edf8202068276ec5df0bde1812231c46108c600aa76dc5df0c0a171c17c4ed985ce0d0a76bc4b108b2125a300c5df0c01) (q (ReplayFast.packedGroup 6 0x1ac3c8839110b241e443887511dc61ccc37986b70ce201b423684510b92173485c88850afe16341a487ef106e42fc84287aaa17f021c85ec197038942e62f484e70802129485c8582a17712d426850b98b2212bc30550b785c60c2285ac74b0e6e15fa859c1972163100425550af8d723cac7a650ada14611ba855c4e70b0542a620084a4a14f19d43b250a58e26133a84fc197094d1e4684f879090c713ac015479190c621642f486050ea61d6c338871709a242943d5811f03f21e42852c10500d601a40d9449b8966126a431c105214a11bc2298862a14b17a4851c6f70eb61812850c4550e0e1bd4237509f896a218a84ec5e90c09426e3a98604a13313a40155097887e133a84ac1ed087e135a849c45f09493fde16d8ff6a12323c41b4508f823e11da846c1130365422e1728348a0f701bc036907a8e6b1d5439a50899f861812843d07d0ce542160358069210707dc0d850819fa641fe383907d8eaa181283dc4dd0afd41e622a849ca0ef00fc36b8f9d1eea41d6369800b04a141ce03784210e3141c603880cd016541be1b983c71e2941b613d906b86de0efc834c3a30dd31ba402b506783ba036c39e5065807a11ec3b08f130275418e019803d0172418c3ab86590c71418e0d68078a0c313b42c1505f8dd201520adc0f902b541760ef80f9033d3fa624f8ede89c3145c2ce4457858e0b7a147c5dd1e0a00ac274823c823309bc7f482bf042600ec036802f1f46038c316862f0c263dfc34586531ede3e2c14785f9060613847d4834502321ae422b873e8c3f187c128505b837a081282cc3e500c9403627a900ca0af1244261437f885a13221bec37f06fa177282acf99051d3dde7bb8250a0a710ac1d850519e3e08ea827c20f1ef63ddc127504d808a0794059504b9faa01ea824d04506c1411e16086d2a08b0d8c821c2eb06a5410616381e91ff93bfe0f48efe8cf70844146867b046540fe2d080b2a07b0de41c9503b86520c842ee5039886e0eda366c2bb0a3216721b8c3710d993bfe1678efea06f139c2c450358caa18f2819c373086e3c527f3c02d016e3f9a818c2e5068540be1ef8062a05b10ac78a502b8d4a1b041b3502987923c52813c3731e2940961808338a0471c64327862d0db2015c810c0070741407e23d813a8d1f0314347501d82d63df280dc373076d406621c83b49fd3030415c82931fd1405e1679015887202ca802c237043a1622800c37307920e4a7ffcf090a0d1a3e15c868e9fe7143c1c947018e02173a7f7c0eb039618f431c865d0cce04d40c483011fd70d041ad4fe9842200c41468ff100a53f9e03c8fcb05193f963038fe38d920da21bcc37906ee17727c0c0531ef23e027ebc2cf06c53f2635686a28d3b0ae414982110d1f1a74146467b8cf61a3a7cdc7650e2e133a7cbc0f102853e3e0a88f8086670ee4246432b865617541994f899f360e8a30cc1d30c3119f6034867c8ee700fc7e4476f807e3e3a3b6c06f1fc91dae15d8fea8c4310743104615808218523b4c1cd1f111d9e0378fe68ec3107c7cb475f80d23f5a3abc1cd20091d3e02490008e9b01247ff4749839a3fa2330c1cd0cc11d0e20b8fee8e8301a47f940578076015a029c03b00a5016601d805880ab00ec02a405b8076016a282c5e10a09141e2f08506831301ac0c4424f807e093a03ec06900f90a36036828c831701ac0c543a580820e921d1c041074501e6034807887e301bc1f843a180820e821d4c04107510e9e02083a684a700fc1294257807e095a128c03f04a1095601f8254827700f409d4137807a04da09cc03d027104d601e813487df01bc1f743f380de0fca03dc06900f501fe034807e85fb179417e42fb8bca0bea17fc5e505fd11c62f1847088df178c23742f98bca0be2147c06d051d0fd603783f488db178c23645098bc21422280c5e10a01140e2f085028e7f1d5c3a447278eae1c9a37fc7570dfd1ac63ab86b08e3f1d5c38f47398ece1d3234bc7670d2d19c63b38670802b1d3c00a472b8e9e1caa33dc74f0cf519563a786548e331d7c7f146138ebe184a36ec75f0e711b2e3af86dc8d931b2c36446bb8d961aea355c6cb0d5519de36586768e2f1c6438b470b8e321c2a380c7190e011bde38c86f68db71c6436d46758e3219d21b8c74306e11cde3a187368e531d0c39447218e861c8230dc7730c351cc63b987308e4b1dcc39246bd8d7a1d02397c6bd0e5d1bbe35e86ee8e1f1c3c39f472d8e1e1cb230bc7610c2d19e63b086788c0f1dbc30347658eda181a3a6c7650c0d1d2e3b586068e8b1da430345cf8e9a173a366c74b0b9d186e3a285ce86e31b341b840158c36005230bc6170029184e30980149edf00fc7b74f8181d600f47c0500f8396403a809c0cb1ef93f160238fc49f6717947d9425f808e097a133c04704cd098e023826284c3011c1304265808e09921d8c049076105060228140829301140a44065808601920a1c04502853b7e0398ede834301cc0d0419f80e6067a1d9c04907650ed602483b49e070dec78143e781ae0f9a808c291046d403e03580e5034e0622806c4f30055402e35486998e861a627d1c0c11f4540260ec8147808a051a0adc04503b2056c0a0500784d20b6202ec0cb008601721dbc049076d1a460ee84c88cdb1a4433646e7896a2882341c6bd0dcd199e3af8666806b) (ReplayFast.packedGroup 6 0xb5c2648c0b17ce2e0c5ed848d090a11cc0a5816f02ea12945b48ba901c607348ef8ebf18260af47c64ebf8152029c18083631d7d477e0218069081a2d4a8eec17504110b5e05580a7008e01140218039003a131c6058be717862e0c6098bdb0586148c8ee8b9500d6074432786bd0b3a15b420382d6a3bb010c02380ab014e131c5e18c130a460b0c0228b83007200640d0848d02de05d40e38ba9081a073416bcc0305ae2f3a8edc16f0919442e1b783eea01f074488546f188aa11b437887031f4e12641a1900ea3b31d4c8ebc6a505f147561178fb2a29345247df51b7814e02640a58209236d40d603d9035022d474e021806900de2d1c2068be0a3a31e047c851cf85860aec5f585b117a1473638e86fca39701240218bdf07762fa288bc6f3222d41a6009800520d14726024804317560eec5d051c78092010c2ab839f17f946de0228043236d04a609581290d014716024804323863af41e08bfaa3870ef41dd8c10a38301240218c0b077a3ada6fac049008a0ef469c81511b4109367bd862d049a1c626dcc04700862efc6dc82751be944f689e82f8a37f02ac8dec0a7099146ee0218c0aa36f34248db8b61008a010c8dcc14d16ed46de0228d0900862e7a684cd0902a2054c6534d09996a053c684465f84ae197c09d51b58032048a8d9c0a7013208228d8c04500862e0c5d4814d16d13afe0218bf29c573afc7148e150a2e38aa75fd1af1d7a146475f51af8a36148c76a51ad9e9646ae1b391a98d921dea654c197038132960248047008a05440a98ca51952146c657516f82a2054c655516da2da45ba8d3cce116be09cc66551a5a2563d328d1c0470086468c8d28db904e62ed28d2c047008609b413c8bbea347011c0218c091c4609ac6f251a1808e010c5dd8df304ea36da8cfc26f04d6371a8cec045008634b45f181511b31466e2728544a33301240218bdf04de39528cbc01b04751c4637d8710a32b18cc36a83bd0742001c02a5193857641da8c8c2bb0ee5185630a8250a31f175c2ed8222a31b0bac1a7518b841e4626161825080cb032c032518788720ec28c2c5312225460e04f809d0b55460606c8206a2ff03940d5818a893f0af405d86d28347127c0d1517d9ec2097a372c3f10b3a1c3c372517b807a07543265179819a06e43115177857e095a8bac0fd029144d6065806085af01bc2bc821305ae094489a868485af0b5c34ac28d0d2a44d635e859c85af0b5c89a859ca2e742447df51718e961cdc2be48eda2e223b4450810d12b923b6084811311d945c6465892d0216297a8b7c7850f1a044c3c4516da2da1e6408687a0a2db042c08488028f6b1ed43e4822b101d1ed6118822d0f6945ae0238261004202ca280c4dd0a0144b62e285c7225945a62738584a2cf0fec20851658966125a8b1c087056145861c1802aa2bf163c11682d5055145762f29132a2b737bc6fe85791c0d45663a28f2b05f13dde7bb8056a2af177c84451559c76323414a8e5ca2a701d403984a8a2a30dbc340514f8042097a8a6d0e309a1173e2e786f708d9452e2c8860ca2931d4c3528f4ca28f0bec8a2c6ab0eba18128a1c0710042450611d82b2a27f156c775513d8e421aa289dc2e302120bea89cc2e305f544de08281c4a26b1c3c32641b38366181a899cf071f6544c626e8502a25f1154237506b80ea01cc8354f398bf63ce2896c46f05f644ae35586f8a24301c403981c2a0d7117c2554d4f8142007c0a44cb7883a41aa627c0210475310e0388073189e310a184c5ef0611313e8908cb70356313a621cc431a9d0c2618491298c0a18a43ae51278dee1d6c76e512589661262891c02d00aa3f543a047fd82261ff2658c73f0eed20de41b846c988732c40d68c42a243069c0d48c26a23f3de409a511d858a444a150c5e50d4a1ce415082fe8d6716342c986b2a2371634141835f1f4e0d0a88cced709621c1488bc71309a1445603682b90c99444e10c8260a22300fc1078612a21f10841b785230751443629183a6a21703ac7c8510980de107c38c510784f63812882c0bb018a2cfa881c5f10c19440606c81db016543fe06c81dd016543f61b48edb8d821b0c35287551db53c2e2a78f0aa1f71dc43a850f99dd2180287bc4dd0a0d43d605990f380e60d4a878cfc31db9417e82f83a0a1df3ef424c50ed81b6033461646e9882e0ef437483a6a1d715e434e50e9842601e47e5828a8313074407581888ddb1bb422250e78d921c32872cfd500f1438e38b87649eb302dc0168f59034a01ea870c4091855437e165825ea1bb038c0758c1881ff03fc0d150db8c2e18ba7c8c03d1f213f7e0e881891fbe04da7f8cff10515436614a90d784260a2a86ac211052e0a2a869c5fd0bb9434604282b0a19f0ae410882930519433621285170745432e0ef80f9029121c62188870a1933cac36150c79dba3b9430750c5810e071a861cee30c15430626d8502a173114c237488588a6221283dc4d111131c5c3bc48859f6a11bc37a877690fb156c300457f8afe2222438c37b076106ce33b81b290b30b8c35582f8906f1bdc3b247ef896613423d5c45f08ed15fe2bf875321391e462c5907a8aff21642bf887d0b1e1fbc3828791110a21c435b867100d601b484287ab217e20da442c06b00de126a42cc5df0e7120de1a388368aff01bc84e87530e0a))) (q (q (ReplayFast.packedGroup 6 0x329c6668c2519d6075401680b71bba3314135839d0b7a336a5b4c24d00861f1411e8049008e011423a8b6119c6329c66683bf08f633ac5b48cb5236616f40a58e2719b52da60228ca700862d840f6815102f21e3a126c7c50092010c126847516c2338c1de8ce4849b010c3e2823d0772011c022803916d2108c65d8ce517c634b46ff83bf03aa11ec74a8ddd1cca37448ce8d99006209ac05f80530c5a1b3c32c81390e920024008824d075132ee11e8b6900861f141de8b611cca13345cf4b698f8a08f40248ce31d0639942668d968f8b08f48f487c51d023a4c5b480a7013247ac8ed4b699d0232ec0248eb316d213346d04cbb808e01141de8e1f1a8239ac65d8e268f8b47a411e91ed0b721f12713c4230072075423d878119e3030413782bb0e323e44316800300a51f16023804519e20efc7388e270f8a3522678c049008e011401c801919e2398c69c8e130182075413782bb0812103c7568c93221200b431c862d00f6014c0d2814b02411f1623d826f0f8947b68f4823d0092011c022804300722f645fc8b811782108c0ea85b9181a146c1388409081e30045a887610176464a749c0491d2633c41de8cf89d27010c5b34e8180923a0474283bd1d2547a602480430b7e16ec8e085471e322ff28e0d1bd2381476e0218ba7099a30128e0c04900863c6460651bd877a0efc76651a184261dca7c5c2bf1f15465e135904ea2df0a6c3a08fd500a5451618083629fe743ec7df4e8180862f9270ac5530f9d37de2fe8338873b0aec107829b0cfa01f41ce863d0cfe09426d4c269232135a60cb918c9a0345147a64ced88ea46d266ec47519b905be23a816f024533760b791b497d713246054b69814e02648f5487b8ea61a9489c47b58092011c70945479d660f0475c42178ea61bcc2384215842e085430d423d808608f42a391bf16d11dfe36a8f9d1e221b4c00481368a4b146c29288868a8f151c19f8547047a010c0b791bf18151b6e26e858b0a05151e1dc8043047a357c5f245258aa6156443d4521808e01140218bbb16ee2fac5e8820f039a10942918269018a1dfc8c844878db61d6a094c1f70f5903b615d80390c8e19348c886171eea149429080ed01de093c30d81290ea218043c9423d8a8e08f41dc91db090d08f611e854b088238543da4cbb808a35040538099029605441048da88f6b08f4220804700361ed4287823a8f6b1f543da826b04ea387c2de8df68f6b36ec6f1826f0b7a372a11ec547090e11041dc80a70132012465d8cdd047a476c8f58da0847b0ee48ed80bf0092011c0228d391c263acc0a88273081e324c01680530c5e18ec03d8741034a006409282910092006c1c8823d0f6a376a66ec3b90092476c75c4cbb8772121c2a391db077e02ac8de8ed08a8f32ec2a383bf237e3402652c039194a07347c34ccf8d4a0bfa2a3c0ab014e01246b445438a8e17442a14cbb888232ec2a5804919de16f466e8047199e09bc7404cbb890e11042dc8ff31976465c6634cbb808e33440228cab0a9609ac65d8cdf0efe1f547df85b10eb633f438b842505861da426a4cbb99f2011c66882bb0182083c13580451956029c81a8cbb22de19847bd83010c5a33b47bf8fd704a2148c67e5035814e02648ee4ff3808e33442a5850f198e09ac740c7d51c2b3c9c7df4487888201242438ce519c60efc2dc8cea890f121c70a8e6582d246ca70ac441009238542dc8e929c2b3a141df8e98890f0ee40228e150296121c69781511b3538562208049008e01140218e1503021e4c7428d2f1c023a4c6cd83bf039a02fc7df8e990b5e16f420487511d3639647478ee3084a148c137836f23263ed41d44e158772357a6eec01d1fe5373e8cf91a08f1301240238dfb04e646642de8e8888830ee402482d70f123a142208ce31abf11d424244418f12012416b804317be3a141e080451a56110422183b9014e04140a7802f01c6373c316862f0c6a18ec329869f1bba321c6af8e1502f246040d28e35822e11ac2424e1585ae01243c483331d09357e02280491a56038c0218bdf005e053c08280471bf6026401c8e5523320aec16c82910c4610340d28e81022e01bc2358719091e07440bc81b91abd3776021804917be00bc053807b0e8206940d68d97230238d414a8e549b9f010c0248bdf008a34ac0a78e89008e37ec7bd8dcf0f1b143c8cb478985ae01240228789237e34ea3c4c2d70f1202ac05380490f1a35a62648cf2992b143c15582388f1b0ee422182d723be1e348e0848508d605d40a580a70092006401780e3237e368c2398d51192a37740d281a71ad2103425281a09bbb011c0248e15005e02a408b86570c663dec7d18ddd1f8e39926a8c1ad206931166228d5103563142622c1ad034e31128e0c0ab014e47a23c6c78923be0f0416b83b90156029c0248045091a470469c8cf10986053c3d587930f1e1e347df86278c4e3c823c4c0a701321e248f5c16704111e2605580a70f1205bc8f4c4c9238137d62e685c708fd1e2608291df07820b5c1dc848d1bea1e4c3c785ed1f7e1d4c3a886a50df61e2417d85cd08fd479e02480451a16053c65c51e58efe1c628f1c5e90c1547862008582a3bf0b5c8e2c043009246fc5fd4ebf8942131a5edc3b909090b5e16b91bf23890b5e1de844108860ee405580a7008a010c01c85ad0b76) (ReplayFast.packedGroup 6 0x11ac6ee8da487db012462881a5188a0064053819f068202a404c80491b0a3f8402380491afa084c15f80b705161a4c32087408467003c0248119008e35f408280ed23ce029c00c8fa3057618b43458233034a0fb46288c45033e36141a090d887db003c0768119009208cc0d2810523ce011c6be8fa30c6a1a7c15d826f018202647fd8622860b0f042078d9e846701240228d0b01c604148f380471afa3e8c31786790ca618ec060802f022e11ac1198d9f0092103c03d8c508467011c0248d7d04de0ee400e83c11b4a37741c98d7509ee083c11982931b0904663e48119060a03b40078153077201240238045110e384469b8e611f460c0c75943718092011c8cc8dfa860b0c1400781050152026486282de860b04643e480ed001e054c08283b900920114021878502f60c144438d67008a012469b8153005e0c0c02280491a6e011c70880bf0152029c04c8f7b1bb20b7c1558291192201e47f78e9e860b03b400783b9110e0064053819f068201240238e11060a0afc7214305808a012469b80471c22054c05f802f00360c0c7bd8dd9046e0a441558c9121d2390a181c0e302a600bc0f7c62f0ca638d208cc7c901da003c0a980bf014e02640248047003206940d681a7023238446488d670c46067c148834103de02246ec8e431ef6083c15f8ff083df0064053819f068201240238e111cc22d7c7d1862d0d16435c7214119801e06b40768153017e0124023804500720f0408c8d1b187234f420685bb1a6a34945af806f082a3e8c31681ef0e31046600c81a5014e003c07683c116b206840d680490772026402381190f6a319470b8623081a16ec05580a7055a377423984c9094904660e6800f01c6069407683c116b2069c0d68153017e00bc024803916962cd464b85bb18fa2d7c7d186610c5a18bc18283030cb21d24638806d02321f1438c845b07da138c1b84b4b81da003c5ad8089078201245b2840d0b762d8c6ef8e4700de09ac5a54b65882a10345b1c0490b763aba5adc019014e067c1a083c100922d7c2068b6316ca2d6c20a8eae96cb2d7c0538019033e0d040248b6316b6106c20a85ad1d612d8e036806f1c812d7e02482bb057e38ba5adc0990c460a440e680e302a602fc017804900721c643238f8d0c5a3e640298fa304860a2c7174b59834e054c05f8049008e011401c8c451ab2341c6b581cd081a35942dd806f082a35747d182bb1ed92d2e15f87688f931f240e680ed001e011402480471a36054c05f802f0b7234f41398053081e18bc61c863b07851f26076800f0f92103c0a980bf005e012401c85b90b7e16cc5a5827300a618b4317863b078631f464c82bb081241cc6474b4b82a600bc64b8e6707862cde7ea8fa28f930ee40768049001e011c3e4840f18c91f260228049008e346c0718153017e00bc6a8846b090a384a126c0a901320b7a076c043009201145bd800f17be03b41268ba1039a038c0a681370cb61f245fb8887899a11023e4c04300922e8444380330f91221e31d804300921f241e1c1ad07851f262078b4a8f8b01b410986168a4300cc1e1c0b900f509360248043206a2fe211ec0b91aa103b607685b9077203b4021804917f22ff4242823d04990e762c69088849b1f542ac83910f9108f6024804317fa011c5de855f238e09c44438bd502df16dc2a140ed808601245fb8bdf01da2fe40ba8ba1099a4712076c04300920ee42468bf8809b0a6c03e400f849a1f1400c816f0a42010c1e1823d008a003c23d8b5719560efc2dc8cae801f148411e83c3084609343e28047008a2d641df8b5b0b7232ac6688b3703aa0e74616840d19ea0dbc2dd8cdf00de0aec13780c1077e00e467886d3029601347ce80ed0752003c1258faa873b16e401680b7073a337c0238cd10152026401c82df0b620a4467e82c30cf90e7605b802d008e334401c801b04de0aec1ce867d198e0a44287823896b72d642118047008a33ec66a8caf0812103c0ea8cf7186601bc1b7802d016e2d6c1d4910f1a0a16dc670826f0576329481a8cc096b702dc037804719aa00e47ce86d3057e33625acc0430846029c0238045007200645b28b5716ba2d6c204840f03aa2d8c59d836f16be2dac28d87610da21b7c1f78491092a2d640d09035038d2d7e021804716ba00e42d785bd16da2d7c8878f9d093d2d6e034806f167610345b145218f8a09341e18043077a08f40538099099a47745ad43c3849a1f1411e80a7013201241e1852119de13348ee8cb890d7093c3c4c14b06020cea290c24d19ba1f12243c2831db10f0e3e283b9047a12bc204848508e612941c8843f096621ac43a85591f7e121c1e1424d8092011c021824d0a422f7c3c485b90b663a243ea85431c291f0635582fe8a4309341dc8b6900861f1411e87c116c2010c2048be1081e2e345f48ddd1cca16bc2de8baf0a422e7a5c6c36f008601145bb81d5008e2eec21180a70072006428d87610da21b7c1f78491092a2e340d085bf036e2f44882827123251f0611e8423049a2da420784090f8a011c0228039077e329c3e08e911a623814646806f03aa11ec05b8cbb1cba33c40a58cec9977011c70280451a62102474880390b6e3a748da82c3221e052c3bf47c1877e09341dc8b691bba16f46e787c10faa085c7df4ca7877e09341dc8b69081e08f402380450072)) (q (ReplayFast.packedGroup 6 0x3202122c1ef01da0efc007814b039a02fc01780e3008e00e42078409048a16e46358e1b0786354420e836f0c7a18e432e80150cce1b2c38c83050eae0ba41f883ef050a1bc2122c06900de319a0f7c0ed077e0ef4007802f031204640ba814b008e0e6405f81ef048a388c12680530b761e346dc424d877a011c07180ab014e18b432c86cb060a1d247108397073610342618e1909220fba122c0bf077a00e41218245049a0c0c7bd83ec8607093401c8243077a00bc071862d0cb21d241cb840d0b7639a46e4806f2221093605f83bf077a00bc071803923463794029820f0c5a18bc32c840d0e923b0c1cb806f0c2d091601c8243077a0efc3c68e6d05560932121c1cd017e038c7d1826f057618b431886591efe1d241cf839b20e907be1de83bf03de090c3c68c9c84870efc1de804704861e347114243835a01a405f802f077200e400d830300a6090c32d863b202201e2121c1cd017e00bc07187570e920914121839707361a020f7c0bf077e0ef401780e3008e00e426a81ef1c460dc46f244d5817e0ef405580a7008e31a462e8f7b0c5a196418284c9193507be05f83b9077a00bc07181ad09aa138c0f7805289c716ec6dc44d5817e0ee41de802f01c600e41b883031f460fb62dd8dc8860706b4181437180d20dc21ccc3bd077e00bc0718047007235fc6d5839918aa01a405b878d1aee0dc610783711ef60e5c86d439987321e346bb4399808e35fc0178039041e10342dd8da71b1e01bc1b790db1f450dc6107826b00d202dc7bd862d0cb23dfc88881370732023c12842d78de611b20c4c0ed05ae062423d8864831303b416b8189001e053c1de8105008a010c3c9817b03da3d4c26a42d781da06241de83bf05ae11ec23e8f2885af003c0c4814f01da0efc1de8105008a010c3c78fbf02f61d6c0f6871709ad062600780ed020a011402182d7031205ec1b8839b0f1d0dc616b8043001e06245d38047178203b401c83710812103c6008b5106de09221b8c043174e221c602418981da0dc48e08641001e038c16b8043180a105c05580a9014e026401c8207034a0fb45f884e30efa0c041ad83410cf202547c88f8308f646ec0c48efb032e2e4a33cc04306e219e4602477d81da0dc48e08043180a003c07182d7082e138c0538099040e0fb432080391f1a19e60ea91de8c83011c0218bc105760b0c5ec85b1181d138e02180c90b762f621f6c06900d62d440dc8b9286e3010c053809905ae081c055840f16a2069421f81ed17d6003c01980e301da0c1432d863b00f602ec1b684d70e2e1b1a16bc043001e053416b8ba68667174c2ed8334823304640078105236d0b5e0a591b2823303b400780450086006c08c8b7701c60ccc5f1841723960b5c0ea847b0c822f441b88033006e2d1c64a8bae86e319e402181190772003c0228b7701c60ccc5f180ed082e0b5c0ea847b09c6196c32983ed2396011c5dd803906e237745d7820f0c2e0dbc5f0840d168e02f48e78f9086e3010c0228b7701c60dc233cc11923a51906021804516ee011c5dd82bb0192474216bc119008603b419982d717c5138e08c804301da0ccc5f1800f008a2ddc071830505ad0fb608c804306662f8c4438b9e8667003c021804502322ddc07180ed081e2d1c019840917c20dbc1f6865b066607548df8be687db011c0218bbb00721f145e343338232010c007804516ee03b407180ab014e04dc23d84c917cd0926019806901c607341e180b90c7a18e432e80150e32092409a411981da0ef41df8119016e0ccc74a840f19190cce08c80c101da0ef42dd85b91cad046607683bf077a011c08c83331bfe3a547bd878d1ba10cce007802f0232014c19985bd0f1a373a199c0ed077e046400780471c0a3e8c2df8e5c823303b41df83bd001e00bc0238045007218bc08c8e051a623a5407184091d220dbc3e28e3a823318bc08c85b90666003c07683bd0c7600bc1f6437188d60dc408b43ed881a0fb46444333801e03b41de80451a5a038c0238dff0c5e00bc01c8e8d06de1f1471b41198c5a1964317800f005e03b40828047008a010c01c81790efa138c1998d9b1a5e38042048757039a038c747841d06de0462271c043001e041402281790efa18b432c862f01da0ef40178047007236646968dff0eae07340718137072e0e6c08cc1190c2d0cce021800f020a01140bc8332860b0754119c47b026d0466124871881db03b40078045009208cc695814f008e37ec08c802f060a3a241e082731d06103c64380b700a618bc31d83ed80f60dc60d2820a860b03b41198049001e0114695814f0b723a0c06180471bf600e41828e8703aa10642dd8e5506e20aec7d191e50c590c1611980490b723a0c2578440846704640768049060a0fb473183ed0232003c07680490182138c0a7864104661ed413782bb0f1a376c812904e84670124119464189c6012432085471926053c0538049008e384c7d1862f0c763d62320c4e3029e030401780490f6a3e8c317863b0f1a324c024807d009a0a546e044e38092011469c43eda06a0462182c5bb009240d42df85468467103c2a3411981da003c0248119046636341f68049060a16ec6d243ed809200bc62880b707da138c31e807a89c70fb40248c51016e011468580e3008e35f408291e7005e0ee4318865500a63dec08b82731aea) (ReplayFast.packedGroup 6 0x24c45418a43181307dc603d0911db930162ef85e314c930060eb80b297ff0b4415a4bfd844a0bfa3ffc00f0ffd2fde2f48eea97d70ad428785c097b712142904bd9896a29b25ebcce5196a13346744bd582fa0f7c0bc4bcd84760ad25e3c47122560bfa420c00f10812f06022804302f645b45ce4bbf82262ed479a8470976b07dc0d74bad83ee36ca5d4c1f911290f8e1f18ba89757044c0fb8cbc97530f342a14ba581e604925d1c5931d752e862f08b978b162e5a5ceccbd19f2133467f4b9b88de173417d4b998eaa19ca5cbc4dd21691cd639a8fbe8367178c08981b2972717a48444b8d9f863efa5c3ca7d0b162a0a5c2c7551f7d0dc60fb837096ff12d45b64b7783ae081a5b8c80f0b162052372c4210dc92db62fa90c696d310748364b658186465224fc069093d1ba606186e896c7075483244e1884a1382310c0c30c412d7e2c5850096b710948864b59858e44025aac0eb1fbd1d9e20e87668ec301043b0475f805a1d7a142c1e305090f0e01983c296a3162c87b4b4f83d23f5a3abc03d0ead1d0605b87408347078c0d14b4d83c63fa25a5c5230c292d1e0cb84a8968b065c5a0c4a7167f176c1a94b3780d601b48454b35886e41ba443c6070cee06c23e4c231054d1f1608282fe8f6b065c22147a98e0612723c6c21904bd1e162a8822d0b1e43023bec2c504c91bc6012823a84a741a412946938bb21512340c4e70a2119e606086148ccf3de402a4615a0d21852320c43b03d2131a30fc21322ed151e6848be48a5717f4272853e8a4b01cc19480f921321772271c4e31e31148660684e3a37a151a26ac11311090c0e0168302834704040d1444388be129a220c5dd06f20fb6278802a873317a47b2860a872f14ac8c34303816e4394029428588663afa124c4f307fe160a08cc0d9041103b60f28362811b029c04c8167036e080a026c5232311003e0238045001e03b40468119049200bc1de83bf1a3e35046a4840f0b7a30f469480b704de16bc6a585230f1a34540268f95231509260228043170104660228043011a04640768249050a40d45b84285877e011414290350b72344a142c3bd008a40d46864249808a0234076800f020a011c0f68249005e0ef41df8153050a071c1818d1d1a8a30ec2dd83c3166e349a181c0450092011c2dc85b3187e34846a68543035a148c3d44285881e054c05f83bf077a011405580a7008e00e468e8d45081a16ec69f8d2700de10741b782bb1f4618b4365871907de073c24884c71a850926007808d008a010c1248b3d035a07b40768105038e221c5bf8043008a011c5b980490b7216cc5c285430a361ea2124c043011a0114207888716fd090e228846c847b115423641ef88aa0b5a0c4c60b1dca1812049c20f1b51023608c833f01da003c08c818903de09240468175008e010c0498887173102e63128fbe812703b40078119031207bc124808d082e05d40a580e30086024c5d191c900de110422181d508f63e4415d85bb1739024e00780ed023206240f78249110e02360ba814b01c602a40218039072e024c05c823d17fe2e945a7806f06de090c04680c517ae16ec7e38c09176a468c28d8037041e187a121c1cd083a01bc07180a90086090c5eb85bb1f8e30245da91a30a36083c3b982bf1799090e0e6836f083a01bc05580a7008600e415d824d048611ec36f8285180d08f60a58175072e024c05c80e30156029c0218039081e2d341818b3e8173011c0218bbf081e2d02049c3b9003a0e4c23580e3008e010c0198093047a2e62049c0770156029c021803901262e945d1836f07320fb45ce9105017207542648ba887db012402380430b7a16dc5d585430a490e6615d82c3173a16dc5d6439787222f6a1b8d0e309ad02e601c8093006601a4071804304861f145cd4093806601a407181cd0172024c1e1430380de10741b781cd0b7e2d1406282bb049a090c23d86df16a60a1682b83ee8493062420481ef023205d40a5800f01c603b4023804300721034142837106060e645df8ba5039a06b405c8521012718f431d865d048604dc049839704910e660f78189023205d42dd888723910c0e0f78189023205d4021830286e3010c0348b4f077616ec5aa4285881a062420481ef023205d4021828500d20c0e5a78887167d0a162068189081207bc08c817501da003c08280a7008600641428ba5173a2cfc20b91c901920c0c0ea81d117522e1c25081c703410c0e0198043008e2e6415d80390cfa0a6c3c68b96850b103420481ef00860a144438b4e850b07340f7814b001e038c0768047008600e40d680b90a4218ec4438243177e0aec5eb424d839a03147c842438cb6090c323424585161a4c88a4243873604da0f7c1ef081e090c0f780ed077e003c0178189023205d40a58047048a360c624878d016e35bc2de8d7904ea45ba122c1ef0b7e090c0f78189023205d4076800f048a02dc0608c4c848b10240ba814b048a0efc01780e3007231346c983710f1a35ca122c3bf005e038c7d1826f057618b431a869f05b2091462b8c530f1a01bc1b79111188d091607183bf005e00e41b882951ae21e346c4424383de03b4007814b048a103c01c8243017e0efc017824d0cb63c4431d863307863dec2df8c830f1a316a126c0ab0072090c1df80e3014e0c143a48397073609242648ca30b7a)))) (q (q (q (ReplayFast.packedGroup 6 0x1812633c5e31725319627285650a2131760fb8cf49877119c0ce84a6979b01dc15a4bc18bca422257ec4b5222e42e257dd12d195d0b5e22982d6925729ec2ad8998913f24b453481f7113712d48a6489594fa2e845414525932e26642c9910288172d140d9c1b312562bec205887d0366007478d83eb112a30ec44f8afd0b820b7416d840d040e0d8c4e482b305d600941c6850d06a601842428edf174a14942ee831711352bf603a8435059e34e244fc54b0aca16b42b4848515f922560d9840b10fa2bec44a801d00ea0fac5e082eb06ae0d4c69c89c9030a346c68e8ba5086a03e45e685c105a210341598225071a0184242817b06ce1b04352870505fe41e4089810d113d2f360128075003a34e421a85bb17992f066618362912b06cc44a8a5d14ca249c0fb84b31eba2e667f1877a912b2bec205887d17320d4c17582f31fae0d8c092809d05b60b2c10382b10b8215a489a8149090a22525ccc40b10fa06cc78d83eb030a103415885bb071a121426284e318fa294257dc1b3003a01d41a682f105e6349244ac33902f222524e4c1a12089102e0d9840b125702bc63248e985c61164776485585d60d641a6440b88160d441a982f105d60d8c16d87f984760ab2205c1b307d606140d0840b10aa30ec2f287f911d2162c57d48e995f23e823fccb07161a2c0425987f890ab319c52e47f98be6216a205c3eb0ff2178c01288e908160b4411d82b300ee215477983670b161b044b7870520f1221e2c58ef28ff331742f1802508160b4411d82b300ee1fe42f48855125624b4259885b8b1618aa42ac1f7210627241b547f9926629dc5c381f709664532205c6f10559082e1a681e1034106ce0d9887d00ea0ff41fc8b41033a066c205838d174a082c2428bc088173fdc0158235055906ce5a0819b033a06141fc83fd0ff206cc2f2807510b6102c3d08d4110aa07dc03b858b110d102e2f280751fee34e401582ad0562086c112807708160d3416785c10a962f5c4ae8f432106272633886c090b7216c589896116163fdc15880771392420c2ad8b98836734fc0d94d418036450269fc01b04761034159487d881616fc15841b380ea0fe45a0819b0ff20674251818507fa3fdc69c802b055a0ac404e821b044a049403b840b16ee0d341ab82cf0b823c142a585e710fa06cc2f28bd712f632ce49e8c91902a3efa5ebc4dd0b163c2428141b3822606cc648857103ee32ca43ec33910f92e665cc8fbe90fb2f5c0898979121e25044bf887d102b0b8c8ec47f9980a1fe45b88b93102d1fe603a83fd07f22d040ce819b0ff20d3440a8c05030a3fdc69c82b1059e01dc20585c10a9634fc841892d1266162c5c64d3f8ce619dc3aa86071f7e2e1a3fcc2f105d61fe40154815950629ec49885e9150620540c2819b1fee0ac403b90830ce61d5443e89989a7b13742c591709a733fdc86880b29a37026c68d49d78abe154c4eb4d35810e34b66968d349a6f32243024d3580ea118c23b8375023a00aa696c07506ea11d40158193038934ae44484ce9a531ce43ba8fb49a4f01d4692c375005522860fc81f71141348605783629a3f134479286009a3b075c1038d1b8342027c01384069a2712d458a46b98d7217a483e4d0d8bbe178453e4c3f987e1812685cc3f1f7d341e3648f429a0b003c42647f98f32205c60487f89097003c4254d038bbe179440b4cfd83c20d8267dc705214933e60138122999f333c7df4cf7810e43140e18105030a0bec66cc5cd0939007600e8cd899eb3f743024cef8bd2021c1f584b30c0a1d4c3ad87050e2e126c268818503da070a672c45519c933b62ad89c899d311541f58ce58966459438387050dea1c4c268846f03da04148624ce38c0a1d4c66786a519c3173417c4cdf8bea183266ec1fd0165336e082818503893346043838719a2336605584069907320c5314cd180ea0e1c203802b013e02bc0c981c50386046c1044ccf85ae1d4a663cf3d206133167df8f2f2061330e0588c64998317a483f8c6a9977069c1b44cb983be03e40d04caf8c0a2e6e3a986a50de62e6a655c5cd08dd329e76b8f33217132968ec8fbe993b421c5da4c9b830a2ed262ec93103ee317264cc1f70369325e8508c6a992b3bbc6354bff844a2ffa649ce571b16133472d4c919986340c2668cfc95f312cc25a8af8991f2c9c22a836d21ce4592644cccf0ea531ae22a9164975b12cc2c98bac8a4329c453e8c6b14d1138e2718520990f17a461ccc3906cd31f622a8c7d20f12efe7718fb491d32efc4bf85e911d1320e53a8c8188aa459463ecf3308d92f6e5ed848509c52bf65d18f671fe6164c25a8afc97472b745888ba3160131ae25e8ff298d312cc58b4beb89663fca5e6c40d17d62f32632c375080d317653a911914d92bee4ae8b0303ee446457d48eb86da23c430048e992fe25e4487855b18b9226e0bc8547113623a463288ea987b114c61e4c67924e296c632c1f7223122566328547112931960bc81f70a8e36045d38d9104de22aa62ec97312fe41e4798860098b7205c40387f9224e42e262bd08b1e7a3eca62ac5ed18a712d4628d0fb0c09313626f85930b01312625a81f7188f41ec7da4c45a0621aec3bd8fb4987b044c61e4c3f91e23d0a61ec5ed215930ee4b08b1315fe3d0c2f68c39a0fa1b0a43dc87b1db9303e7da8a6c9487) (ReplayFast.packedGroup 6 0x3304633858b09ba34f41af8703092e41e430481850acd15f61f585e3172e28bc63382310af92e5e4b58d7f145129fe5cb840b14fd2e5e20585e3172629da5afc5c705f1159e2b38eec94ff178c64a4993a2c606ca3e2c99314fe178c08883eb0366021c8b182b305a208943e2858b192a15f62c589d517ae0d7c2a5855d0e6215f42258aec8f8b2c9c6478c6b03da1c1c8628f2b0f8929fe2f481b3010e0acc1128ce2932704441f581b31326339453b49938bd204441f581b3010e0acc1128c8106d729c44c9858b09ba44fa0d7c11106d62eb45af8375080e111c21a8f1b1ae202bc04f81a507d6081c0d78113042e2cac6538b22835f178c53a89ed150629fc0fb84b3035e368c6d885171b652d7e1b58111175a326c08983eb172e178c5af8c971459326e2f183eb14ea29ec4f684550b1e0d7c3818fb9092d2eb60d281b2972f325c592436b834a06cc2f181111e360fac5cb836b06ea101c04f80af088e10d46b88207175a16341af87030e6235946358b28975b28dc5d68a2e86d72e5c0d281b306d604441f581130bc6319c2c5874506be1d9479587030cea346c11882fd05c2326c1a94d1b98d628ba633c5e3146a2c9c2c68c9498a708c45eb4b97842e0daa5c2c2eb06a621540d0436b834a04441b581b30bc60fac629835f0e0631ac53b456785c20d4a1b5c1a50bc6044478d83eb170a162c26e81b3172e34f43a285910e3e19f463385e90ace178c3b2867506be1c0c39c86c106d6346a2b3c5e305c217542ec873f0a7e11542b38a5086d70d4c0c2836a9a3731ac4f34c678b16178c1af87310e06319a4e4c1a113912e160d285e302223c6c1f581b318a60d7c3818731170a0dd42038447086a35c4633cd6518d629ca5c2ca7108aa2e1424b4c53834a3c6c2c6840b13ce0dd4203809f015e111c21a8d7113d6081c0fb84b31b652e1625e8a68939327241a849278b22170248cc47b18611e862f291588e6712d430547258e4a1d42281c1ed06d1102e2c5858d13d1044661d83fd081604445c28503168a245c4b089270b1a258c3d0807507d617a430287530d4a1ccc6b2895f09ca159463282251af20be401589370b96086448c45038222140c57fcb130bd2314c57f495d977e1d42281c40b02222e146338d1b168a140c4ae4d1b968a245a633cb45124d2e16088840b18ce179468d8b85162616340fb86070d923f444e54b858816346c2f48b8503ee18143ad871709a212d457f486390c614422bec5e50c0e1b2435582f90b9615f46b5c5911aa33d6c2e04d1b943e17a40fb86050eb61c5c26884b51429319e088840b13c6298c5328b858b1a290e2f491569333163c6a0496b8b163502489cd3d0b221d9438b86070d92135c5c6843f0a96346c2e0439d8dee3c82088c39d08162d140888912923317f47dd857c9227244c2f1897f124216343b286f71e4225b2489c5e90c0a1d4c3798bc112261634790896a922717a430287530de63c8448c439d8222102c5a289330bc617a4489839d126106be2a58b8d1f7e16343ae89990d923f42088ca430222044c2058b8503ee06bc57e8b22970b07dc0898afd144d06be2f1858d0c0e1d9433b86f7035e35ac2374a43881604444f781f71506178c2c6914d096a29ba38ac4b5188d044610b81a502221c546338a4303ee2e141c68a5714fe3d7c3ad871717b21342633c58d18cd2e1627285fd05d6128e1a984a30bb91c5608881f70812102c1c6848513c23c0c4f284b509a23adc765871507762e1241bc5e3106d04466a885e3081604445978b23147217cc25a858f0c5504466a881110816362c5a28933124208c42c585e30b2d362e2f18d67963e28d42f984b50b1a18aa6a8c111081635443b88b451acd205640a8edc9acf247c2c78c668ee317a43028b1d0ea212d43b84d518222102c6a8858b18cd35465a285e31aa2246a2cbc74b0e422d42088c40b0222165c10b81130bc62cbc51c8b5f8462163c3e04597881604442cb8b5f0bc6162c6b34d8984622d425afc11316bd361611582fe96bf178c51a858d0e8a1bd485c8b1e8b2f102c10b81118222165c4f649df85a23bca2cbca7b0b1e165a3eec1ed06d91f6e2ac8b8c8b2f178c5c98a82822304442f183eb1b0a162c5cb87450c0e1d543648677168206142cb836b1dba277a33ec55916bd04462f183f907d636142c58b971a7a181c364867716820614088859786d627ba088c2eb069a0d5c42a82c10b1604441b5c1f721060a541b541118fba1f6c87a85971f42420c5da80b50976044433e4d858bc629f44f48d518bd20e72281c58d0bca1d1438f84dd0462140c6a889629b0316442a582d10b8135fe2c68d409afb08c46bcc2e305f135de14b8b508f831f043034d759aca28da6b9c58d0e961cdc6b24d718aca31942a185c10a563da26b7c22518c935ae2288185094d359e30386770226326c5a04d6589be164c2be4d5d81ba0b7a6acc5ed1781216642c86069aa3156c4834cf58bd2181467a875c9a9b181c67ac6ab0d9207dc692836d05c20b4467a82f89a0f341c3034d4b85a20ab26a2c97f0bd218143a88ee31f6a25aa6a1c26906cd35062f48bc09a7f17a430287511dc624a67da89289a4b19dc36481f706a6061484180771a360ac268ec2250565346e168836a99eb08941564cc3896a3e82657c4851c01085e08985e9042e)) (q (ReplayFast.packedGroup 6 0x3c2a2cbcd41101e25e42c7891e8a93066c7fb82b08a43163c3ed425984b20d5c19544618966344a1b5ca2f1afa2a9a087c36b021e118453b8111003a3c6c1f584b30a4221fc043839122c60acc5c385b50b7634b410c8c670a862a02290c36b08c2043c4f7858d022229dc1f583911a1a0d7c3818ed714dd1186088836b021e007478d807507d6148431283910b2e176c2308463080e02c404f80af088e10d48b1834d06c615242dd838b08e601842718af315ea162c52e45978a421894043810f0bca0dac2f3858b056608942cb45e782220e44043801d07d62c9c25982b31a5a3c1478f85e7030a1cde3078fbd0935189629081110bca0dac087801d00ea1cdc2ed8461080e02c405784630c4a1e641b1834c8f33162c2308407086a176c2288f1b07d6152464787988c4b043c0888461080e10d4223836b1e36189450d854913251896088810f06d60fac1c886248f330d7c3d489988e6f179439b83911326162c26e87390e8a1dd44e48799046227dc587c4b31e9527265538a2f10b308c442c4993964e28d455684b30b1a17d431547378bca0fac1758993072225ac312858b09ba1d143a587371aea08c43cc499994ba2ca2312cb27146a1894596496b8bfa13c42ee452182220dac087852110fe17942c587450e3e2d443d3c231045e262a290c10f022221fc08885e506d6043c1f58391164e28d42c6835f0e063b5c58f436b82221e9c0878b0f004a00a420380b1015e25ac4e4808707220acc1c582250bd20dac2908b510e3e2662290ca53132a157c29045498bae174c2a44b0f8222043c00e896b1a6a0444087887f12d52c161758b8501e60d4a4c9c01d05d60d4c0c98d2692df02c4690496b82221e9c1c8840b14851e9e4b5810f0f4e25bc4c9808722c60acc16882251db60d9a4c9c10f02220e446bf85e9190628a24b7c111072225bc496d09d0eaa26622a4c25b0a91110601282f108820d34489c5fd06c5180e2ef86028f4f1e9c475c58b14851e9e08787a6912b07dc47547a7834a04443d3887f87220dd42068407056602c405786f1139121f62ec834c8f4f04441f583911486163451481f72232288a3ccc71f0a0d043e0878371872204420d8cf030a85043e08887b50f32117c25387a70362179443e838b021e255c5cb855d1221043e1f5845f094e06141a0858b0bca1d143b28d3d17421c7c33a82c121062ed4087837116a202f411890d51f9601f243ec1110f6a1e6422f84a70f4e06c451a858d0f6a25ec2f281f711362c7a0d8c18507d627bc4998a7d170e34343a28765112a07dc38f86751aee06c23d3c7990f4e203c08887b51a82162c2c6891a901f17a461f47a78bbe1e6408887b508161e9c49687450eaa17a41c589250ab218023d3c799081604442ef87450eaa117c61d807507d607dc1c58edd1226203c5298a411ebe0bac0d78a788f331e641fc83fd0222117c253819b030a30ec3da807510fa1e9c2f2807507d621fc4bd87ad132521fe2f2807510fe162c6a6487f83ee21fc7fb82b100ee420c33a8f508f4f34345c388171266181c01582f11a491e66088845f094e066c3da879907f20ff422f84a7033630ec3da8cf512d601d43d38ff7005634e415682f1044a0e2c1a6890b12a60d5c2af8cb2913f1d7484e479987f201d444f8799125a3fdc2c584dd0bd20ab4112913f1201264e7fb8d3d055a164411285c10a962f5a44fc5df07f201d41f581f713262c14489889e960b162c6038a4093270bac692834d0c0e0d5c5b88d388367031404941af8bfa1102088c1af03662c4c0d781b30222264c2048a1b161e17ac5828c83a0fa266625987771eb9264e0d781b31616264c5318b13133228724c9c1af03662c4c0d781b30bd2264c676860093271d7436487530e0a1a940d781b314c6044458283eb132521662f28858960f17348b24a5f85aa3bca52ec5931aca3dcc88146258b1a18924e1c5e50e7118962598c668afb189430041b3881204440d78a5d03660fac50d89c3160e2c44259857d18ce163450f4a1b9e3635c421a8387080d270e0d7811107d615f46bf8a1b142e12cc53f87750e0a3b5c50a41b3835e297408881b30b1617941f589c3160e1d943858ed71601270e4e1858b09663e824e1c58b138514062c590f90a01270e2f485e50e8a1d54300855b138506ce08881af14ba2c0c5868d410b1a286467781b2932706cc4c98cf70fbb0b443ee4a5d822206bc52e8f1b07d612cc52f857d06ea278c203858d088e10d46b88c6714c1297e0d7811114ba12cc53285e9180a216c52f4c679aca3dcc53f4c538b1e1ce2361c3670d821b0c38287550c022d7e5918ed71655274e7848500892f163c77741af892e04440d783eb190228b453a89d30456314a4b9c6ab16bd06be08883eb092e06bc4b98c83010e0acc1128ce918a72cac2f48ce292e725cc660897e972f2484629897a8f8b1c7c36144978222125c3e28f1b06ea101c21a84471ae20fac2f18b9718ce178c63584b30e161de453f8a370b1a1d92633ca2f1ae62ca25cbc3eb18ce2e5a647c18506a5319e6608d7f0bd228ac2c98bad9dce18125cbc5e3172e31ac2598cc10e162a043bc8a7e972f279c6b98a7294ff164c2f8860a8f8b15f424b460988aa20da2bec1b30222334404382350565159e17187472135125e3e2811107d629fc2be84550bc6) (ReplayFast.packedGroup 6 0x178c6b38b2e8e4316346948b1e86d735d42f08d7d0f1635646ba85e10c0e1aac39082e105d634e41b585e106be1c0c53a818508aa1374776885918b617d42bc879914891c866ba85e10c0e1aac39c87750f161c845418b2b09663042390cd591aea1e2c2f0835f0e961c843818353030a29d46c48a769afb1ce43ba8fb5144d2d7e2ed8b5e9aef065c1a94d758b1e162c51c4d73896623e26accd2d0bc234a45804d4d8bbe16348788a411ab22a7269ec0c908892cfe1188b3e9a732a0c6be8ab086d7163c2f08a771e0e0daa122c2b9048934d606482bd0d35159e2f785669a5b163c2c58a1c9a43180477491309a3717848444d138be6116425e90ef0c1d33ee0c281c099ef0bcc1a94cf585aa46aa655c4b306a6061431585c50931316e2f18c5a970f1d145c386f51955316e2598c5a8f3308c43cc46e789661b9a677cf4b19db3cfc6bc48f5896612d447a4ce9822212a25afc19716be427a4f2c88513c922ae11688aa82af055c0ae81c099cb012480a4ce386fa0eda5ebc5e117ad3346166917c996717b48404ca78aca2c42651c7030931326e189834c991332242554c978be22b8a64ac09f0991323e39c87750c15316e39c87750c2130fe166825e982328e430785c705f208ac4ee4ba39e4e18125cec4e521a52cfe30386ab05f2171c8444a7588aa4492461c8c30aa615544da48c395b2157c4e348af85e20d32426c2e30bde0c1a422c5e91759210616a83669007296454085571335096612c878b968a065c43f84c907f2151e59f84aa888312145d18b1284b313041c8838d090a0e1c12c844110060bac2a390f30ffe0d343c58c109007110408284c10722044412c838d090a200c457884c9007316c401454782220bac1a98193036e048c64a8043008a0602220c259071a0e1c1c88bb508821ffc5fe8c110a8e0d343c5c3170f15110612c838d08821ffc2a3c391071a12141c388411099110653a84c10722044412c838d090a0bac42a83530882323c4228c9488830e441c38bb505d60d4c0c98469069a0d5c42a84c102220e343ff81c7192a3044220840f00ca050c1d984e30a8e230a53ac391071a12141c3850f04b2130408885650b7216ec1d98411226a320c7378c0b1d6e3b2c6f383bd04ea263a52ececd1b5e1334768478b804a11a453a433b97fa0d3212cc391071a121412c8a5d0676213400c8043008a0264053800f024608242a3878a909b30fc260839102220e341c38bfd182200942758469024617744268b850bfe218c0c78219069a11047eb80b1172f3c542a14a5d84b213041c88111071a121445780a701520d8c6828351069a211417087db8bd21f6a457c38d070e210452e8c11067222ba52ec0730142028c1b18350915f0bc464d83531946432c0c0484d870e15942dc85ff082229d40388c1090832ed45fe835321960ce45cb425989820e441c68485109a096400c8099014e048c10481c7081e2e74420800f021a1e2a12cc84d05d643cc260839102220e1c608802502460cfc1c682eb170a063c64781c700ca00940a1838708d206bc1d984c104b229744578862991f06e4104844d082122be24281c7081e3f1c2e084e30b22151c45788e311ce15547b34a5d8b7216b421e8411010602ca426c2eb09820e44088838d090a3254024884b06a621140dd8411087e16e42d9852b001e211c421884d0b262972422c185008a010c0bd81b9001e10444218845087e323a64ac2eb21e60e1c64a8c111dfa29d464b82eb21e60e1c6088a751936328c1a683290301328e1a981bb07b6104264dc1b706a53256175838d070e2ed4608802509d611a42ee8c95192f0c5c1a64c9585d60d341948b9782fe2e5c0304c8f9fa612c467d4c8988661322641c4b50966299a5c2cb85069e076c0e04b8d8bbe2e32633c07306a130fe04b80a104124482608cbfd0056064c1a94bfd85e20bcc0154bb580e601c40e24b9783fe071c065817a970f179479d4b8583820714066820896e3117c3da819716bf12ac219887f09912a9e2f4914694eb0bc427585dc94bb12d469591e2943746ac30649c984560be24ccc10517f9264e2a28541125710e478a487f83d20d4242cc35f0e0612cc8b285c50c551f6e08291468f5312d41cc47998bca1d143a58f2b0d320bf41538077226d1cde08281ed03811b0e1158d788c4b17bc5e045e78e72165e360836c8a430a6c17f44979f7e3bac3a985cb23ad0dc66448fbe821f12cc315401d8a42043c08883eb06e2125c53a8a7b1a1a165c4f684b310fe044408789ed0a422a0c00e81a5010e458c15985b505ba16ec1c58d2d125601841068219194638a47278c111daa0b0c7f345978b1e0d7c3818ed714d9125e0888521092e21fc24b8087022214841b8810f003a3c6c2cb8b2b165e12cc15982b10b6a16ec1c58d2d13ba2bdc10c855d0a8638a475e91af1661165e24b8087022214841b8810f003a0fac2f4838b1a5a0bc4158835305a206142cb85e709661cda2f3caeb0ab21b0a24bc371021e14842f283eb092e17a46a085970b1e320c516449794722d7c24b8b2e8b2f17a46418b248a9317948534521821e044422f87b5094e0e2c42583f907fa30ec03a8391081a00ac17885490b2e27b453d8a831a1a148452b459788be179c4b58597165e28e4558858f10b1179e2cb8b2f14722bdc598858f0462))) (q (q (ReplayFast.packedGroup 6 0x110601480b10b4e3c546b8428f846e00a410c828f0553174c4c9428f881e17042c882370432086c012801b044a44d4038828f12d614dc4c041a3872212120abc5fd0cf6177203bc39100ed046e25a8ac680ef046c0d18291081a40dc5e882d1019e0b7c1c380a901620adc16482c5058e0ec40ab8225090a103c1d8913509c601dc75482a90882282c57b42a98bd2230c30287530d2e1bcc154858d08da114c572415780e2144443185d90ba2055c19c84851d363a6471c8e851d1e0dbc28b85790dc92f4608d81a3081e17042069037070e461c2c8840f226a1214271884515ee2b74505caf50bc61aca08dc5bb081a143c0d1811b06ba0ce45054ac386720d74550c4851cf1282e7198dcd0526394a4fccbd1175e467c6db411b8722046a285c22b05aa0a8a08dc50b00e2046c02383870cf627e419382cb0bba33f41b0826103d20094254846893f3068c28784851cbe375c1498e3c930f20dc236858d0df22a0c4ee8ad50d5623ae1158fb290970cc4186c0fd0bb9046e08d80710346142c2878387081e12147aa83b30a9644d481b89f9108e0cfc1868317062a088c2ee802b08a2119c77e81011b1e07f41b085ad056e2a844758af9199e261c561411b834612141c3850f0a1644d40388d7713f20cfc423867b044600ac08d813d1b1e0cd40dc85d30205211e681800f108e1acc42549f99cb2374c1498e38930f261c11589dd050626ca4c3ca4b05062a0a0d1c087081e068c16880cf05be0e441c380b113f2282a4c1c9830abe261a505c3b1226a2f6c5054cdd87760f045ef4a0b941e261450985f10aaa15f20abccdd066a0cfc07c815693f316ec0d1c40d0345261e2a9898693c3284c4c1ca370aae262a0d1c0870346103c2e0839113c1260619c8d8b176e26044c18815131527862c8840f226a278428882370052461c24284e31412284c25a818893c3103c89a85d709b213a427391871afe129424284e3141227845038a0b13f217cc22c8d90834710340d14bf18b5a161233dc2ed1b19068e2d680870fc635dc287850b0a9644d403884f7081e0e441c384850cf6068c5f881b9037605ec0c180f921960c7418883190056463c2ee4bf1895234cc5f883389a671b9c74b4bf18602052c0ab8bf1061a0c5c2ee84511b2e364c6678af8834744d469981b90376068c0bd818321960c7418885dc8cf70cfc71c8be51cb2374c7478e9b058200c413a85790cf534ce89a8f551cf20cfc19c815702960c045f8cdd71d4e2fc472f8d631a66032401882751f01365e7f98d92940328042c98a029b2728e451b8a0513de287c26f85f11b230b942f285ce9b1f04f40bd4d778b5a42aa5e8cd7717a13636177802a9b172fa47448e5d1d2a38141de826f1ece27026c4c2cd04c135fe21d84c9015a16aa0c4c5e9031133c601f8cf09afb16ec1564c0b896a2c62561c4b3096a320c58c8cc5158523ae7698de71cde3b1475b8e2518163b2c210852304d203044754d7784ea09a45dd4c8b8b6a0ab25b4cc8b1cb23a3c7008e8517ca02ec28d802d16d1359e5f48d599cba09bc702418d831a046c0fe81be9aa7116425e8f569a9b118c015811d08ed346e2a9898e8c23184488184b316513456043841086072f941818c8a9193232425e88c697a337cc8cf8bd095772ae425e8aba8d631ac43bb4ced81ea03dc2ee45fb8bd217ea670c09f015e082266ec2ef065907fe0ff8cdc998f076c1b04bb7976e37cc1398bd08ebf12142718c0d0ebe3282661ccc71f6533060c28fa8995733b466f4ca38aaa3efa62dc5ff0bb9314623384a6976f09c413d8bba96bf139c2c285b522c5125e11884968fc7003c3f14aa19b7637a46f08de31aa634545db8dcb1bb60aec29181d10c4123ae1de861491d317c459047eb813a026c1b147db8be635623b8c2c706c51c862fe85408c4b1aac670460b99460d7a2fdc5f30bea2a822b9d1a90c190dae2f984bd08b243bc305425984b20dac2b98771165d15ce2fd836b04b21f6c5af82eb0ae618942c687eb0fda0e145fe45738bbe290c390858d143227c45118a2908a633042b985668fb717ec6bb8a430b1a1e662f486e718a11cde39b87148c4b0bac3908cc30c4a2a72390cd4d13d117ee1b58259146a29f42f2872086d70dac2fd879911d21f6c17582e10bd223ac302858f0ea228b44fa8ee3161d23ae2f086070d560be41188d1a8fb70b842ed819709561f6c6b348e98f3217ec6ba8c5b14711e662fd85e1150632ac4f645fb91d61e6426e858b06d60bac2f08d7d13ee289c2fd8b5f11d228ba6bec79909ba162c2f082311ffd359e20681c487db13bc1f64d599dc612f43074d39897a43ea69bc2f9030a279e2e6849886d7279c496836a9a4317846554d1b8c4a27d2674c58f18b52cfe2f08b3e9783031c3224b938bd231425b8c5e11725279e1b589e70bd233a45b88bc113ce163c6a0836a99d30dac2f489e719d2346c5e0ca2d0b162f0268dc58f1a3533a61b585e9032e33a46a0858b144a12d469084ff1fe5348687e87371a6d33a62c781970bd2178431584af19d1279e1b585e11aee279c655c58f17252d4689e8b5098b71784608c231148b1d1442cc71f1e560be42e5850686d70dac6ba85e106be1c0c65547999aea17846948a6e86d70dac6ba85e116e234a458c478b8b1634823a5c4b3164d0dae1b58259161a) (ReplayFast.packedGroup 6 0x38023d1c7a3213e20ba22ec0e308ba12024fec6b709bd27b60c38fd293d7044c89c49e581de038c2374861896a12cc43049e3896a21924f0c2e50c3526ae86d8056930f0bac1a6498390fa16124c0c53b1b1114860a6852092d7179468648898bbe3eda3bfc03d1f19186603586188e9300f43bf45978a463e240264521839a343a150c15116ca0ef478887490022000c82f429f8a420a7c15085968a431ce43a286c11e5614841b648478bc2314a413c4cf1112183a401c1131e991ffe84886008fc70b2487f475f83ee1342393c07300ea12aa334c3170bb9131e334862e880f17a447443038bfa151208ecbfd023901de1c8807683230b6c158411d88c60474015411189d608d42884077832201dc1588191022216fc1818f031a290c0e2df85b51ae104460c8807702220acc1818ce1056208d408c85bf16be029c0ee8d151a4e0e1c62884068607071c0e180f3024504460c88077056201dc0c88111056616ec26282250e4e052c14881a5070e16fc24283b30ebe0c0c40184c7198236a2393c1910e4e01dc1584727832201dc08882b3046a052c2878387076613141128291034a12142df83031a2a1d7c2718da907d601d4461818518fa1c9c0ca802b0ffe3ea44134727956a3ea452846b3888e459a088c14b032201dc5af84850d660ac414881a50b7e0c0c0888d148d6701dc1598190822304441428da8860716ec262911d1d322f9418182731c01184625a8f9a854b0a0c15245259a122e7c8dc8b6089bf0b941a244c795a62adc2ab89b2838308ac0e0445585260d9a0c8c3910321090e1a285c70c1d064626382590a4a064463284e5070e32f411b8219055225ac56141918486131c12c807709be09646028191108e1f8c2e68986832309644c084550c220fac2088447130e114425584a50322132226fc9e109bd1846602861115021acc54146118c2216341af87450e623cac6b28fb315a518464ee81c115a9137e50289ef131628dc51c85f109be164c30687750eee1dec35287270d923ecc6a185268a4b159412184c704b218442924847939608ac53246118c2230143f185cd130e2c4c3598ca68fc7211c11587e2908f26cc88d89dc8c2330144c089870b9a184417c87e39496446c54146118d561a9430386c10b1a21044ee4525980a281450f89ef146e28e417285f109be173c2298a2688ab26044c384551aed131e12184e717e240dc28883eb0802089465e85850b3e16442638a0f13c2282a263c353030a18442638cf5139631f44ea44c7943e31f45174441a306170214bc4c7050a0a3e0f4834e8487211c6438077048631942728387195a32f411b801b004208641478411088e0f6c14b848513263c546fb8b68852f0aa46cb428f98ca08dc10c8d9f0361090e84e87511dc617a412184af0c1d090e22088c3052e42743a986f3051e090c252428f9b4e211c14b8c5122a6110414782590fc642743ae86c90ea23b8c3a986a506ea218c112852488832e9c14b909d0ea23b8c3a986a5108e369c12c8c8700ee260c25284850bae3b44220851113fa08944d54983908e321c03b89831b4e096414b8c510fc6454c423837510c6089484e87511dc61d4c3528ff313fa26ae7d989e310890a5e6438077135642743a986f3118608f414786a5090a0a5c112846d0b9a114c17c8a669357321c6d3884700ee27b44c1c485088339c465082951c990a3e4c1828f08810a5e4f28e3118fe0a5c6e54525908214947d98fb5135527964f28293053631da4f2cc5f052a37124f1c9eb181d211e2b28da70a9601dc4f18fbf0eba1b243a986f30d4a09641b481ed038e211c0828d3308e236124f1c2590a963fcc7df875d0d9227f41b481ed038e04148a489e513c527b67df87511dc63fcc2598a2b145a440a423c1c7020a3efc3a986a5108a211c50089ed1f6627aa6d4c1c31fb207126d3cc8717e240dc2048da18b82367e2c8884497e3139c5f84d99812e028c16f4c8785a2321a6cbc1af0672121474c4d938b7e10426c8c4af172531460ca8c509b0b26a46c28a469b1b167c2c24a0f8c221dd43bd87050d9221045074d8b891e0cf473c4d7f83be050a65ec21b046d32b60128236974f12bc7f94b67974e32f45b381511959343e0718136974f2e9c5c081531a1d2e9e0a6814f174d35f62bc828c9aef29dc5178acb0dca2caa6b1c6a705f128b65168593145530162f28c0491d317cc4744d339f7e1d7436483670ea23b8c4208293198a1492681c2cb04c133f616785aa908f3efc1b887510eba3b8c36488410a491f8e42387e293fb12d44fe49819302287a4f6ca011f6627b2635c5f5216d302e23d900e97a312cc60547098e121a641514a0f939631ac4ea4a0b9ece18443ba877b0d4a1c143648a0b05f23ecc2e691651595282e4f788411335070642090c91f6504766a6811d0326040c0e0815f170914de6978be51cb238043308d9a8883260c4c2428f8aaa283a03bc077010e0964206903683fb3fcc4e041eb8a1e35f20d1c18f06b207f409f81ea80ef14dc041840d03460a3c148840f00ee319427285650a2644d403882370036086422082df0b82169405981c91e2a264c2fe83391cb23a3c74c8be51d0a380415d876c93032b045898a650dcb0a0c6614537851e0a4403b876318c90a3e043840f00ee13942b28c65046e020c22082df051d)) (q (ReplayFast.packedGroup 6 0x220c63f888b104a029405180a1002e025c039854b14021f642a185911696223c2c584dd055e0d8c1aa81bf19be40743ba8df90e3a09b428342af8baa1a4a0dfc8250bea028c050807100e60d942b981ed037e310c3d8422d91061f642a8888b169608b405180a10c960d82116c88f0fb2220c0388073231a20fc6278727055e1fdc16a822d050636fa393c0a3012e01c4371c2b305bd0fbe1f78c9d1115192e0399042899701d42c443ef8146028443a89130dc2132c1f787270dc613b4289807500e2019c039888f10d211f423d8c0316a62e545e7841d06de15e40e88c130a662f0c15f864b104d1b8e2a5854510ea329c37084cb10f212cc5f346e180ea01cc5c884a887df029405084c910ea01d4039854b07de2e2c5e58b75179e125437043ef8dc621d4050801f07de052403a831517c11b86050801f029201d403983250606175c256887887df1c9c28983ef10ea144c39380a1003e01cc59e86d71eea1b840a44b3d86de107428980a1003e0ea40a48315096a2f9a370c301064a187c5c4849517850fbe1b7841d00460fbc3708f9d07460ee45de83928dc7144c393807500e2008c0398b6f167a2e0c5be84950846074c1b783ef0dc21b8c7ce8f83074645fc1dc8b5717022ec623a83928c97010405e864a9723029405084c890eb220c01087d9103608ec1178bb08e4f152c5d98bdf10ea2e4439384cb814a02842654b91814602842e985d70a8a2e445f64ca7814602845c8c31306c521d60398b9100ea21d25d9cbb3193b220c63fc5510fb12ef6835887890eb12a443a887897671f44051802104c22ef4136823b176531f6014802705e9067e01384650956067c252467d8ab219f263bc2c706a607840594c5f805606741a84c5380ea40da2b9c57306d1041e0838368988312bc8544c0f8e3a2fd68eb85cb0a092fce2508efa97e314142e582f8977f18b40294ba7810a0ad25cfc01d0949274e2c589d28fff17bc3ff4b7b8b22478a5b9c963021a24ca5b4c141004a099a5b2cd4b06cd212e196833103ca212c0a147e388761f8a5b0c401168d0a3e0f1828e892f17a42c784968cfb43e433e4b4b89da3632561c59f20c12ad6739851b1bf12a9e2128b4a94cf02dc02b46b58d6a3b62515ca2b1baa39741348e04945728ac13b826d1be528ae6e382711b6d20b64168e1b1d5e148c764482d905a383c28b8e1c905b146c28c8eb08ffb1ff44164a0f93b2266c118898a941708ac1168a7c9403453c0594861806221824fec27b00b52796018805493c72f940a88d2e92a300b403c489d81d604da43acbfb092a2fd2432c4910341218613a8052878b0f141d7485d86de10741d14851805a01520cfc1e3033d210e036806b188120ee20d829b1a69205e06b9058900f07e445147db83b208223eac4b312a11ed604482228f5b03e46bf437b88620dec1db47ab801a004c3b947a3896a07e40fb889c88b716342ce430b807a00fc18540158cba005422d8d0e859b0b3413247938ea23b822b3c5e50acd13ee22985e50ace13ec40a478f9f9235e23c1c25b046d1e06658860e8eaf16447b3473d8c4e427237fc04b176e3562341c5230a323a2233cc2bb0cf1199e0eb819e8c930dbc20e804100de074432786470d063e6431d83ef0516061c03f44b9807619220c5c02f01ca069c05f818b098e0152240c0d7008607a439e4167883a0dbc1d04129878a40ca090c0e50396062a08ac1d5203d041e4fe86c081573d3489590b8814f030402b408d817e1d5c0178666801f029c62a800e807342743ae86c91e8d003e04680a7100e42743ae86c9001e3d1c3c7400fa13a1d74364800f10861e040248047008a010c01c814b0906214457d8107022a2e4c25d84b906d221141b381fb057a3e443698f9d0c6201545b98b5b16f5029e4328121025202ac05384c913c6052c0538099008a08248d881f9197e053c6884121803204a40a581230242041405580a70992205c0b3883b1e9a2efc35141678f6a21d43ed8f48825302343c98129020a22140b341298f26023405580a70992003c05480a70092010c4f18783102e34142f9848310ba04a424081cd03f61e8c37f830119de46b41b1882704d20aec7518a0117e51bfe682848310ba114c2f987830faa3ed441387750eee1dec37986ff0d920d9c16989e508fe105c3bf47a3808e010c5058bc319a60c040178055020e447a240c4530be628ac2404167941e2172046c167213a1d447718fb502ce42743a986f30bd2023405580a7099202640228043100e2e4c43087ab10a21eb43c78b67021a080c680846f034a11443d147ada13a1d7436480450086140c0bd4167811a02ac05384c910ca011402184b52376351c67f814f0f2605ec0f68c46825312d426882d70e250236082808d025212d45c9888510b904a60468105100e214457d8864811b02344308b930156029c26491bb0132011409487931a8e05443d641298156029c2648e97023e02ac05384c902ce04a23d6c2091b59023605580a70992299c8dd845f094e01145c9808d0f5a423c0db8d470f2605446d6408d834a3a5c0468129825236b2533c45f0156029c26484a7030a041425a880714ce21942f48c9c94cf117c25a87a305ca2a9c4f14a2d88a611fc515c2d70df9283e2418d04941702a4053804706c63832500c4170ed120be74c8e850a36) (ReplayFast.packedGroup 6 0x2d404d86590d9e00c4289806d16ea30a4374874300221da404782c1184e30d42998539061a305c0a8847b026a30c41808b4e861b0c940a480fb06191da601d87690e32305c0e58c19184e0c948654b75813e10568378c2e857f03746168415016a035459d80dd185a036460d82bf183e02745bc8c2916ea09825bcc0d91836035459d80dd185a02d404f809b054211ec2648c3096eb00a404f83b6882b105420b8c2b06f630a215fc06d02a20afc13591970ed20c045b7c4190836309c6188b4f18692da60a581511147050460b428b85720a4c7f5828a82b711ec45140c983aa074c0e78c171832306c0ad80c916752d761e68c2e96af07a42644b53984a3e1460e43d387a630ba5a4c51b0b6316c46194b3f808603540594b3d82ba3092553c2bf184128ae21784c88d4343b420b841918521a846184a0186f200aa4e7cc250632305a4e4c4cd186105860e681cb182e30640b087ac923330bc3f6902e922730bc1dc87ed00c51f362668c1a819321a40208c23019209d401880570c5a3dfc4898c1f0576083c398824f186a0c0421d8435186230ac88481d503a61f3460b491390d2308c06482750062015c31a869f0c5a1b3c48985130fe230d421d8435186230ac0b3847b182e30bc0af84b716d11fc6611827501920af43f882d892273fb4615843501da30d2451c149182d227e78a809f00c1223e77f89188903108c2408c309107076c08c48758186015a434c3bd109305c459d48358526401a2b0c2cb184d12de18c8c2481db0ef421287431fda0e9c2b08c2b096e03b4618482982c63bd234ac2c10d2920961898c24902701b48d048018392073c3f9c37f18611cb612a876f1efe00045df459781ae165c1dc806082e305c46124597884a0f9c396859706de43821f3c27104de30cc59d87b907ce30b23dcc45b18661cc459d8c250f7230ba3f6c17718491cc606482c304de0ef4553472f8b5e30ca240c41d082e30ac61680750901158e28c82711f161a1435e85630af21cc461545638d9a109c396851904e20aec12886850e5e2e4c2b1473b85761dcc396c21318411b9628c872d0dc91cc62048d808e5b00040058f768e5701bc20a8ff88d43077421b84c88c8b309c219808b011e072467e83610ada0d042228c2120aa1baa076c285183207446138c1705960c940764561801a0af406484170082191222dc45b04e209dc6128c1f183a13867c28c2688b71a8428b83bb057a032420b804116660b6439583a30dae3e74396870f0ac2158c270845b108e0d7c3ba87310f221b4c25d8f5c8e570af406486a105b2145c1dd84170082003439583a70dae3e74396870f0da6158c22d84bb1f411cae00682bd01921a8416c8517082e0104599872b0e761b4c22d87ec8e57004c15e80c90d420b641488517077619fc39582510ac2307c27b8f9f183a1fc61498c208fdb07c425b914c8d430eec20b86a10dde34f23ecc1470fa330940b28c2e8f9b432c60c47bd9efa05860b08c248f7305dc1f4439787920e5a3d9c841219227223d8c0c50d391e3e0bb833e8e4f109c38c46ff816e448a372c2c304e63fe2371c439076d1b16590855b139d1a4e7e684448d13109c3b4464980220e82136c26d1baa38141358be884db1924139826d175d19266db8279177518361a981e106990436451895f021a24ba2f3cbb71acd15ce136827317710d560fc81f711210a260bb8816837f469c0df8b6b04de33520dfc1bf04e22d72116c5f3192d005e00b822d0bce13dc2b983550fa2319411287b9014617a43de8cc31f661a8c771860d0ae20a222b9c017045a157c32485730147028c050864b06c6319a324c0170abe179c11686890c920e344004689871a2122324cc65044a3ecc355889e8bcf005c2aa822d0aa60e343df422d802e08b42ad87b9002e08b42ad91430f6615342f38b3e8bf308c437245e78b16163c3f98b4b0fe108b62f3822d0c9620d2116c8130f9a008411d81c1045a1fb22f3c7cd004208ec051809700e2152c12f83390dc628aa2b9c38d10510fbe0508097040d0d6e1c8838d091d0d563e98c530f990a262ef91330f790a1e2ef85e684fb2e647a5401784fa005c052802308963c5213ec07500e21042116c071056506fe139827b199502ee2ea85d90a7d005e3ec822d111e02ec139803b014a028c0508017012e01d4038806700e609f450081bf107e353c1ad8df11aae318c7058d191c120a2414380b7005a0744075841d22a106fe2a580bb04fa0d5400b80a1014a025c0518a0100e60d4c15781be86ab005c05080a5012e028c50087d905be0ce437f427d817601cc13e918d107e1f6413c827b10360a0e8158fb284fb028c0508073209108b662988830aa22d2c44540bb8fb202ec116888b0aae0e3442740bb845a319411280bb0a961394181828305a209043ec827d0d121b141b3428380e2008463282b1046d02ee2a580bb0506029405180a1002e025c50085b50a850a0e05d8d99037f01c4412888b0fb2206c2fc824705c60acc18382250f1d02ee05d80a301420d8a05dc22d18a601d40388073037e223c6338d4f107e2fb45c78bc916922fbc5e98b79050e0a0c14480bb0c9106fe633883f002e02840528097014628042a58341037e222c19c8ab4837f025c7be8017014202940518a010a8616440df901d02da39e2116c3ef045a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c619400b81821cac18a80b10c42009c0058c31084e013459d81291852106c289851907aa0ec220dc0c110263082094c7b90b2e30b201fc05b07723c52005c00b0836109461681291851002e01f80c10e560c5407c8c1900d603f407d8621004e19347ba800b184d013639580f9183201ac31083150162009c000804d1852148c3b783010fb101361db8f150a260ee47fc400b8162027461082130f7a013459d800b18511cae18a80b1013a03e460c80fd01f6009c00c801f000202440e981cb1862306c6138eff02e22d641658c351676308c60f826f001630a43988c2d051230ba005c001001630cc78783b6862b309c0008363062a3092372c00104e209cc6118b3f167514f600c801f000202d400880b3085e30b229ac5350a7a1772310c621056e009412f804f0c4104ee09d8f1302cd1b361de891316751af65b18c168c432a9c60f437b83aa074c0e78c171832306c07c8001167a050a006c029076e0dec37183b3086e30ac61a806f0dca307c35e8c210582086460e8c31002230cc3668b3b04f200c400681d5182e188461346cd8d9a30c2372c43718621af461984bb16761b360b887cc8977146425d46bd87a230ba34dc5791841198e0008771184d029e13780a6896f052c1044415859e0f660008362874b0b247d7428982be3e92119c261184208341608d7c828b01b4149869a822b0dcc81440118186031c08a4001800230b435e8c1b184e07a44e4400180022cec1448c248003004461983d900020ebc6144001984e078460c806b03d230c40f28c17046600446198001183e0724211847b19e212da008c011017e1b32008c001183e09cc0a28c29077e309c11980111ef2016a119c1db03ca306c0a88c16828b02bc20a413984e60b0c37241379862108c614841f18562d74781400d87820032060c0c5018204564248c1a802307240f281e103d2305c86e8233186100060088000811f16dc61640018e56000200dc53104c100063668c17000230ba006c4190971000659d800d017e05440008c35074a086460e803100a618b432c8c270392078404790dd026d000659d8151017e00340e4888f0036045400080030fd904560a2800d017e006c7c08c1903c2309a006c09b022a305c09c87bd001904e604d814b027216c67be8b3a8273045460b80ad028a30d461285b106321e3208ac0ad02720c043958b3b001a05140a88051186a306c2d881d703ba086488990dd186226042898c29022a11ec21186630db20e9a09cc09b015a097c10c813902963df459d81450b6230d209cc09b02720032395c09b027112de2de8c2282731da4612400d815a0034132804f96ea3092006c00d182e00460f28c26801b12dc619852d186a14c4614842516760044006872a80230ce4612400d985211ec61a851303920c0409c86630db2185c1d4804f001a00443f6c77f0582308225bcb3b015a09e460e8c2516ea1e321d2c0ad04c214b461989811852097c1808513039230bc1d2902f16760efc5be8c31084612dc60b847b0c2e1d267898138874b02b412f813f182e0e9423d872b96fa30c21d2c0ad04be04fc60b8c330602098428981c90272198c78886d90c661fb459d83bf00b2001c1d245b1983a09e413a85b0828b30bc0a5814518660f742464145984a30bc447814b015a1d2460f872b182e0c640a2488f884a106c2108c29185a30ac1e68f028e9309cc16181c90e56305c0ec8c1b017e1b941dc83bf078230a41d78c2c8e570544366cc1b0d7b076c613461788f60e9a00dc5910602026c056825f04ca08646108c1d00da0b04613861700362cea344c4151851158e180825e8017012400b80b3056e0b2c1638c21183e308c109800b04a21a142b186bd07821b34616857921c112ee1618273086e10ac2188c31185a30ac1e080c309761caa310c025064a2e0a30bc1db03d2306c3448c308037018400d83cb1851006e03083b91efa308461a82c100da096c10c82cb004a0084289842500360e9c30b8b83182d185e36a8f11029605c460d81cd0e9204dc06280c721ba308c61681e108923fd200dc0251706305c00d847b03d230c2098cc1708f630c412d82cb03d20d8a00dcc1d182e30bc23d8c31041a008400d80b3085a10cc6168c2b02622cec3f68f7c82630dbc02080311fda188436881310c2d023e6108219183a008400d8b8b0a76023c4478c289717308410c8c1d0052008400d86e3185211ec618843b1dfe07a415f86911456037a5c4c2c1186a0ae4611808f057d2e0e0f281489703005c61082b90582308c61a80dd085e3fd24f2c301082e030c4f2862d1efe094c5ba8c1e84a70efc139851b04a527961de80c3029627f402d89e5184609cc60e8c1f16ea3da25bec1e9184d2de60a58135185e07340ba8c1a96eb0c4c61347699efa05dc6174289851230ba0a2c25f004a0512374c87504f2307461283191ed1197e02383230bba0de407e846308d10f561ea8c328b6316c4611400b802e146c28c8c29202e30d2004c0090016197a0b0c2cb0f72307a047c06d0a7630a4020852d186602d404f809b013a025c0478b3b01ae034c59f8c2d1836308c20b82b9052609dc0b0869a811f14ec614852d186602d401883bf04f2015c3168635011e1a7c611853385720a4c16c408f81ba30b40478417083630a429d8c34811f036460d80dd185a) (ReplayFast.packedGroup 6 0x344a053c4210af21b7461180a70a261672053c2cb0d16444c3be8233183a0c941488c17057e0b7a01fc3bf2199007e0e791088033002c09b401381ba0e92005c00108261322004c03f185204a460c8009084610746188285185500260948c190016305c31080e10032007c0008009186204cc0b0820f186a0f4c21d80b3002630b4876900301ae306c6118b3b02a20932009c0130426306a009c25702c2083c61a83d3001230c41408133062a307c01f8c290016305c01e86210032007c0b887e310d22cec611902300261b5c36c8f750c6e029c095805a802700fc6148315183e21a400f8019041e30d40048c310fc6308c12b8171167619e4289800b182e188401e813302c20a041e9902302ce0e8461580130c89095e1078c35062a307c0048c310032007c1098c1b02e21f8c59d826f1845084e0b083d3001230c41408133007e30a40058c170c4203840e682a11f22165c59d420f801230c40b08281026604a460c803f1852002c60b862101c2006400f8001041e308c8018c2d0426306c0e682a116762cfc06a84331efa30ac0a5806f1f21084e0b08009186200640948c19041e308c8018c2d02660c5460f8621007e30a4291801f21fe21a42198b5b18561b5c387869b0b39083e01f8c29062a307c29180091862058414081330016305c3108019003e0f9c10781cd183605c48338b3b0e6230b20b0c133062a307c01f8c29083630d42918c27058e308c61083e702c23e2c61686850db2443c8704133801230c40998011018230b43958c22826700fc614800b182e0c5460f8009186204a460c80e10032007c10981cd0266306c0b8841516760eac61a8c2b0a460dbc12b9067185a1cc43a18c230daa43fc7888ce116f2309212bc0b10d21084e18a8c1f007e30a46138257058e0b3c6118c21186a01b4109852307ce464212bc25706020f646134257984e00fc6148c2f062a307c0048c310032007c00085630b6230d41e9843b1456105477f82571692246406f42578016305c31080e10efe052c01e86d30cfe3e7418a8c1f007e30a400f876f04ae1b940098c33074601441f48b3a8b63158c18a8c1f001230c40948c19007e30a40058c17007a188407080190a4616c4369877f0ede3e7433f814b07ce095c611801320060e8c61683bd1e3a2cea2d8c009186204a460c8019003e00040378c2b0866128478b80b28ac70024618812918320004058856300de3afc61545638ac6308c04e8315183e002c60b803d0c420384369877f0cfe052c6108f6f04de16c22b1c315183e00fc614800b182e00f431082c9186a3084291806d1ee2187a20ac43b0d210eae2198bf28503006400f8001016a0044059842d185900260128009183e309c16585630012307c61382cb0016305c0ea803f185211ec31080e105020f4c7d54281804a0eac2898260801300243268c2680130a04611803f1852105461a8523009a002c60b81d508f6188407083ab00123eaa326c2811846013400091448a7b052c08c441587a60a0461182c90a7a002c60b81d5007e30a423d862101c23eac1808415184d165e0a5902f185d120629183e7041d0a06060828107a701b461042818016305c31081d5184a00fc614847b01c23e443c48faa841f41dc3d583a88253083c0948c350016305c0e8806b007e30a431080e10032007c00082c90a7a0a040598b3f01b2037459d8c1b185a054420b8c0b0efe30c4180874e850304a461a800b182e0744035803f185200f43108413086a10ec217864f185630c461686d906de11ec36683a0841f0a046138301041e0f62140cc23041e0c5460f803f1852002c60b8019003e000461382810826105c24080b321da2cec3308c1a8503308c0608129186a002c60b81d100d600fc614862101c200047d5847b1862085621d84c8841f165c094c315183e002c60b81d1007e30a43108523084a083c10a8c2302522cec3de8c26842b0134107cc2707b200fc6148425062a307c291800b030a305c0e8806b007a18840708019003e0004599830105de040c22883ab0c9a193c3bf8fab0ede3dd436c847b08fa0f9c12b8c311846004c10782151ffa0e8c3438c2d00a20eec14043ab807e30a40058c1701c2006400f8001016a00440598c2d085a10a46188b6318550c560128c27059604e6412825e807f0f4c59d81390a260eac0058c170c42009c00c801f0f72307c6138315011607540e6812b1862306c21b8b591842308c109826f04a23dfc316803e862b0eac3dc8c1f184e0f4c59d83150272144c180862100020d8c3dec2c718463084060826f10251ee61d58301004a1e362b0825e87a70f4c013889e8ed3027c78a431587560c0418a8b6f18591d3e5a78c26862b009c20983148e57006400f872a8273009c09c83b68e574104613413987560c040058c17004e00940588413086e10ac21c8267186230b461a8c1f03aa004409c83b287a3054460d413987720f4c59d8c2f02720f4461943ab804e30bc1d583c707650eae39584371862002c60b841303aa10ac616801101c218842188c2b00de30bc3bf814b07561232395c0271e2a093e1e38c2e814f09bc0538005049d14ee29d85c0862b2d7478a400b862a002c2cbcc3508370b3c613400b862a002c1eacc23009b0b1c613400b8016307c2b0831480170c5404e800b04de0f9c1388b3b1852)) (q (ReplayFast.packedGroup 6 0x1b946118c3301ba03646168c1b02a207341e987190da618b47ce8091000e000c3bf82470e8604546144091801602d404f891916760154022c3bd0d11004610c878c801b0864500400b808a30a4005800d086e0dec618400d801600040548c17039a306c25b80451852246459d8011001a307c1378c2105760304048862d0c6a3dfc34f8f8b05b220d42898291183a1d8c1db40a9808a30a4008800d183e0aec48c8b3b04de0024000814902860c040a580910c5a3dfc12a80a78a26406a048c0451852246459d8011001a307c13780c100b60ee4813400b808a30a41b980451852024478a8091001601146148919167600440068c1f04de03042188c2b00de0ecc289873a812301141278c28801730bc0228c29009200044478c35001630c420c841f185a30ac1e68f930b4e21c2026c0090002029a022c00900020114048804d014f1f440a1408f86020024000814b0256228a027c14b001200040968138808b0114616804f185e002400088011836015c60b81d518620166216869080af057c0a1404f801a307c0228c2d009e004415d8919167609bc0608009000201340a481430602052c396404f8a46146c3978c34809b01146168011001a307c15d8919167609bc060804d0a26013c61a872f04ae011e2118046809f00440068c1f182e011461682bb01820004212848108f61fca026cc170022003460f82bb12322cec13780c10076013461a8523084a12042bf87730ede1c64002812f177d01360228c2d0022003460f8919167609bc397851b077e15fc33c876b008f002c6184045801a307c48c8b3b002209bc15d841701820ef430a851b18661cc42d68c34804705c4618400d8ac2011c0088919167600040068c2d1f2630ac0118c2900ae0112011c00d185a011c000842b0166008c00b8c330a620f3c8294045801a30b4023800107d60114618842d0166308400b872f186a15e400b872f0b0e1f4a022c00d185a004448c8b3b0012000402283bf0e5e30bc61a804d041e073c0ea8c1b182e057c0a0404d857a0dbc20e806f0182246459d803b001200043698f9d009a1d840ad83a8809b0af40608919167600ec839862d001200042899113183a21840a58fa5183605845b44045883a01bc0068c2d008e0044060891916760114619872f186a0af4026861d0972144c01891131839013648c8b3b0012000410781d5184e305c05381410c5a052c02d40458022246459d8001002e02cc2178c350a2e0af41bd876c801b011c00882d112322cec000800d1866005c13d83c1016601141098c2908b630d4064843b086a099c6188c2b0602083c4e7847b0276059c00186d90c6e004a022cc33002210fc16880450a7630a2022c51312322cec1e080110182000422d8c35087610d46188c2b1fda1b6431b84cd13fa12dc60d400d8022246459d800d18520114289852d186a0af4026804f00af09d460e84e11849013e06089191676004c00380310e86307436b850f04321a7c7fd8238809b246459d862d0d9e03b2022c00d185200441688919167600048898c1d006209d400986350d3e1fc413080c922d50036298800c80230044611403f9ed20aca009c3bd10e9004600885bb186500460088513009e004400b80010a32146c61a8c2905923392008c919167600440238c1f04e61f3c48c8b3b0022011c60f8273002600fc0228c1712322cec00082530f0d00fe2fe8049008e152c15780450662150c61489191676279404740138022309c05483d88023005c48c8b3b001200441398279183e30746128f6904320c6c1878a008023004c61a80170002004460f8233009a02ca008c129002630d400b854b12322cec0008ff508260afc61480bb002230b4214842d170230ac618803f1ed230740998056807f246459d836f007e1b6431b806f077e005c00085fd041e093430e8059017e052c08c8c1a8023005c004801100ae30747b482190bfa280215fc009075a3c3412d8662825304a4027c04f183d0a067b0826080af246459d83bf0062104c0048001196e015c615862d08661b3c61883a70c2e056e4e7815a8253004c61a801712322cec00082c3046602cc09482811852109412b4281985e0dcc1e383b084670b0c48c8b3b082608cc12b84bb1851095e1df8614846724640998b3a8027005c48c8b3b0002004c1648c2d016600442098439086a30a46158fed0dae3dd412b8281196e00c460e911d0466307a140c919167609cc13c8c1f223a307212bc001002e004c6168919167610d4615843918523fb436c86370dae3dd421d8c3108260f0400882c90466307c29c824d0dd2015460b814b04a704641e8424d92322cec0048003006230747b4821914020c0419186bc8467246459d800104a645146134145857a1b4a064c2d1186a10ec61880410022104c10c8c1d18420ae40a280b10002083c06442139846030421c8431186a30ac1308219183a308413b90ea841f07544e7400d801a006a0b8cb35185d05860a889ce809f013c3be41398286305a09bc373072d04ce05f8c1b026630bc0ba8c248267000405f8c1b016a0822094c0c107a903861628138814f1a2c00082cb184215e40538c290a62461460e90cf18460984010800d0e9a30b2053c2cb06de010436586cf0d16108403787670af2029c06090cf0e3230748898f6b0a260c941d48c1703a2) (ReplayFast.packedGroup 6 0x13ae27582190a21131e17286a51f661d1c11284d90a210cc60398c0086370f2c030837307961da20adc15b02260cc211bc219098e131411b9135056107560ea847b0e920c6a29ccb1f110a2c32299c1871a2514c62f085e3161914b62ee84e188ce119401544c784320e3411d44bb9b6a36942918d8281ef03dc09244358b1210d42c244b98242131c20d44b7813e026c264448389ea1612240c3bd0cf10f4626d822f07a111fe76e8ee519bd116e00e9092887310e4488854d121910e62a8855b12f910c650589b2885319ec33444218bae160a20dc02f017e054c029441580da0ae436943e780da01a463843ad8ad20eb21ecc5d50bb215021eac62308210f4e6ba8a350b1a2cba13ac27506d90f462a88504866f17c419b415d82ba08121e7c5e113a50f36069806087630ec452a855f132d0ede4aa85551209030625980c08763155468d42438e1a1c2c35d877904850ebe77c817a875b04448b040c1830e03021d3c50f2001042e1d38b730216042453243a791e6229c08988ce874b3f3c26f43a183ee4532146c57105190e6635c84de872f07e444c437b844a3ea2198d12b05f90c8e4bd8113161904a607d8b82814b2574300404989063c0c1d98ac30646120c7818f15086e424c052892b05c20e5402483910cf625ac496812906622c7c5e885fb10b50cc62fd8330825325ac5918b2f04a22ac4258812919dd0d9622c84b108fd0cde259860e86631164258847f0dfa1c143a38ed70aee15ec728432f8b162e32191c32309063c54781843721260ecc1978adf15da17b45618aeb07222ba4198854b0f1626e41178a5086632b0c5758aed1372156c1cc8ec70af2393a197c4831e063c5421b9093009224ac052832307662b0c19783910cf63fcc2ac8b1516fe2a8a197d09306622cac1978ea50af238fa198c32f1d550c8e02484831e2a02947818437076624ac191432f815e02c40528bfd0cf60d92191d09309060e44830867b055e2c5c25a8a9b16322c542fa867c81c3072c070431b8846185a18ac5f30e65067e1fe819e854b163415242f583ba0822154c5d705510bbe137910685bf1074885428983b20a2202bc1d900ad0b6605b8850859b00b453342c7858e331a090c1a702410b1603488428087010c7a742c38bc6173a14bc433052d0aa623282a8857f163c3e442bb8ab2275a157c4b515bd0a8678183af08210a2e0e8889c84f70a544a8427989423c02128cbd904a1094e1b488f1213909465368a8304aa09441298a8284cf045415a425194da09441c58a5684a312d41288a7b150615647f9425183ee24c41288a6304cb0e3c03b425184a22a0a12bc4b5104d09567e08ee084a7298c128c73d14d9093e0fb827c849b096c111423385ce3ce2109c5f306ce46a4307420f830e182a0c5c10519f505c6387859c82c32dec2e0412d825a0d320adc11308e105260e78ff2828b03ec17a414380da1a320a0ccad024904ee63e837c82730cbc19882cb050104ce1ae8e78826335ec68b8151177504b61658266825717bc30141298be63ed469484590eea13f43a341198ef6183a08ac2b1047d0436806858881db105c15040e182a6062a06fc2ef05da4582064c52d059903067ae877501531adc38289e70689029e67c839281330df478a4091804a00a44318392811f0434047810b02262332047c8ef02122982027c5690a21013667e834c808f17947794045808a38b46f6826b182901162b98bc504f236f2011c5a3207d00664f18d9a8027044c8d2847080230e3403b400d805613d4005c4010b1100260a581270a490016062814480070fec83040018002000c0028c1f0002013460b800b184e30845c48c1d04320382002caa70001000e61182b91841000600580010d42000448c80030016006406f40038002002c06e8c2d008e30a420c80228003309c0028c1f000220940268c17001602d404e89191676097c1328f6b183a09d413c8c231866037406c8531185a306c6148131054100060028c1f184e00040a58c2506260cda000c003019218d434f8c27000a307c1e980451846000418f832700123074610800b016a14ca004c00b0132025c004800c8003002c00180c90c5a1a2c6138005183e0f4c0228c23013a00046108b5304220a2a001c005183e0f4c0268c17001602d448c8b3b00763e1c00180310efe30741808010800b0244053808f0c5a0014342867f1eea1b641e989191676002c0268c1702a2306c8768c2f016a00ec369917b009e30c459a8c29077a408400940058122002c0268c1712322cec0538151183643b4047862d000a21ac612400592322cec0058099012e002410680050056004c1b98c28811f246459d80a70122002c05a803b1efe0f4c38c808f01d9029e0548c230122309c0268c170016246459d83d3018207540e68c31183643b4064862d1efe029c6148731186a2d3c18080ed9ede3082053c00b0122027c04c809700120dcc015820d014e0942064c00b009a305c0e68c1b21da075461880b512322cec02d886902e230a2060c0a9184602440268c17001602d404f8919167600ec38c86d31f0e33c4316867f000a016c12883b9073e144c1da8c28815302441e98045809a305c00580d91836073406e8c2d016a027c48c8b3b00761c64316804500b502460268c17001602d404f809d012e246459d803b04de))) (q (q (ReplayFast.packedGroup 6 0x7fc0e3418989ca466c1b9899282af0e24272815682ff12140bf416b819e11020aed0a308d905062fe85a704ba1502047c1d5071a023a09fc6230112110209cc1f7100d040e4828397136d03de20785c0811f03dc08181a703aa01dc19f81d5072208140938ce71b36023c2aa83548207123407bc1d5072212140d380770a9604e407b810307b601841e680cb098a027404f813f0b8216442d5841103121004157410383aa01dc0d38391027205ac07b850d213a1d4c3798387090a005c081815d027a0c740158f05046a1144234800b027e11b40a08ada827f157c2a98997121a2eac4e3410383aa01dc0d38391027205ac07b8017070e19ec242854b02f61a7c88981030ba60cd40ed88452302096c49341038272075403b81a7072205ac07b848502f61a7c286909d0eb61c5c00b83870cf63d8c2a58429212a138c09f81110056040c0eb8b772302060e06682b0827f01dc6568f2d0b820d342c88667031212bc25382ae81ef03dc09f416b8272005c0ea83870cf60e4424281a700ee152c28886690d02175c09e813f020605ac0bd83db00c20354220416b802e152c34f81d716ee46041be413fa13a1d4c3798f63090a17a42a5810502d62e9409f84e308e226d42aa8ad88283290c2c68a06827f42743a986f3087e1024255847115f22e8a09cc01703aa0e1c33d81a71ec60e4424280770a9604e42868141027a04fc0158125046a13ac0c183db00c213142e09183001611a481d8e788307121400b854b03061a7c796825b0bce138c4db89b5120a30f44c74141802e19ec09c817d0722152c0a08ba502220cac0c0806101961314158432b8d3e09841958353198d04e600b854b0a2219a42eb85d1027a04e20bec17f079a05f21cbc4b50ebd0df6220825b889a111c05941a783aa319427285fd00ee005c2a58391070e12144c9867b04b608dc296802b098233b45ce865f0202134c102837d1b5a33fc6b68355034e157c1cb44d38bfa07541c8848518ca152c2728387132608dc00b825b005633b403b8d8f09a613be04f80af040d134e0ea8c65070e005c2fe854b09ca264c12d867b0722121411b852d1e2a14ac2c884d309c60abc0c444d383aa152c1c38f150b6614aa245c4b707a9115e27084ac87db163c3a2428789fe358a12ac55512ee07dc12a41618bbe1ce426982870eea10fc168816084ab115c12a848a83ab17a40ea8591175907562a581d507d9115e22b84b50915115e25a8456847300a411c41d583aa112c15d448b939a155458d44578a9a1b1215dc2bb0c3a0aec35e89ba82af118c0ab43ed990e170216bc2d70ee907560ea854b190e36821ecc75d0d923d6a1becefd16ce23d2196c3570659075622581d4865b0d6405941d59b3e075218fc4c10992078c25541d59b2242743ae86c903aa0c7c2a590930812354218fc31f172507566cf81d4863f0abc2ac84608637138425241d59b221214196814b0bfa144c180854b213a1d7436483d917260fb412e831f064a0c4c697831b1d0a11ec0ea855f0ab2273218dcf0306fa026429a831b013e02bc0bf818106c23bf45a3820687db150c2a084ef205a35421ecc32d07b2121473c830f0bfa40f21ecc5fd002e152c1ec8541066a04f41f6432d8a960cfc2458635065a17f473c831f20790cb62fe854307b23c0c1be8099205a0cb404f85c11a2a115a31ac2051b360d542ad855f0c69102e20582508e43263c2ad8a528a07140c654470f84b60c0a374c4b504a91b9662a89668dbb2c2453c821712ed1b5e7da8ae08d9b0614689469d8ea23b8c7a584af168907ee58784b30eea09f48d68cef0d6e07ec117869d1db1186625982e30bde177c587810f1fe61dd427f91d685cf186417386d7213a2e4c37287510eba1b343648f430fa90b9e30c86d70bde18143ae86c90dba052c3728f4305cd1b9660489428dbb0d746c546d7901e24d230cc6d70c321b72157c4b3055d1b7662a8ab28c33069401c82e785ce3b745b6847f04a60c243a9875d084e1adc3648ed9068a0d9c15c86188387021c0e146d798aa2a2a366cee31f4e3d2c2578fb1030a110a30cc0c50c311af62aa8aee8d73162c57b46a1891a366a34fc09d1ded1a6e11283308d2335e489c82250d1b0414198d0c50fba15ea007c00f066114b6007852c89c3003c270468b801e3d3a1d6c00f075910a60078428821b003c08640df801e037a048c00f01210fb600783ec8047003c0114689801e2802343c00f18ed055e00781568d0b003c62f433b801e0cea0ffc00f03fd0476007811c8cff003c693467d801e353233dc00f0cf519e60078bfc8cd3003c43141af801e06ba331c00f1fed198600790708c9f003c833464d801e3bfa059c00f016500ae007802a88c7003c23146458b9e161231ac1f911c118861b383690f620d0a30fc58f0b16284230ec55b0a9a26f230bc4e70015185600790b1033a1004086460b90fa1622006c00f2162067400646038bba173e007900c8b632a2c527894f13d62b5a040c0810561135e7a984d68b47021c159459d84b61c822cbc2251029115622a8ed88af7021c15a408b811601522bbc453106d048e23a81228ae747842eb90a88ac70d4c1a885d905d607a47eb85848ac315842b18b2d0aba2bd22b1c5570aa22bca2b0c9c113b2153c4ed4545896a347a29dc5d90baa176c2a28cd10175) (ReplayFast.packedGroup 6 0x29409c824704a104ae0528139025609442f7803f0c021d4c3528d7904b204bc12e86c3053a2254487425d923e085c1c88a1c8257029409c8251048e00fc2f78c9104b209744bc8a33112a0a74095425d807e125c604891e848f17bc01f86010ea61a9435b87510d5a1d74364833c827302942f7803f0c021d743648251192208945b240a584ea097405285ef007e18043a986f3048e0e3424283391d3215947b18e8506fa3c8409c437d94b629341cf8a60848f32441128c65071a121419c8f631d0a091c2f7837c848f17bc30087530de6115410b8f2112d2091c48444559812113e4ac895f073e253213ac0a5007e01dc2b483391d320f5c0ea425d8722029209cc25d14d502962f7803f0c021d44771861f02aa17bc01f86010ea21ab43a986a5014a04e44e640a58bde00fc052412f807e04aa01cc03909fe00e409788b704a200fc2f786010ea21ab43a986a5027104be0978039007e17bc30087530d4a094489d8d792272243c11788a507221582097c12f007e17bc300875d0d921d4435687530d6e1a9401c825104ea0cf66bc803f0272262422a89b084eb0964097c03904a200fc31a4039807e04bc01c833d090e225c13a88d3040a07dc227427584ea22b2243c12f007222b401f82750022234a13ac2751181113e6cd844f1b390e3e3aa861c84eb13742c5822f17ed04e62f78d790afa09a4426412f84ea04bc01f838f02710d56780801c8273081419e8139044a3244243413998ca081419e83550272121e2ce86a08273081419e86a10bde180417187510d5a3cdc09c4355840a0cf41aa86a0871f00fc0978569067a3a641c78488889f15a42464275825e00fc132833d00ee15a422742338cfe3452097c61f025e2284603412f8c3e00fc2f786010ea23b8c09781559f6a29a2097c61f007e18d401f85ef0c021d4c3528d790eba1b243ad86650ea21ab435b82590b62121c097823303f2055413a89ac8c6b17bc30087530d4a1d743648690865f00fc197461f807e17bc2804487917a121c46d461d8bbe1d122d8ca23090e2b122cec1f7175115864bc88fb227609421b2c5e513c10aee15d8560851b0b04146427b8be60d92048c0b704f50086010809081db02fc0764531870e19a2190c4f10b390bd606d82f48253177c29840ef864204a200ac0ef00290a7e2f2829e8b4f00ec7c3430d807626aa0f2c1e50619154e03886868a6b319c342433b98ce0cea27fc8d5153e07e437444d3807e2e32227c4891d3109762c9847e841f116425e820e80ff2a5c5208217127900fe03f838b007d04ce0f08fd6817722bc11d407f807e02ec12e844b070234540438017089e023c1ae81a505220ee419c8e77190a02f403f86430dde111420b8e73078e04ca227c679003a09e41a94449891239e205dc0bb04ba00fc227854b05ba368205dc0bb011e00fc22484ef016202bc1b1808f06722e4c6ca84cd1ced115e0cd84568873066c21c84a90bb60a3a21cc19b09550f8e00e841081770f8c05d808f067a12241028d9b06aa156c21c44698c1a198a21cc12711da339a05dc0bb07c70e3401f40bb811e17ec21c803f04ba005c2a580bb0cc602cc2d3844b0b8102ee1f1808f0bf618143a88ee308d2452c2a580bb078a1702234c3e3029616d42348341011e0ce473c81e103ca076c62a8d611a5e366c0fb8b5488d30f8c01f854b078e02ea1f1c08f0672097401f854b026621142c8846905a217041f182ad04321fe2234c08f0bf630e205dc0bb0c1910e604786050ea23b8c35684390aaa153423489a088731b742ad8439132e085c4e34133811e04ca238c471135a15344d744718ab61554566446999be164c28c884d04a10ede0ce83528763067467b425d811e152c01f838d089607540d98a4283ab3b743ae86c91ad611fa0d9c1b313e2162c4fa41b38b1a163c55541b19a5a28642c68b0a82bb07dc7e8403f82ba00fc1c882ba82bb06cc0d8803f02b906c60d881b380ee00fc15d41b1807e0ec401f88c3007e023c2af8553134617bc30287530d4a27ac4864161941208ac4db415d8762230c10b83b6807f0574234816104ba00fc00b854b02220e2408e403f8366023c0b084690e4200fc112881503a900fe2a5857b010e16d42df803f0362104212ec1b3011e0b9a0b0c25d0a96023c0ae81b302c217bc8ab86050ea23b8c36b858b09fe2054128416185ce2a3c54889350b1607dc0b084af0966116c546446982ba0e440d98469011e0b9c12c85df08e2156c683890488e3341c4a941d5811e2a3c2ad81d488d3187c506858d15e10df6894884c836709740d9431d855603da0d9c51303650abe66e8be3077e3a0a0d9c559036509761c8815d84ba3194112815d011e0c7484e855f0ea61a94157415d84ba31941128077011e0df42af85e9213a05743a985cd0d4a0be451d8c0912490df604785e9213a05743a985cd0d4a0be44808c0913190cae49b839715290c764c88815133d0abe5448d791499097604785fb055e097430287511dc61b5a12ec2af0a2606ce12e855f03650abe2ad8559136a023c2ac855b133a0b9c2fd86050ea61d443528ee3063a3d2c34e82ae863b1564047873d0b6106ce84e87511dc63d2c23f84270eba1b2435687530d4a26543e58d7918d621346038367039a06ca12ec08f1342157c54741d5811e26742ac89a0834f)) (q (ReplayFast.packedGroup 6 0x1b2414c431b83da0c6a14cc5e506ce0a0c36082250d6e40c43038299146e168c540897d00fe13fe3bd84ff0b550dee043837b0d821a9435b8f4d19b6137a1bdc36906ce07b416881c30af606141bd43a595022c841d28b4508862b4c588873701550e960c2819715a60e947da45e38bc62e1a18ac18514e90c4e25a8d2b0629087e16583131f8a087c28d835c87a301b4823430789221302152c67d13dd0916507824514161e9c4f7424593b2282c51a41f583ea091213fc5f5060e1ac47a5416182c2293a116c2d5054905861e88ae104fe2b8c3aa816119562a2c3978ae682c309fc116822514360b4415681608eab16442c9916915c90f4613f8ae315ce153411686010ea61c741e889b684ff09fc2c8859f15ce1c9601f8f668a7f17f4392427f969626dc5728a4f04fe2b8426e858b045e2b9c01f8bf684ff1d542fe84e50aca319429f8541044a0f1412085c105a22b9c01f827e8eab00e457342a584560a9480588ea877b2d0c63883bd18e9041e0fb810680ff1b2435586bb00fd1d3e11a802a848f091c02a474d896a084a3a4cbdd1bf209cc73e4145843605123a3c0bf00b51cfe020806f083a1b4a0f9c1f30069067e325819e8e7701dc11f473386a617642c44731a2d2115419d8679059e146a324c22522b90d2e2f287c081ff0d2c07f44238cb21b3c23d84230c920c122acc5d30ab11cbe0478f668e5b340c1a6472b8bfa1594392cc650f060622390c25b08211c1e4ca890b139a13544e246ff870e19ea0fdc4b303f6061c121436b85ca17cc0c3845906d627b42c887070e7e13642c246ef92fe044c58946e99622044c4be467d943e044c49045fb9a2a0fac64041d583aa22a411788ba8b57101c30745598bae176c4254449870a19f21ffc4b514590b9e22f833c83ab08c445541af842a09620cfc2eb035d063605680af0b55045601c80c103aa021c08a82b105b616d428d85d90b0904561ae811508960b9c2ac85b90bf50456060803903aa13dc08a85bb05ba34541ff83fb0672063417380611e2a067a0c6c33903aa030401c84f7022a16d42418d1507f601d4331835d010e0e2c119818d0891045604381150af5075601c81d50b6610242c345fb867239f20eac5fb0ab6153401c854b169607544d146d7870a0cea2fdc5fb018200e410a86d71fe517ee27b86ef05ce00e419c86e908aa10042088ac3226a15ac2fd46e986721ba2377c33906ba39f41ae83dd1cf11ba61ae84c11cf61b5e64184970dcd18662eb85cf032a42c210ad0b30bae08522fdc4a7033d085620091e116c210e410a456186fe104227dc02904750c6e7a6818b09bd0a1e24b89fa83f7061c53a40c180722d2c06086d70ab6153400b80390c2a268c0fd82870c3225c20fdc92f0ac229ca060c6d703f60c6c060828785c607dc1438d408183030436b41fb86361b5c060855905ce00e42a6856d09f62d2c4b881fb128d13ee2a6840115860e2c4af84fb12d103062a6855905ce1ba42a5803908961bbc20080c10b3e17042fd82d118b9030654280c115491bbe2ad854d00722b0c4d146e9807224fc2cf84ed23c224b449d431b8dae0c6c69f80390ab20b9c374854d0a96112c377859f0b82320c16891ac8ddf29cc0608a488dd315342008ac30716298439e8a6a85670fec2c340cf855a0acc22a80710cf20cec4b780ce8dbb115419d46d78dae342c7f98c550966259236bc0390d8b002c7f985d718811af6259875e8d431b8430ac4010b12175c30a426f85e209ba34ecfb512cd1a6e62a8a688d0f315454e45538ea61d7435286b70d9201fa240c08f17190c6e49181f70dd228fa137c4f5044509361378480807b13c41264015807a00520d3cbb5034d025e04b831a88af028422b4481882e120212bc5f304ad033e06785528d0b0a3c26446698cfe0c6a176cced02490936176824c8ccf044c8968b9b0c0119960f180b28cbf0f74242404f809e01da321c75722d118d62a58681007d187630e8b2e8c3f0fac81b461d966215444ee45b185a22f322cecb0116220e7c56e45838bc23ffa2beca39079e28d20a8cdaf181a352465081510dfd15a626d85268ac312cc12745458b2245a228dc34d0c1a0d8a28bc8712032160a279c1f7114d132e43884cb094d122e1bf848a88ab13cc22a44cb89e6162212ec4cb0046097227fc4b51641129e8c388710b0d121e25a8b2288ab0ffc2c4437d8866161a19ecc89094d071e76081c7182909d613a8bba86570cac28c851b1d150cae6fd85171c0d0abe5a591690ad509d66fd83bd1bfd09762c2858700ea173a123c02f005a00020e3c3bd1d9d06ce7608eaf0af2391a0cfc2af17d23a541de8e8882733a2c703851b1d3904be3928600814b0bac0cf867a80ff137c65d8f4c8073029403f8039128204ae0fb803f22e500e603f80a5153e17b401f86010eb600e41ce8a98807301fc0528a9f0bda00fc30087530072047c09589f5108e0994555412b8bda00fc86281ed0a8901fe095807f014a00fc7df87530de604bc51e8f21147d04be008812f152a085c49c412f80223efc3ad87170ea61bcc790832a80ff04ac052803f0bbe3efc3a9875d0d4a1ce4364858b0366290403f8a97199e2bec2e681050d360be2095c391014a00e401f8b8d0b1606cc54e8fbf0eb61c5c0958397127904ae043811f038e07b485d40a58256) (ReplayFast.packedGroup 6 0x15a019c07d00663802024c3ab1c05001e700800700fa00ce1ef8060800f00146668033006a2eec024800681d70f1c78140499bfe2eec1dc8275078238147b1852f0a520dcc242848d08e601242ee40b7816e057c70040b783b201f41044091800a33340d68033006a345c07180910caa045c2358e0107ca1212048c005199a18f41e14089835a01ee2078c6080630f0c630402d8b7a37ca003c2d9016e412a002c00501220f5c70040059c02024400283c71bf5001607881691af6056468b81cd02da2eec01d8dff018e02441dc841701da11ec70183dd1c0a005c0448d5500d6001c31e80051be600c4630802d035201ea002c07d000a381c025c64d1bf100c6078816d177600ec0b48d7b02b2345c0e68dff018e0244076847b1c060f740448d5500d6105c1dc80070da60adc0758e0508f211f402580351672016c3a3862d0d9e19647c781311b6e00c409b840d1bf904de1b7885d061a145417482c30c361e4c4e5413185a20aac206838d200a3bcc01f83d280b73f1c13640079c0a0e545dd80351f3a18c416c805500b6318400385e704da1d0c19582c91f8d02267028bbb007602441dc8035050a078c6fe81310c620b6402d8c610bce09b40dd80888263005c20b807d0e7e048e15b80b30876381c1e88dee81e3012c24440dd83ee226205ac56b0b7a02d2048c04b195d01962dc8e04809711d470040359c02012c6bd814b006a081202ec5af1c0d00d603281a500ba318406e8bbb005a02dc01d8069006a37fc0258d7b029602442d785bd1c0e37cc15e80f100f218e47d282f503921c9c70140f185220a6c39d8db6812300d46ff80dd1776381404880ef877e035e1e28dfa812301940d2805d01220a8470280dd009635ec0a58543065626f42f388831bf1024602e8c6101ba2eec01680b7006a37fc2db8df32096035a032c03507ae37fa02ec04b1af601740de8ccd00ca2eec0a78d171c0200d41448dfe80cb00d46ff814b00ca0f94700405d809635ec0a5807d040601745dd804b1af6052c0ec8d17029e416c6664035809635ec0a58205006a012c6bd814b00fa06f466680911776053c3ed8d168123017401ac04b1af600d40ed8df8806b00d4025853d1af500d6700807d02963df45dd843f009635ec0778d1703b200d41dc83c104ea38141b980d90766051c2ac8f0e806b03c40d28c6100fa052c7be8bbb005a37cc0488db713f200d47ea8874812303c40d28c6100fa052c7be8bbb1be6048c04880d68247143c8b1823e81df03c40d28c6100fa052c7be8bbb005a37cc0258d7b029e33340db8d5503a203bc70285e7078221d4048c62f0c7602446f740ef88ea31845dd802d087e048c6fd8275082e03ba091cbbb007637cc0348137074e381c6db89f9107503c60a5804b040a35ea077c0bd0d2601ea025c04b177603760a5807d1ef9012e02581ed1c02054c666813101e2052c09140db899a37fa06cc0fb00ad032e0e68df901de345a05ac50f13f101f625b8e030136027404f807d1bfe13346bd866118c203646f980db0136027404f807d1bfe13346bd866118c2034c5dd8419019602d4349874081b70a546f740d785de0b32065ce010196027c83740cb80fa37fc13a8dfb07763814020807d1bfe105c0698d7b0196318406b863b01aa37cc0698d7b0196318403480b51bde0ae432381cd07d2058c68b40d7878633340b683e880fb01f42d98e0680fb38041e28dfb084a03746f982bd01ae2eec01d80d118c200b403480db1af602d404d83d708de127c32386310c7607cc03e85a70836052c0988f97199901f601682ef0a1e119c11c829100f907ce0348bbb0076191c31d802d1be627e46db81f30b4d11be06d8d7b039e12dc701446797620f0c66643a589d630fa1b6c7c50f0906560ca91e1090617642e88688862b3efc3ae86c906ce0b448b1429d85ca3efc8a48ca50bea1d7214cc08f1fe506560ca8467216109ae6648b6b04d63352127c6ef04a1057640186a30e06187c83c4081849e0a740408a810dd225f40fb815d044a1a9c17f415d853a020454086e912fa07dc0ae8b1105322b4c18a86f90e3644bc23784d1165211442578b9e862b07dc364867706da16c464c429f8b16341a127c15d053a2c44040897d05322b4c4458615165212cc1278aaf05d634941a9870d06290a761c88b2d0bc22cb414c8ad3010225f444581f7053a162c598861516520da435f8ee30cf90a760408d0712f905765408a37010225f40ae86e9074a06d614f81b50ce619d42a48f2b0d8e0bfc14e836c874b02040fb897c82bb276c51b808112fa057451b86c1108e0e4459640819502020451b83a5165212cc2f2857b00222cb42c782310ac60d7c30385910e061aac2c382f907d62c1a2b1c5e50b1e08c43038973191d02061d28b29096615ec14c8ad311162d7c59689db045e33bc55788550ac6168401186630101158e14c8ad30af60e9459484b316be2cb44ed822f19de2abc17583530326222c32242978c820a5c2c343a58af60a6456981970ac60e92346c5a322c61bc42da86448af72cc414c8ad304b20044596858b1502011e2f28fe5008e181c0f682d10d5643144cc857a8cfb2c8425e85aa8beb0894364868c89ff45741128d4b008d0a6654082991f661aac27f4299853240c435d84fe8533089414c82d105260ab451b429986ce)))) (q (q (q (ReplayFast.packedGroup 6 0x4a401980451f7e1d4c38e80571a16246a02bc6db0a0a289450e85c307fd01165c681b10b1a163c39e8b1c80670f4c2be8a5f006500d601a80090dc208fc02285d70bb6088c2704045a1522e7a01ac0090c2e0e34602801d094a0aa47b184851d6e3a147098eb91d5a2fe47228339011e09cc2438575006500b60ea8034804309146ea400980420154004802d010e151c5a6831e805b1b84010805500ae0aac2a3819d0b7614c41688009086e10ec22384130162021c5a68439010a081c35084af09220164052819f069a017402284c507720e2c02d802d1fe60202016c82d005a12ec06384450dd61b7c1f982df0365016e047861d0102016c2a88a7d064614e202dc96b00c901164b584af00b60e2c5d2805f011e1874040804500cb221c38340458b26011202fc96b00be01141358ff3010220b4779856f049d017e3838ff3079e277202ec3270501016e15d805b03fa071c7f980810b26277202dc0451fe602042d585930ef634944bf405986c60ce419d8381070a2a8202bc0090876008422380b108721704156850f00ae0d8c05d40578dc2008402a8547010e00245a680b1088e10ec2e082ad010a0f840ce8439040e02940cf834d22260c04287823b09f615ac782821d08520f74194853680430fe400484a100ea008443f8662803f001400f80808043008400484a1055a3c7c33f402180120ff41fc802516ae14d2004d1530c2a007461d9153168e10e425484a52126174c2eb85db08ca0154042833b00562ddc02b85b505b6198c2df85bb05561ed421e851b043e00840f283c707960c041dc8009174a34bc6cd8ce7011a2f9202bcb4709521294232915300aa0cec0428b77187600ac84985db0ba6114421c8615055a2e9411a821900ae40f402c805b0b8216442d28725044a0204032805f07be01745e381bf1335017602e824e80cb2c3458984db0b16160a02fc08114ba187402e8b0d0aa2272a02ec46d106e1be42c58d2512f5016e2d683c908790166059832d059e0ce401c91750b822f5432f810b19cd015e20780559b260ac2025c96d073e255a024c5eb025e149a01dc5710e5d00d645e88cb045622d2019c2591a0e2442018c0390672001e0038080805b388c76785231d69007e3418138800f2ad473e40059c02001c1e38004800f380400283731e2a10dc70183c51bfe24ac7b180331776007c6bd80491bfa00d400380d902be1eb480485591aaa3c3c25684951c0a0f0446f4007800a10dc70183c51bfe104c2898d1700662eec0618e07009237f40378def22b60b040b8917a800b007c6bd80b71bf6007c6bd807d1a2e00b4002847b1c0638040b98201034a404c00f8d7b18c2015c0034005809237f46fd8d17000a059c1dc80bd005900160028ccd01c601246fe836f083a00d403e86d10daa1b7c78883f1060a0a2c7018d551bf201cc326915a805b345c6fd80491bfa00146668035177600bc018803b005a059a01dcbbb1bf6019413a40319776345c6fd801f1af611ec70181dd00620dfc13a4031800a333401780491bfa37ec20e8035006237fc06186ed00a900c600f80591af500b636a86d91e2218dc0458d0e803f00c406d803103da001466680350096007c1dc802d1a2e038c01d85210cb6194c70083db177605e4017811708d6123a01dc47b01ad00b600f83b9009237f4018841f039e01bc0028ccd006a0f6c5dd802f017e016c6aa81df01de38141e2802d1bf60dbc01d85a70e7e12c47ce83a90a2602d201dc07300fa0adc059842f1c0e0b046f7402d80620f146fd84b5003e0f6c5dd80ef1c0a016c6aa802d009237f41b7801f07b62eec0778e05017e00ec018841f039e01bc39f86471f3a1b7c1d483f50b260172016c1df00e601f415b80b3085e381c15e802c80b72eec05f8005199a00bc01d804b009237f4018841f039e01bc24a84b902423e0c31f8095056e0b4c6f985bd1aba016c148807918c1007e700805f1aaa01cc03881df003e20a45dd401f809237f4018841f000a333401a807d007600bc05f80550c5a1b3c365801f056e02cc217842b1c0e37ec1b7816710ba12c42ca83f480e300c40028ccd006a345c0388bbb005e02fc02a862d0846035a038c09100f5017e7008031009237f40028ccd006a039424a80e102422eec3358ef50cba058c68b830501ad012e0028089199900c67008e03166a012c018807100be09d489a8c6080e3380c0188b351bf6103c6308071205e058c0484071977601961df80648063380c0028ccd006a03ac5dd802f017e0154317863b00e2103c0184071806a00146668e0301d62eec01780bf00aa18b43188b351bf6017c63080711a2e073407881e91bf101c6701805f18c201c40258161166a37ec0248dfd083a0dbc01a8005199a03ac5dd802f017e015431686cf074617dc318804100de01f459c81e701e2072c0658d551bf203e4865864d0652381c1bc851d0056083430980e701d21c0422e40f180e201246fe841d008201bc03e81230e3103ae02580bd80fa018202fc005199a06b4003404b877201246fe8b351bf60dbc20e8005199a00d403e83d707be0f746ff8bbb1c0a031c0178055002e18b436783a300960caa02bc173102d01267008005199a00d42068c6101d637ec2048dff000e02f40d681ab1af6355402f8bbb04ea091c31680571a2e108c024405781f2) (ReplayFast.packedGroup 6 0x1f948af87c28267054c34b806900da04c415f915f0f6d04c63ef806f00d61c1483c87e70d6e19c400d8069166e42343f082150f2d013e338806b00d204c434b806900da013c402850b0f85013e03586b700da0d1c037806b0e0a41e400d84e70ce2013c0998009210a1e92099c1330ff5054e38286b700d601bc036885720f221b400483471065032e1a387fa8037006c092803f01961cd43c8401b8036032e035806d024a00e404587530d6e0d1c41c870500de002424d88728037049401f8735024a00e40a9857f00d601bc036801b0b8617242e580cb0ea61a9435b870502823194112849d06920be440580090ff50506035806f00da0d0c0a0401b824a00e40a9857f00de01b42c08591003605643a9808a82b301ac037806d0d6e1c141a381419066002424d886c8037049401c85fd00ce13942b281410a820c8429586ff0a5a006a0a9c06f00da313200dc125007e01bc0368f1b0036392a0a4c1250bde17b440f4147966e2012099c6b70ce201ac0348b37026504fe4088b37106504e63f087050d4a1a5c035806f00d201b411282a705f216342e68839093a40dc2008830825f01ac037812e826f0e444154133a11a1e72098c7df0fca42340088796825f201483c880a824b04943d7806b210a19bc381812f027e21da097c1250f5e42143378fa7026204e2092c819024a21dc0a3870d0d7604bc59b883c825f04dc446812510ee04cc3fa812f104601a403682eb0966261c14b808718f104de40c812510ee17940a3870b0eca162c09b414780d604fe7e98866824b049409cc0091079049640c81330fea01ac0368b37024a315c35b8105044a1b041984133903204cc43b806b00de01a403687d709360b541158708826701ac0368819026620f462b822b0fad04ce14881ae825f206409787f500de01b4099888d174204de008888082670dec41e8215026621da097c12f107a07043eb412f85220964035806f00d201b410a8877025e1aa435186990e060afc83c888104ca217a099c06b00de126c7de8b0e82632cdc40c412f8d861f5a092d0af166d048e30587330266161a085ccb31dae06141f58732820742143cd40ff83ee2442078c10b196903be0fc84f281d7086c1058f1e81d32904089893c81cf15ac2cf82ae81c307e40fb889281bb0b8c67791ad04d209fa06dc38709f503660c984550b9e0cec099858481af236462a88dc819b168c1128bf08197023c30040c986da2102061c0c911ca032c04288e701860334468807701ba1ffc2aa8b4b11c50336473808f0196021403b80dd22e5032e47380d7019a032c02d40d78ab6030a066cfbf0ea61c743528bf100b5032e11780c28193239c064856d065e0212064c07711ce22642b6812a818f1c741178bf48187016c06188b51172045404784971152031c04380c9020a34741b840c99172030c45a8115011e3efc3ae86c900b6125c45480c7218a0cc40f6822521f9031e45c80c3116a04540478fbf0eba1b247a1889081870e4445c88b1213a1d6c1ce88b2817b17b4300875b0e2e42ec3d484b50292166c2cc8bc1099d02ee85f81ae816f07e438a40b582262bf2059c0c90749029607a8124813b13c4387409983c203fa001c5a90005025e1878c9a812b0b5c7da4091931e270404a839101223efc3ad87170206021424b89850bd21efc3468501137d02564e08091136a085c57d8fbf120a04143a986f300ee021424b8985047a021c14e89b9217a269a048c08f133a045404285970c69023662489568117023c7df40898de20682042caf300fb31540b0407b98a61cc203cc32d130d01c611788b880cb1794522405d80120d5202dc05d119e016c1c888ca80bb2314467873d118d016e032805d1fe6232402d8ff30b2212bc2b94065919e017e197825080bb15345a588cc80b73d9c467405993de287c15285e280af0cb401c40458226178a01ac7fd0f3d00ce1098160803f061c0ae40098dc2007c1c2800908be003433c81af08b60114147848a803f1a8400f803300ae00a41c9844b006a13c40228009035e016a01ac01f00ae00a41c9844b006600d41ca8009035e0164387804500b710440b583d480b3011422582f1001206bc1ea809d0a35015e1d886e10cfe19a421c8009035e122a00fc033006a0e5437083870cf2007c1db8530803f1b841c386790c2e0d4c286819d005613ac19d8057088e11342d9832d0a8600e419c801e80af011400481af07aa00240d787eb060604fc25b83e2806700cc2dc8057001206bc1ea8059115e025a019c0090b7206bc02b83d5013e10e426480090b7206bc02b83d50fd60bac20880cd1f5a1a8404b84a508a2197c019918f19360c940c08d9b0f463a5a019c54b0a1e04a401985e90c021d4c379873908da06c202bc401008b015c00e403580b61a8400e86e100b630ec33482f10d4200d42dc854b001206bc25283d50ba6175c04f865f00ba3a843f5805f04460894287804480bf326c742405d8792026202dc03500b3002402b84390b7206bc64a83d480af1b8402c4035801206bc01a8fad07b610442008057003900d6004803500af06bc37084b70c46015c02cc40107f20ff413c8b570cf20d3a02bc4390ac100d600481af0dc230ec35080351682066c334802905e2086411084eb07260cec22582cb06c600f419384a308220f547ed8440808b)) (q (ReplayFast.packedGroup 6 0x4419c83110cf60e24081400f83ba12dc0088206801b003400484c0801b07ac0068511071a02e400781890baa17f400c83731e2a02c428d40198672001401c90f30a2608942a185910b4a11a400c80570bce09c41e683db1925015e4d28cab1335006600280671cba3a242f38be9049a0c4c4e8400f801a0e3405c81eb1ec6003c01c801900ae0e2419c8485105e020202bcc6703d614441a886790e9e040462d4019801e07ac1c68f63001a144400e811112de33f406d801906c61dc407b8190803325bc02b400f871a07ac00682eb130e003c1c4837706f240ec18b8077090a3be40be8018801f0d64175864b03d614443a783530326040407c80f30852034403080e1001e00fc0bc835b1d31034616e9183063a0ac200cc063040a006205cc1eb022202e413182eb0e5902e60f581110172437c1a6833b06e614ea05cc1eb0a2208dc088864b05d617f401e8b9d02ae1a24676810101fa00441a78f8502fe01a202bc0a108ae19e402b400d90fa00342da850d055900362eb801d094a00344b784e503d6013421585c105a2034404780b881a32f441b386bf1dc616aa026c447087900362ec90f309ca17442eb801d03d604440268ce3094a015c33185c1001a0cb4068850d0569003601c800c80af0134879809b06b2015c006c12d0019042e2c9872e820712141d740f18e2e0e5a077ccff1b5a327c8318d4681db12d44a240e180c2081c037405d8012017400e83f7051e130a04bc0970445003e34f84ef001e0d4a06bc2dd174d03564ab8c4902c1024e66f8f4b084e0b8c36486ab0c520d9c1b48d791e4603140e7809281a7247c3338a1c807b00d427285fd05d6177406980d50c9600f423140d3871a1cac01a84e50bfa0bac2ee8451071a022c3a986f3011e192c01e852d0aca1214260846d15f23b4201ec235007900d60088d6f01aa319411a84e507220e34069808b0ea61a947d985fd0de6023c17c82ff0b9a0b8401a852d0aca12142608ed108da2aea06ac38d0e55034e1c8838d090a023c2b28e99071a0cfc24284e50bfa022c3ad87170a2214fc06d8011046a264c1768319046e0c3c0bd8b9d03da0fbc2708c8309a102f655e8287148d000600080bc802b000400a40938002024a038c0010da501be2928179009101b60708d211141006600c8049011e3a62035ca171a422c0a033c06300ce05b474c406780c2018c0698d9d01aa44d46468ceb22aa39f40338d3120c60c043f5406782c63a6202dc42d0cc9012602d85e5009223fc036806f11fa162c03386070d921aac34888d706f6035c175807100d501be0088391018501b602488ff117e016c036825900de035a036c05b0bca012447f88bf0b1a181c364806c8093012400880ec80d701ac47c805b0bca35cc1a586070eca0414355870b1a6e2e12076c8fd0f2a012406588bf1696020406488b881970044346404980d623e45a58081009246a419b40c3867e01a2037c22d117101ae035800901ad01b60778fd1117101ae45c805b05ca1ecc45f837b114e01fc3bd8fb511ed01a6093820501de03c2033c0ef0e2a23da027cd25023101260778368803707bc2fd8713212d00365e88e2b0101000609280010ea6022c09280010ea60032000c001024a022c0008125001b05243024001801a000438286710036049408182151012042c405400d81960006000804f0d6e00341c8813e801b013c00080490d6e2cdc00640498d6e2cdc092846b0d4a1c7417c8d790b96207409b808f0a0a04fa006c22f0f750006097804f00020e4411f4001809e0e14027800d05c6172c033800100d6103416280f300560e44024806880d7006c033806b00de01b46ad858901e6173a034c0c302490006000840d00d1030e08a882080d301bc0368dc305ee335a000c06900da316417b800080930494047801b04de13d401e8585048215fc2c88048801b049402787511dc61d6439487050d6e006c0338391001a175c231858504de164412080c3011e00f42bf85eb0ad20502061c125022a337c410400d809e0e2c0338131025e1d4400d806900da04cc63682c5001a064c06c833b062e180a006c01b00d201bc0368c7307f61a9417d810508ee019c837838b001a102416280c30342078463740c380da01a41628cb9186e0f9c63a8c6d0d4a0bec0cc80ed1896081c0698175077a2d0c0a780c281db01b40348c6d01da11ec2618c7881db01a403680ed0f1e2d0a099c01b024a177c033806b00de01b4206840f1ab61624724917909b213b42e78d870afe129c0c980f90bd639047d68d230c362f2c23c80ec82630e1433c412f809e1d7436486a516ca006c03386150722089417f82f9020a0b841a9860d06d207b48628088809f1adc00d8067025e051c4158615025e013c3ae86c910a6201438286a500d601bc5b2822519b20be2097c04f0eba1b243828671024a01ac037806900da41e40988b65026621b4097908d022a1e94047808722c616ec63d4133844a006c03386150196006c03386150d6e1a9438e812505f204fc08a85cb011e1412065c6b700d601b4065413180de01ac38290790ce201a40088131101642343d241318c2e006a027c133009e08940a9813100de01ac3829079044a1adc34b806900da0a8c16a87b70f8e2cdc004813882a71a5c034806d0fca0a8c16a87c282671a5c03481530266) (ReplayFast.packedGroup 6 0x2b0a026c64b169601e40498455094e0fec2d0804c80bf021402f40bb80460aca059c4a5004d013e2218026804b009427b80b30d4a045404580851a422dc42c5840b009e280a042c1150107023c496806d8d8a009a027c2e51f664754042402589ee009408a804f019a01b4045875b0e2e1fba027c1af009e009a012c0250012348406880c0804b009406c81151a42022c0d780271a722852012c11f176a045412c80bb0982068c1c286d706ae047401284f5021a09741fd8083034d036606c80c101ab022c3a986f30012035206cc0d904b1013e027811481b3045404587530de6085406ac23d004d02e607080b9004e2c7c3a585f30c1e1dec364836903da03647a380488173038458f8a7d01aa3ed425a8aad0eea0b8c13e86a50d6e07b489c810519522b4405c834481c325ec6248b1e81ab2c7c7da877b0d9203547a388fc81ab2c7c7da877b0d921dd435b8a7d06d207b406a8ad10172137a06acb1f1f6a1dec364836903da035401380d9963e116468981851e822c7c7da87750de611b458640d5963e03541ac8fb50ef61b240cb850305ce041429c40d585d635a41a786cd004d0336004802681732b44352818b1e9902ce3a9808b0229028653f8946813f036400c40938c96261c03c864d06f900c601c8da7006101c61b38293068500c608a80158d0e00c4171909d180e21ec18487510eba053477186ad002901ae03b868680633b743a88ee302a9005643d8815006e0b8c2f7830b0d92301c23f8b930612024c1b38f23084e0af40e7851f0496031403880150acd009e0358031004e0044059406b804e0454035809f0b1a033204fc0310172028404f80111591027e018809f004e022c3a986a501aa037e7d980db844a168a06ac0a10062004453840b9813e00c4035856d05d601740438d9322c50286035856d065e009a04fc0d1004d01ae01880b90142009c045875b002201ac04f8d21073a2c5204fc031002228a427b80270e7a027a05cc0a1004e02e469080d18dce0a62066c481004d02e60188265004e02ce62a8b1481630dec1284029a286032c1c28028814300c4050802701161d4c352871d011e02c48a180cb019a0942058c03110de032c59240a1802200c2048cfbf0eba1b243a88ee30ea61adc26f8cc522e63d741b3872f03a60b040628427028502365af800c804f009c5658031011a28bc1bd8a76811b29dc0138acb03822752013c8790062004459385e1004e032c517858f182229da013c03110f209640138029810e19e402e8054804f096404381910052009c119844704b6063c0e181c503fe0e1467c40858eba1b243a986b70c4100c60468091010a022c3a88ee300623ed44b2409f962a34845104091872242743ae86c91e8642743ad895b073a2592046c97503ee1c5458c408580ee0304551407d89ea009417880190016082a03bc3011812030437240698bd2286c14186b5235a109c108869480cf03a454b401b8966006a010c07d0041018618d917280af10040ca85b31a29013e0478bea808f0b6c8b14035823e069a018c08f1a15008601a8a590bca00c4175802115da011c4ab805700c20214259804f053e2bda027cb4b11d2013a030c031006a0bac0108aed001a2d2c20384b3009d015e509804712ae07dc52c8ce9010a02441158fd10d821a9417f811307222b72023c02115da29642f28047142601dc042858f04621e842e3810e808f213c0658a5900622bdc00680850b16011a01aca5915260084576809109660372002c07b000900c655b802115da29640188957030e041a018c077006a284c010808500ae00c44ab405794b2179455b8aed02c2083c1b586b8806b296455b81c10121008652c80211426024411582d50506002455b403380fe181a018ca5906f62ada010c009156e0584046837b14b100661788352802f05dc033400f847e0082003c9490b1a2452002c00f03d6044401c8339000a02cc7e290df0b82102473d8e331cfe39d42bc8486800b00cc112800d067200e400781eb02220d7473d8e7d17a2005c00884e1000e00641c681eb067239f406a800500c22f743a483c101fe135a002c3391cfa001404f82dd172e394c2c8803080330e241ba83831df201a4256848520ba05f2003c35d000e17fc09d80188067003419c803903d60444632851104c613a400cc00501020d740038e7d0dc60062018c27100ad006628c8e7e801f00340f58111003202b40f481e703ba02bc04d800f052200c401f8039006a09840c683350ba2144480d831d056216fc1c6839100c2121427181508063130400c80a103d6044405681e903ce02bc007803100660984058833308120c7a058c5ff0672338c003403383d60444272852d081e0f142fe82b104be05ba018c4c10032028400881eb022202b40f481dd0136003c01884e50a5a17f419c825f1b2a03fc3a4806107be39e2018c019015e028401883b52072009c1d6403183d600640c685c105a2026c257838d072201845ed80328033003c00681eb02223d5426084c906fe02c421b843b1ae2004413080190bae174419e905d066a00c200cc1eb06fe132421d85c1016210cc2888fc70821003e5c8800d1eaa003c19f835b1cf1003e00784b703d61764288800d003202e403080d10dfe0512068c1811abe05e205cc3ad01ea03ec5ea40198032037c19c401980c2))) (q (q (ReplayFast.packedGroup 6 0x3603c807b001a450c00486f109f603ac015407b80f2005400680010b1630144ef82ac80f301ec1c691430112035c0678359017601e2044c07b071a450c22a80910112176c2ea85d905d60bcc0528585086a1fac02182cf209a01be19c806e81130e34004860d01120d4a03dc00901220a4404e800103d600341c390370d02314c03d916901861d3c1808b05027a1904206848501d203ba04ec0210012009c04e8015169602042a784db017a031c11285050e461bdc11e40c781ae013406740bd802e02840fb83690d82031c012409d8ada00240138015001a022c000896b0b161d1437a896b047a341c00b409183b602443b881db01220b7404e81ed2302023405e800112d600542c58fe4817b0bac325802309060d4c2c381930cfd027616380918122076c1b091630d3d02460ed80910306081a048c091013902c6065805d1a2902760ed808d04ce06e48244091811a064415681b920a1022e1c8896b002a00042c580550c0e450c1c58021070a0f3c33c855d1a4a033202ac08701160024260801d00a9022e0438391002a00042c5808b01a602f47da87770ef61b241b38bff10b1022e043808b01a21d3416882b08117162c32485a280531a9406f4015802a35140fb87150139005600a826501210056045800918d200546a281f7188e027200ac08b002a00a4048408b811602c46a2825100fe1dec7da809c8163022c0588015802a351404881f704a217941c880e111360272048c101012203f4070409181da03fc01380090162022a00ac09104b2022c12881c10029040657f8577013903fe57f860915fe03fc070801b01db2bfc6a281f701da2bf404e40ed81da094207fc25101fa2bfc006808b03f60dec6a240fd812209440088d4501da03ee0fb81b481731dd43074001800202e207cc0010861003e000800e8187000406140f78002046a037c00100dd0126000804880b3000402c404b8002012a040c001010103d6000824481e700042ce40ed80021bba074c00117a1038600083d281b3000440d40d580022c02069c001158d03460008a6e819b000448840c18002248205ec001149502860008a64813b000459140938002287a048c0011471023e00087f68117000456a407780022812036c001150d01ae0008ac080d3000441f4067800227da031c0011295018600089b280bf000451340518002274201fc00113dd00f6000898a8073000449940318002266a016c00112d9009600089ca802f00044b1401580022772005cc51004d001e22f80268003001c005801516be000200ac05f004a005400b84b51589005e02f803908e23fca00ac0250d36005417280170d5e1b043a9808b111200fa00bc00100160a4401c80070ada005401286a50d6e3ecc0308277011e15540348aa8801700c4003803d002e0094005808f00be02f456286270115005e045875d0d921d4c352808f000e15b400a8025108227a43f4806a8017001c0008265011e00e41c584cb005a005c83586190015005e01280390bd215ac010846109823b4475e8ba3002e470a016c0390ad6008411f8015067e018c6ea8be900a200b2000c067071a019c00081eb002a00842af800700ce0e4401c8fbf0eba1b243a986f309ce145c04984851d723d0c227406b9f66089c0484067800e019c000808b0eba1b24397859109063d6c3fc4067804a01aa01fc039002a00946518aa8807b15143974001804a00fc01e800100ee2902000c03d007e009401c8a79101a019c534806d07720002036c025007a00fc534808b0ea21bec01c8a7900ce001c0108d5300d9024e11e80838016009a033c08f006100fe01c8015004a00f412a8015012608ac01f803d004a001c64883710106019a049c03f007a00e400a80251462246c50c85550ccd00fe003803d007200941c58021057615ac84e87530d4a00fc518891b012627fc22a84a71e9a3ecc084802d14460e7c7448eb902ea07dc6d2409380121e6201fc03d047e0e2c84e87530d4a00e42b582bb004a001c00a822b11d600fc0048461098237aa01fc385071600842538acd1bbe0e7c562403d807a00c4045875d0d92210400a403d8072005401f808f0aaa00f201fc643000d00f64f98c09123900ee073809c80732d2c003c0390126022c00387511dc604ac494400780760e4401d8093018200e404587511dc6001c01f8949007a03b4050403f8182001c01c808b0eb61c5c10b81f721762ae2003c03b09a6024c060803901161d4c3528fb3044a005400381eb0a22136411382910ea200fc2f4836501161d4c3528f4d04a62e4c1cc872f198a124c090866d0519001e01c808b0ea61a9401f8391000e23ac7d980d3044a31942a9810b1239001e01f80070cce27ec2c68abe8183030406a8038818300ec006809309a600e4045875b0e2e00241c880270d7a245c2c689608127004401dc12b007e00ec7df87511dc6009434e403b807600fc18a403b807209640458025002a0e3c205803b159e16344ff403b81161d4c35b86a5004a23ac1728a3300760d0a00ac01500bf24b40664015804a017c00a87511dc63ed44e64015804a022c00a405f8722004484e875b00be241c1ce890880bf017c00880930aa64272049c05f1206085c4d4405f804a26544078011120100960128115011e022c3a9805f181e0894156811507b2022a042c3b31e06) (ReplayFast.packedGroup 6 0x12bc00b801480233f94019801c801700e400580050022006c2d082b2802300141c5800b08aa0214001830709663a1c01381a5000a11ac246814b023e33cc0bb817502ca2fec6d18d3b005e02fc0e680e3022e194432b86590c6604d406e80528017001400a80550002162c26e800b00060044069807701f203dc5a88507239a37d2008c58b0bc217e4694805e8007004c01c801906f6004c0058011000600140698081071602c2008c0130016006401c806d01ee036c67740038026002c01c80010022000401c80650032004c04380050716002c03483950002162c00a8047000600ec01a80788033000401c8ce90026002c01c81a500ee017c020800508d61c543a68fb5188a02dc0f880c50eea1a9435b8fb31e9a137c01b80e50716045c01086550829004e00980010032009401880230e2600fc07a8c0e806300042c780f50a11009600987230e2e1c7c00085e107da008e02f83970181006600980050716030c0008005071602ec2f0803d00a2163c3084013800a0e2c00980c3000a0e2c00080bb04ae0142009c009000a0e2c0208023010200e401280d300c6008400480d30be60a4400984bd0c1e03c43bc4013800a034c2f980010bc200ac00c8017002600541f5858b17ae2e843158ef31fca08a425f81f48033034c2f980010bc212bc142862b0b160062015c005000e178402780a5095e027431580298b160052012c023010200e400084ff0b162d2c00a4023801200141c580b10096034c06880050a2600042f0807f0ef6181c2d5858b095e00542598016803f000c00dc007013a0c7c00bc09d0027001c059400f815a3d12002c089001e004c602800506be3e9c4e186c105ca457400b80710125005e002915d180a1d9437b835f1f4e270c36082e51e4201c402f400f800a005c007801f00d5005e0098c05000a0164011801b002d008e02280308027001401180130012007a011c009002601aa00fc57701a5006e39c86c103ee3f440124013800a13fa008c22f00c100360c3802a800b0014000858b002a00345a58080801b17c40248043001a0d0400280010b1600542c780110026183c3ba877b0d4a1adc01486c9004640c41b38369045208bc3474013830a12bc25980c68023003402482e500860d041a28fa90d7608943bd85a31f6a004a006c0050002163c0068093003e01da006c011000a00042c58015001201ac006801b010e027420885b304920e4a008c01100870014000858f0126025402f401f80be00042c7800f0085004600280010b1600540048011003e0036031800901a601ac0fb800c803f01ac2258d150bf60272008c0090022007c0098048803f0dec0244011812a1c543a681f705a2458c00b40058022017400280150b1a012400f801303d6015a009c0d3005a004c06a405780ae312400b405788a6135403185f31f6a015c3ba401f8092024c02f801f018101760078005002a1634004809300be010e060804d001b02d40244005871a12140088005070e021402180271696012404080f301620032021c09d206d009e25983071d6d007e08980ab01f601da006c05f005a044c07d400589ce00440f5838d169600147b18511090a02041128049003e02f475c80f30162003200fc01100c2033400f802480473ecc01382fe803f139c00f8082803b07dc0314009800a0024045801d000200542c58023002e00c62bb802c8047000400a858b0bc2341a004c00918ce00744c38983069a0d442ed85d505e60174645802303ae077c22a804300dd008e4c18c670062008a02ecb4b010200244c385f1069a0bcc4c185910072182c63380cf020a175417085db044a1a2c17e80910d4612cc8614031869a0bcc1a8860b013621940488678800b00140048986805712cc03d80a90b8a02e2013c063022601aa00ccac30029003e008800b803a09645a580810002002c06480270061002e00e803d00560bac04782590022000400583850716047405d84f501ce003c11f80968017007403a801900fa002a015c01d001612cc047825900ce3d2c3ba86f3005608f400c402b870a027c08e4027802233a40004019803a024c012801100320004064808080330074049800b04b20044561800102520fac259858f014208c430386251de1002e04680a3003a09640058099004e029421d84208017007412c805d003219e401586850015017603980910149009e0468026803b002436e88af0146022c0438191014e017400e82f3050a08cc32781c2814f028c043819100221c8420880af031e112c0e281c303fe029a045c0090dba022a063c09d004d00861cd802081870eec01040bd8aae008205dc55d004102c61cf8020804f12a401340a58956009a04ec401004d0266201802681231014013408d832e009a039c465004d016e039805a80af17942634039807225ac02b4039807202266028057809234a4068403984ca015c01c40498092015e0fb871501a1012601c80570092005202bc58b00220002024c03901b20224000858f007e011c04380570d66009c00d80a1006a012405b80d08113004401c407d83de1dd203dc243093101e6246844880eb3ed402f404d83ee0302006c0d101a60b94068815b00590026004808b00120e2c063800d009a048c03a8005019601f411d400d85ba4342004c0090122003404681c322c6450c04c85bf0161)) (q (ReplayFast.packedGroup 3 0x3e01c80070966000c00085e10b1e1d1479588470dfa08c46fa82f8801b178402f858f07410026004800b000e12cc0078011001a034a008c5330029003e0078009001600e400384b300021784016806308b217cc1728fb50f021dd427c84fd181d003e004800b007200042f080111a5200b2003c019000a004c04580070016038404e8017014a12dc007805b07a900660028013011600e400085e10032226c674805e80330004002800b0026022c01c8ce90099004e01c800b002603dc0698015803a311a009c00b0002178400280130be6101c016801f0052341a009c5e1000a00ac0c284df0d761dec303860f0b16) (ReplayFast.packedGroup 1 0x41c88004800300240058001005a003c06040018012001c2598003000200341cb871104f5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28969 : (runProg 6 (evenMask 217) (s28969,get4 s28969 0) p28969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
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
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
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
  have good : Claims4 f s28969 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4268 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z805 u96 96),Z5230,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u102 Z1905 102),(R Z6870 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7593 u28 28) u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z287,(R Z4687 u124 124),Z287,Z287⟩,⟨(R Z996 u28 28),(R (R Z5410 u90 90) u124 124),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2212 u44 44),Z6989,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3503,(R Z7748 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4905 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R (R Z5759 u107 107) u124 124),Z1341,Z1341⟩,⟨(R Z2581 u34 34),Z7170,(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3722⟩,⟨⟨Z597,(R (R Z5057 u84 84) u90 90),Z597,Z597⟩,⟨(R u102 (R u98 Z1739 98) 102),(R Z6760 u44 44),(R u102 (R u98 Z1739 98) 102),(R u102 (R u98 Z1739 98) 102)⟩,⟨(R Z2745 u61 61),(R Z7419 u44 44),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4347,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z5277 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),(R Z6889 u85 85),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,Z7624,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z324 71),Z4745,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1095,(R (R Z5479 u107 107) u124 124),Z1095,Z1095⟩,⟨Z2336,(R Z7032 u44 44),Z2336,Z2336⟩,⟨Z3551,(R (R Z7778 u31 31) u44 44),Z3551,Z3551⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4935 u124 124),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1379,(R (R Z5809 u107 107) u124 124),Z1379,Z1379⟩,⟨Z2629,Z7225,Z2629,Z2629⟩,Z3780⟩,⟨⟨Z647,(R Z5096 u84 84),Z647,Z647⟩,⟨Z1787,Z6786,Z1787,Z1787⟩,⟨(R u120 Z2854 120),(R Z7470 u44 44),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4474,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z5321 u90 90),Z917,Z917⟩,⟨(R u48 Z2035 48),(R Z6920 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3378,(R Z7667 u85 85),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z340 7),(R Z4784 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5549 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7080,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3615,Z7832,Z3615,Z3615⟩⟩,⟨⟨Z540,Z4962,Z540,Z540⟩,⟨Z1447,Z6718,Z1447,Z1447⟩,⟨Z2661,(R Z7283 u44 44),Z2661,Z2661⟩,Z3825⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5136 u84 84) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1837,(R Z6814 u44 44),Z1837,Z1837⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z7505 u85 85),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4590 u107 107),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z966 u84 84),(R Z5377 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2117 121),(R Z6961 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,Z7713,Z3428,Z3428⟩⟩,⟨⟨Z387,Z4843,Z387,Z387⟩,⟨Z1235,(R Z5674 u107 107),Z1235,Z1235⟩,⟨(R u57 Z2521 57),Z7126,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3665⟩,⟨⟨Z580,Z5017,Z580,Z580⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6738 u28 28),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2689 u56 56),(R (R Z7358 u28 28) u44 44),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3868⟩,⟨⟨(R u71 Z745 71),(R Z5196 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1860 98),(R Z6842 u28 28),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7553 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4279 u90 90) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5249 u107 107),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u102 (R u98 Z1951 98) 102),Z6876,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u63 Z3228 63),(R Z7598 u31 31),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4703 u124 124),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1041,Z5444,Z1041,Z1041⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z6996 u28 28),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3512,(R Z7752 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z452,(R (R Z4912 u84 84) u107 107),Z452,Z452⟩,⟨(R (R Z1364 u28 28) u31 31),Z5774,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2586 u34 34),(R Z7192 u28 28),(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3738⟩,⟨⟨Z620,(R Z5069 u84 84),Z620,Z620⟩,⟨(R u98 Z1746 98),Z6766,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z7432 u85 85),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z5286,Z873,Z873⟩,⟨(R u71 Z2007 71),Z6894,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3339,Z7630,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z328 71),(R Z4751 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1102 u30 30),Z5494,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7046,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3568,(R (R Z7792 u31 31) u44 44),Z3568,Z3568⟩⟩,⟨⟨Z496,(R (R Z4943 u90 90) u107 107),Z496,Z496⟩,⟨Z1386,(R Z5830 u124 124),Z1386,Z1386⟩,⟨Z2642,(R Z7244 u44 44),Z2642,Z2642⟩,Z3789⟩,⟨⟨Z654,(R Z5105 u84 84),Z654,Z654⟩,⟨Z1791,Z6790,Z1791,Z1791⟩,⟨Z2863,(R Z7479 u44 44),Z2863,Z2863⟩,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4496,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,(R Z5335 u90 90),Z928,Z928⟩,⟨(R u120 Z2062 120),Z6933,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3385,(R Z7673 u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z344 7),(R Z4791 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5560,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7093,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3619,Z7842,Z3619,Z3619⟩⟩,⟨⟨(R Z545 u107 107),Z4975,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6722 u31 31),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2665,(R Z7288 u44 44),Z2665,Z2665⟩,Z3837⟩,⟨⟨Z705,(R Z5153 u84 84),Z705,Z705⟩,⟨(R u98 Z1847 98),(R (R Z6820 u31 31) u85 85),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u57 Z2945 57),Z7517,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4616 u107 107) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R (R Z5384 u90 90) u107 107),Z971,Z971⟩,⟨(R Z2131 u107 107),Z6966,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3443,Z7718,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z396 1),(R Z4859 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1250 57),Z5681,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2541 121),(R Z7134 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨Z585,(R Z5024 u107 107),Z585,Z585⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z6745,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R u120 Z2704 120),Z7380,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3876⟩,⟨⟨(R u71 Z751 71),(R Z5202 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1864,(R Z6846 u28 28),Z1864,Z1864⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7563 u44 44),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4291 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z5254,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6881,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7613,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4733 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,Z5450,Z1076,Z1076⟩,⟨Z2295,Z7017,Z2295,Z2295⟩,⟨Z3522,(R Z7757 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z458,(R (R Z4919 u84 84) u124 124),Z458,Z458⟩,⟨Z1370,(R Z5781 u124 124),Z1370,Z1370⟩,⟨(R (R Z2608 u118 118) u122 122),Z7199,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3758⟩,⟨⟨Z629,(R (R Z5078 u84 84) u90 90),Z629,Z629⟩,⟨(R u102 (R u98 Z1755 98) 102),Z6772,(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨Z2825,(R Z7440 u44 44),Z2825,Z2825⟩,Z4031⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4391,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,Z5298,Z882,Z882⟩,⟨(R u71 Z2016 71),Z6898,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R (R Z7639 u44 44) u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z332 71),(R Z4758 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R Z5504 u124 124),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R u48 Z2402 48),(R Z7059 u31 31),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3575,Z7822,Z3575,Z3575⟩⟩,⟨⟨Z506,(R Z4948 u90 90),Z506,Z506⟩,⟨Z1391,(R Z5864 u124 124),Z1391,Z1391⟩,⟨Z2649,(R Z7255 u28 28),Z2649,Z2649⟩,Z3801⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5111 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1814,(R Z6797 u31 31),Z1814,Z1814⟩,⟨(R u120 Z2911 120),Z7486,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨Z161,(R Z4554 u107 107),Z161,Z161⟩,⟨Z940,(R Z5355 u90 90),Z940,Z940⟩,⟨Z2083,Z6939,Z2083,Z2083⟩,⟨Z3412,(R Z7686 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z364 71),Z4801,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5575 u124 124),Z1182,Z1182⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z7102,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3644,(R Z7849 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z551,Z4994,Z551,Z551⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R Z6727 u44 44),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨Z2670,Z7300,Z2670,Z2670⟩,Z3858⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1852,(R Z6829 u28 28),Z1852,Z1852⟩,⟨(R u121 Z2955 121),(R Z7526 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4631,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z977,(R Z5391 u90 90),Z977,Z977⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),(R Z6975 u85 85),(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,⟨Z3452,(R Z7728 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z415 65),Z4864,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5694,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2548 121),(R Z7154 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3707⟩,⟨⟨Z589,Z5031,Z589,Z589⟩,⟨(R Z1680 u34 34),Z6749,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2723,(R Z7399 u85 85),Z2723,Z2723⟩,Z3880⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z5216,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R Z1894 u38 38),(R (R Z6852 u31 31) u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7569 u31 31) u85 85),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4307 u90 90) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z5271,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),Z6885,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3320,Z7618,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z319 71),Z4739,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1083,Z5469,Z1083,Z1083⟩,⟨(R (R Z2318 u46 46) u61 61),Z7021,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3531,(R (R Z7764 u28 28) u44 44),Z3531,Z3531⟩⟩,⟨⟨Z464,(R Z4928 u107 107),Z464,Z464⟩,⟨Z1375,(R (R Z5794 u107 107) u124 124),Z1375,Z1375⟩,⟨Z2620,(R Z7218 u31 31),Z2620,Z2620⟩,Z3763⟩,⟨⟨Z637,(R (R Z5084 u84 84) u90 90),Z637,Z637⟩,⟨Z1768,Z6780,Z1768,Z1768⟩,⟨(R u63 Z2842 63),(R Z7448 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨Z88,Z4407,Z88,Z88⟩,⟨(R (R Z913 u66 66) u84 84),(R Z5308 u124 124),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u71 Z2022 71),Z6910,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R (R (R Z7648 u28 28) u44 44) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4766 u84 84) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5542 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7075,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3593,(R Z7828 u44 44),Z3593,Z3593⟩⟩,⟨⟨Z518,(R Z4957 u107 107),Z518,Z518⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z6409 u28 28),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2657,(R Z7274 u44 44),Z2657,Z2657⟩,Z3818⟩,⟨⟨Z680,(R Z5130 u84 84),Z680,Z680⟩,⟨Z1818,Z6805,Z1818,Z1818⟩,⟨(R u128 (R u120 Z2921 120) 128),Z7496,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨Z165,Z4571,Z165,Z165⟩,⟨Z954,(R (R Z5361 u90 90) u124 124),Z954,Z954⟩,⟨(R u57 Z2095 57),(R Z6947 u85 85),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,(R (R Z7693 u28 28) u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z368 71),(R Z4817 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u56 56),Z5667,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2507,(R Z7116 u85 85),Z2507,Z2507⟩,Z3651⟩,⟨⟨Z576,(R Z5012 u107 107),Z576,Z576⟩,⟨Z1591,Z6732,Z1591,Z1591⟩,⟨Z2680,Z7325,Z2680,Z2680⟩,Z3862⟩,⟨⟨(R u71 Z736 71),(R (R Z5181 u84 84) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1856 98),(R Z6835 u44 44),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u121 Z2962 121),Z7547,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨Z268,(R Z4644 u124 124),Z268,Z268⟩,⟨Z986,(R Z5403 u90 90),Z986,Z986⟩,⟨Z2204,(R Z6979 u85 85),Z2204,Z2204⟩,⟨Z3489,(R (R (R Z7737 u28 28) u31 31) u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z424 65),(R Z4881 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5753 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2561,(R Z7163 u44 44),Z2561,Z2561⟩,Z3715⟩,⟨⟨Z593,Z5043,Z593,Z593⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6755 u31 31),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2735,Z7412,Z2735,Z2735⟩,Z3885⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z5223,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u102 Z1899 102),(R Z6865 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3033 57),(R (R Z7588 u28 28) u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4274 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u112 112),Z5231,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1911,Z6871,Z1911,Z1911⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7594 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4688 u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1032,(R (R Z5413 u90 90) u124 124),Z1032,Z1032⟩,⟨Z2283,Z6990,Z2283,Z2283⟩,⟨Z3505,(R Z7749 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z436,(R Z4907 u84 84),Z436,Z436⟩,⟨Z1355,Z5762,Z1355,Z1355⟩,⟨Z2582,Z7171,Z2582,Z2582⟩,Z3733⟩,⟨⟨Z598,(R Z5058 u84 84),Z598,Z598⟩,⟨(R u98 Z1741 98),Z6761,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7421,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4363 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z859 u85 85),(R Z5279 u107 107),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u7 Z1995 7),Z6890,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3328,Z7625,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z325 71),Z4746,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1097 u30 30),Z5482,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2339,Z7034,Z2339,Z2339⟩,⟨Z3563,(R Z7779 u31 31),Z3563,Z3563⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z4937 u90 90),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1381,(R (R Z5812 u107 107) u124 124),Z1381,Z1381⟩,⟨Z2632,(R Z7232 u85 85),Z2632,Z2632⟩,Z3782⟩,⟨⟨Z651,(R Z5097 u84 84),Z651,Z651⟩,⟨Z1788,Z6787,Z1788,Z1788⟩,⟨(R u120 Z2855 120),Z7471,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,(R Z5323 u90 90),Z919,Z919⟩,⟨(R u48 Z2048 48),(R Z6923 u31 31),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3380,(R Z7668 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z341 7),(R Z4787 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5551 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7081,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3616,Z7835,Z3616,Z3616⟩⟩,⟨⟨(R Z541 u107 107),Z4967,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z6719 u85 85),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2662,Z7284,Z2662,Z2662⟩,Z3830⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5149 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1839 u34 34) u44 44),Z6815,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u57 Z2939 57),(R Z7506 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4603 u107 107),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R Z967 u84 84),(R Z5378 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2119 121),(R Z6962 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,(R Z7714 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z389 1),Z4844,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5675 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2524 57),(R Z7130 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3666⟩,⟨⟨Z581,(R Z5019 u124 124),Z581,Z581⟩,⟨(R (R Z1604 u96 96) u127 127),Z6742,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2691 u56 56),(R (R Z7366 u31 31) u44 44),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3873⟩,⟨⟨(R u71 Z746 71),(R Z5198 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1861,(R Z6843 u28 28),Z1861,Z1861⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7557 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4283 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z810 u96 96) u112 112),Z5250,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u102 Z1954 102),(R Z6878 u44 44),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7599 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4704 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,(R Z5445 u107 107),Z1044,Z1044⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z6997 u28 28) u44 44),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3517,(R Z7753 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z453,(R Z4915 u84 84),Z453,Z453⟩,⟨(R Z1365 u28 28),Z5775,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u98 Z2589 98),Z7195,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3739⟩,⟨⟨Z621,(R (R Z5071 u84 84) u124 124),Z621,Z621⟩,⟨(R u102 (R u98 Z1749 98) 102),(R Z6767 u85 85),(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,⟨(R u62 Z2777 62),(R Z7434 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4002⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4383,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z875,Z5287,Z875,Z875⟩,⟨(R u71 Z2010 71),Z6895,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3341,Z7631,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4752 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,Z5495,Z1114,Z1114⟩,⟨(R (R Z2346 u110 110) u125 125),Z7048,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3570,(R Z7795 u31 31),Z3570,Z3570⟩⟩,⟨⟨Z499,(R Z4944 u90 90),Z499,Z499⟩,⟨Z1388,(R Z5833 u124 124),Z1388,Z1388⟩,⟨Z2645,(R Z7250 u28 28),Z2645,Z2645⟩,Z3795⟩,⟨⟨Z657,(R (R Z5106 u84 84) u107 107),Z657,Z657⟩,⟨Z1797,Z6791,Z1797,Z1797⟩,⟨(R Z2877 u127 127),Z7481,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4103⟩⟩,⟨⟨⟨Z141,Z4498,Z141,Z141⟩,⟨Z932,(R (R Z5338 u90 90) u124 124),Z932,Z932⟩,⟨(R u120 (R u102 Z2068 102) 120),(R Z6934 u85 85),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨Z3386,(R Z7676 u85 85),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z361 71),(R Z4793 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5564 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7096,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3620,(R Z7843 u44 44),Z3620,Z3620⟩⟩,⟨⟨Z546,(R Z4977 u124 124),Z546,Z546⟩,⟨Z1485,Z6724,Z1485,Z1485⟩,⟨Z2666,(R Z7289 u44 44),Z2666,Z2666⟩,Z3839⟩,⟨⟨(R u7 Z707 7),(R (R Z5155 u84 84) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1848 98),(R Z6823 u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2946 57),(R Z7518 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4626,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R (R Z5385 u90 90) u107 107),Z973,Z973⟩,⟨Z2136,Z6969,Z2136,Z2136⟩,⟨Z3445,(R Z7723 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z398 1),Z4860,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5683,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2542 121),(R Z7135 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨Z586,(R Z5025 u107 107),Z586,Z586⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6746,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R (R Z2716 u84 84) u124 124),Z7381,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,Z3877⟩,⟨⟨Z754,(R Z5203 u90 90),Z754,Z754⟩,⟨Z1871,(R Z6847 u28 28),Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z7564,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4292 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5256 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z6882,Z1977,Z1977⟩,⟨Z3317,(R Z7614 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z316 7),Z4734,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,(R Z5452 u124 124),Z1077,Z1077⟩,⟨Z2308,(R Z7018 u44 44),Z2308,Z2308⟩,⟨Z3524,(R (R Z7759 u28 28) u44 44),Z3524,Z3524⟩⟩,⟨⟨Z459,(R Z4921 u90 90),Z459,Z459⟩,⟨Z1372,(R Z5784 u124 124),Z1372,Z1372⟩,⟨Z2613,Z7200,Z2613,Z2613⟩,Z3759⟩,⟨⟨Z631,(R (R Z5080 u84 84) u90 90),Z631,Z631⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z6775 u44 44),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R u63 Z2836 63),Z7442,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4399,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z887,Z5299,Z887,Z887⟩,⟨(R u71 Z2018 71),Z6899,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R (R (R Z7643 u28 28) u31 31) u85 85),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4759 u84 84) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5523 u107 107),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7070 u85 85),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3579,(R Z7823 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z512,(R (R Z4950 u90 90) u124 124),Z512,Z512⟩,⟨Z1392,Z6029,Z1392,Z1392⟩,⟨Z2652,(R (R Z7261 u31 31) u44 44),Z2652,Z2652⟩,Z3803⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5113 u84 84) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1815 u107 107),Z6799,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7487,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z162,Z4559,Z162,Z162⟩,⟨Z941,(R Z5357 u90 90),Z941,Z941⟩,⟨(R u57 Z2086 57),Z6940,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,(R (R Z7688 u28 28) u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z365 71),Z4807,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1187 32),(R Z5579 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z7104,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3645,(R Z7850 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z557,Z4996,Z557,Z557⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),Z6728,(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨Z2674,(R Z7316 u44 44),Z2674,Z2674⟩,Z3859⟩,⟨⟨(R u7 Z720 7),(R Z5168 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1853,(R Z6830 u31 31),Z1853,Z1853⟩,⟨(R u121 Z2956 121),(R (R Z7527 u28 28) u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4635,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z980,(R Z5392 u90 90),Z980,Z980⟩,⟨(R u98 Z2164 98),(R Z6976 u85 85),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3454,(R (R Z7734 u28 28) u31 31),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z418 65),(R Z4866 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5696 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2550 121),Z7155,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708⟩,⟨⟨Z590,Z5032,Z590,Z590⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6751,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2725,Z7400,Z2725,Z2725⟩,Z3881⟩,⟨⟨(R u32 Z770 32),Z5217,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1895 u38 38),(R Z6853 u31 31),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7578 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4308 u90 90) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z5272,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),Z6886,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,Z7621,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z320 71),Z4741,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5473 u107 107),Z1088,Z1088⟩,⟨(R (R Z2319 u46 46) u61 61),Z7028,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3545,(R (R Z7765 u28 28) u44 44),Z3545,Z3545⟩⟩,⟨⟨Z467,Z4931,Z467,Z467⟩,⟨Z1376,(R Z5802 u107 107),Z1376,Z1376⟩,⟨Z2623,Z7220,Z2623,Z2623⟩,Z3764⟩,⟨⟨Z641,(R (R (R Z5086 u84 84) u90 90) u124 124),Z641,Z641⟩,⟨Z1770,(R Z6781 u85 85),Z1770,Z1770⟩,⟨(R u63 Z2843 63),(R (R Z7449 u28 28) u44 44),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4414 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5315 u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6912,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R (R Z7650 u28 28) u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),(R Z4768 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5543,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7077,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3596,(R Z7829 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z519,Z4958,Z519,Z519⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z6713,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2658,Z7275,Z2658,Z2658⟩,Z3821⟩,⟨⟨Z683,(R Z5132 u84 84),Z683,Z683⟩,⟨Z1824,(R Z6808 u28 28),Z1824,Z1824⟩,⟨(R u128 (R u120 Z2922 120) 128),(R Z7497 u44 44),(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨Z166,Z4574,Z166,Z166⟩,⟨Z958,(R (R Z5373 u90 90) u107 107),Z958,Z958⟩,⟨(R u57 Z2097 57),Z6948,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3424,(R Z7694 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z369 71),Z4820,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1212 120),Z5668,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2509 57),(R Z7118 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3658⟩,⟨⟨Z577,Z5013,Z577,Z577⟩,⟨(R Z1600 u96 96),Z6733,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2681,(R Z7337 u85 85),Z2681,Z2681⟩,Z3863⟩,⟨⟨(R u71 Z739 71),(R (R Z5185 u84 84) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1857 98),Z6836,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2963 121),(R Z7548 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4189 u90 90)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4674,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z989,(R Z5404 u90 90),Z989,Z989⟩,⟨Z2207,(R Z6980 u85 85),Z2207,Z2207⟩,⟨Z3491,(R (R Z7738 u28 28) u31 31),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z427 65),Z4890,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5755 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2564,Z7165,Z2564,Z2564⟩,Z3716⟩,⟨⟨Z594,(R Z5045 u124 124),Z594,Z594⟩,⟨(R u65 Z1698 65),Z6757,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2738,(R Z7413 u28 28),Z2738,Z2738⟩,Z3886⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z5225,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u102 Z1900 102),Z6866,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z3034 57),(R Z7590 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4259 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4275 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5233 u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1914,(R Z6874 u44 44),Z1914,Z1914⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7595 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u102 Z289 102),Z4695,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1036,Z5426,Z1036,Z1036⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z6992 u28 28) u31 31),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3506,(R (R Z7750 u28 28) u44 44),Z3506,Z3506⟩⟩,⟨⟨Z440,(R Z4909 u84 84),Z440,Z440⟩,⟨Z1361,Z5764,Z1361,Z1361⟩,⟨(R Z2584 u34 34),Z7172,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3735⟩,⟨⟨Z599,(R Z5061 u84 84),Z599,Z599⟩,⟨(R u102 (R u98 Z1743 98) 102),Z6762,(R u102 (R u98 Z1743 98) 102),(R u102 (R u98 Z1743 98) 102)⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z7427 u85 85),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4364 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z5281 u107 107),Z864,Z864⟩,⟨(R u7 Z1996 7),(R Z6891 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3333,(R Z7627 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z326 71),Z4747,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1098 u30 30),Z5483,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7040,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3564,(R Z7784 u31 31),Z3564,Z3564⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z4940 u90 90),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1384,Z5824,Z1384,Z1384⟩,⟨Z2633,Z7241,Z2633,Z2633⟩,Z3784⟩,⟨⟨Z652,(R (R Z5100 u84 84) u124 124),Z652,Z652⟩,⟨Z1789,Z6788,Z1789,Z1789⟩,⟨(R u120 Z2857 120),Z7472,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4482,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z922,(R (R Z5325 u90 90) u124 124),Z922,Z922⟩,⟨(R (R Z2053 u38 38) u56 56),Z6925,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3382,(R (R Z7669 u44 44) u85 85),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z342 7),(R Z4789 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5553 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7085 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3617,(R Z7837 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R Z543 u107 107),(R Z4970 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6720,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2663,Z7285,Z2663,Z2663⟩,Z3833⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5151 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1845 98),Z6817,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z2940 57),(R (R Z7508 u44 44) u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4614 u107 107) u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z968 u84 84),(R (R Z5380 u90 90) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2126 121),Z6964,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3437,Z7715,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z392 1),Z4845,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5676 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2535 121),(R Z7132 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3668⟩,⟨⟨Z582,(R Z5021 u107 107),Z582,Z582⟩,⟨(R Z1605 u127 127),Z6743,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u120 Z2693 120),Z7377,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3874⟩,⟨⟨(R u71 Z748 71),(R (R Z5199 u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1862,(R (R Z6844 u28 28) u44 44),Z1862,Z1862⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7559,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4289 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z5252,Z811,Z811⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6879 u44 44),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7602 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4715 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,Z5446,Z1046,Z1046⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z6999 u28 28),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3519,(R Z7754 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z456,(R Z4916 u84 84),Z456,Z456⟩,⟨Z1368,(R Z5777 u124 124),Z1368,Z1368⟩,⟨(R u98 Z2596 98),Z7197,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3741⟩,⟨⟨Z626,(R (R Z5073 u84 84) u90 90),Z626,Z626⟩,⟨(R u102 (R u98 Z1750 98) 102),(R Z6769 u28 28),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨(R u62 Z2781 62),Z7437,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4384,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z877,Z5288,Z877,Z877⟩,⟨(R u71 Z2012 71),Z6896,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3351,Z7632,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z330 71),(R Z4753 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z5497 u124 124),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R Z2347 u125 125),(R Z7049 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3572,(R Z7819 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z500,(R Z4946 u90 90),Z500,Z500⟩,⟨Z1389,(R Z5855 u124 124),Z1389,Z1389⟩,⟨Z2646,(R Z7252 u28 28),Z2646,Z2646⟩,Z3799⟩,⟨⟨Z663,(R Z5109 u84 84),Z663,Z663⟩,⟨Z1803,Z6792,Z1803,Z1803⟩,⟨(R u128 (R u120 Z2909 120) 128),(R Z7483 u44 44),(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨Z156,(R Z4506 u124 124),Z156,Z156⟩,⟨Z935,(R Z5353 u90 90),Z935,Z935⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6935,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3388,(R (R Z7683 u44 44) u85 85),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z362 71),(R Z4794 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5572,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2463 48),(R Z7097 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3627,(R Z7844 u44 44),Z3627,Z3627⟩⟩,⟨⟨Z547,Z4992,Z547,Z547⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z6725,(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨Z2668,Z7292,Z2668,Z2668⟩,Z3840⟩,⟨⟨(R u7 Z710 7),(R (R Z5159 u84 84) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1849,(R Z6824 u85 85),Z1849,Z1849⟩,⟨(R u57 Z2947 57),(R (R Z7522 u28 28) u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4627,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z974,(R (R Z5386 u90 90) u107 107),Z974,Z974⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R Z6972 u28 28) u85 85),(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨Z3446,Z7725,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z401 1),Z4862,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R Z5685 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2544 121),(R Z7140 u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩,⟨⟨Z587,(R (R Z5027 u107 107) u124 124),Z587,Z587⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z6747,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2719,(R Z7392 u44 44),Z2719,Z2719⟩,Z3878⟩,⟨⟨Z758,(R Z5204 u90 90),Z758,Z758⟩,⟨Z1883,(R Z6849 u31 31),Z1883,Z1883⟩,⟨(R u57 Z3021 57),Z7566,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4298 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R Z5268 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1981 7),Z6883,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z317 7),(R Z4735 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5464 u107 107),Z1079,Z1079⟩,⟨Z2310,Z7019,Z2310,Z2310⟩,⟨Z3525,(R Z7761 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z460,Z4923,Z460,Z460⟩,⟨Z1373,(R Z5790 u107 107),Z1373,Z1373⟩,⟨Z2616,(R Z7211 u44 44),Z2616,Z2616⟩,Z3760⟩,⟨⟨Z632,(R (R Z5082 u84 84) u90 90),Z632,Z632⟩,⟨Z1765,Z6776,Z1765,Z1765⟩,⟨Z2838,(R (R Z7444 u28 28) u31 31),Z2838,Z2838⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4400,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,(R Z5301 u124 124),Z897,Z897⟩,⟨(R u71 Z2019 71),Z6900,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,(R (R Z7645 u28 28) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z334,(R Z4762 u84 84),Z334,Z334⟩,⟨(R (R Z1128 u94 94) u118 118),Z5524,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7072 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3589,Z7825,Z3589,Z3589⟩⟩,⟨⟨Z514,Z4954,Z514,Z514⟩,⟨Z1393,Z6073,Z1393,Z1393⟩,⟨Z2655,Z7272,Z2655,Z2655⟩,Z3805⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5128 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1816 u107 107),Z6801,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7488,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨Z163,Z4566,Z163,Z163⟩,⟨Z942,(R Z5358 u90 90),Z942,Z942⟩,⟨(R u57 Z2089 57),Z6941,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,(R Z7690 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z366 71),Z4809,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1193 32),(R Z5582 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z7105,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3647,Z7852,Z3647,Z3647⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4997,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1499 u85 85) u125 125),Z6729,(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨Z2675,(R Z7322 u28 28),Z2675,Z2675⟩,Z3860⟩,⟨⟨(R u7 Z723 7),(R (R Z5170 u84 84) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1854,Z6832,Z1854,Z1854⟩,⟨(R u121 Z2957 121),(R Z7529 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4642 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,(R Z5393 u90 90),Z982,Z982⟩,⟨(R u98 Z2177 98),(R Z6977 u85 85),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3456,(R (R Z7735 u28 28) u31 31),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z421 65),(R Z4868 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u90 90),(R Z5700 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2551 121),Z7158,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3710⟩,⟨⟨Z591,(R Z5034 u124 124),Z591,Z591⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6752 u85 85),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2729,Z7404,Z2729,Z2729⟩,Z3882⟩,⟨⟨(R u32 Z772 32),Z5218,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1897,Z6863,Z1897,Z1897⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7583,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4315,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z5273,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z6887,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,Z7622,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z321 71),(R Z4742 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1089,(R Z5475 u107 107),Z1089,Z1089⟩,⟨(R (R Z2320 u46 46) u61 61),Z7029,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,(R Z7768 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z473,Z4932,Z473,Z473⟩,⟨Z1377,(R Z5803 u107 107),Z1377,Z1377⟩,⟨Z2625,Z7222,Z2625,Z2625⟩,Z3776⟩,⟨⟨Z644,(R Z5090 u84 84),Z644,Z644⟩,⟨Z1771,Z6782,Z1771,Z1771⟩,⟨(R Z2848 u56 56),(R Z7451 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4415 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z915 u66 66) u90 90),(R Z5317 u90 90),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z2024,(R Z6913 u44 44),Z2024,Z2024⟩,⟨Z3375,(R (R (R Z7656 u31 31) u44 44) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z338 7),Z4778,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5545,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u63 Z2413 63),(R Z7078 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3613,Z7830,Z3613,Z3613⟩⟩,⟨⟨Z522,Z4960,Z522,Z522⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z6714,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2659,Z7276,Z2659,Z2659⟩,Z3823⟩,⟨⟨Z689,(R Z5133 u84 84),Z689,Z689⟩,⟨Z1825,Z6811,Z1825,Z1825⟩,⟨(R u120 Z2923 120),Z7500,(R u120 Z2923 120),(R u120 Z2923 120)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4582 u124 124),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z961,(R Z5374 u90 90),Z961,Z961⟩,⟨(R u57 Z2099 57),Z6954,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3425,(R Z7695 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z370 71),(R Z4824 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1224 120),(R Z5670 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2512 57),Z7121,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨Z578,Z5015,Z578,Z578⟩,⟨(R (R Z1601 u96 96) u127 127),Z6735,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2682,Z7346,Z2682,Z2682⟩,Z3864⟩,⟨⟨(R u71 Z740 71),(R (R Z5188 u84 84) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1858 98),(R (R Z6839 u28 28) u31 31),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7549,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4675,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z991 u28 28),(R (R Z5406 u90 90) u124 124),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2209,Z6985,Z2209,Z2209⟩,⟨Z3498,(R (R Z7739 u28 28) u31 31),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z428 65),(R Z4892 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1312 u28 28),(R Z5756 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2567,Z7166,Z2567,Z2567⟩,Z3718⟩,⟨⟨Z595,(R Z5049 u124 124),Z595,Z595⟩,⟨(R u65 Z1700 65),Z6758,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2740 u61 61),Z7416,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3895⟩,⟨⟨Z785,(R Z5226 u107 107),Z785,Z785⟩,⟨(R u102 Z1902 102),Z6867,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z3059 121),(R Z7591 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4260 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4278 u90 90) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z808 u96 96) u112 112),Z5248,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1923,Z6875,Z1923,Z1923⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7596 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4702 u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1038,(R Z5429 u124 124),Z1038,Z1038⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z6994 u28 28),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3508,(R Z7751 u28 28),Z3508,Z3508⟩⟩,⟨⟨Z450,(R Z4911 u84 84),Z450,Z450⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5766 u124 124),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2585 u34 34),Z7181,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3737⟩,⟨⟨Z609,(R Z5068 u84 84),Z609,Z609⟩,⟨(R u102 (R u98 Z1744 98) 102),Z6764,(R u102 (R u98 Z1744 98) 102),(R u102 (R u98 Z1744 98) 102)⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),(R Z7428 u85 85),(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4374,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,(R (R Z5283 u107 107) u124 124),Z866,Z866⟩,⟨(R u7 Z1997 7),(R Z6892 u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3337,(R Z7628 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z327 71),(R Z4749 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1101 u30 30),(R Z5486 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7043 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3566,(R (R Z7787 u31 31) u44 44),Z3566,Z3566⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z4942 u90 90),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1385,(R Z5826 u124 124),Z1385,Z1385⟩,⟨Z2635,Z7243,Z2635,Z2635⟩,Z3787⟩,⟨⟨Z653,(R Z5103 u84 84),Z653,Z653⟩,⟨Z1790,(R Z6789 u44 44),Z1790,Z1790⟩,⟨(R u120 Z2858 120),Z7474,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4098⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4494,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,(R Z5330 u90 90),Z926,Z926⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6932,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z3384,(R Z7671 u85 85),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4790 u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R (R Z5557 u107 107) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7090,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3618,Z7840,Z3618,Z3618⟩⟩,⟨⟨(R Z544 u107 107),Z4974,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z6721 u28 28),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2664,(R Z7287 u44 44),Z2664,Z2664⟩,Z3835⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5152 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1846 98),(R (R Z6819 u28 28) u85 85),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u57 Z2941 57),(R Z7512 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z4615 u107 107) u124 124),Z194,Z194⟩,⟨Z969,(R (R Z5382 u90 90) u107 107),Z969,Z969⟩,⟨(R u121 Z2128 121),Z6965,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,Z7716,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z395 1),(R Z4847 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),(R (R Z5678 u107 107) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2538 121),(R (R Z7133 u28 28) u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3670⟩,⟨⟨Z584,(R Z5023 u107 107),Z584,Z584⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R Z6744 u44 44),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R u120 Z2698 120),Z7378,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3875⟩,⟨⟨(R u71 Z749 71),(R Z5200 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1863,(R Z6845 u28 28),Z1863,Z1863⟩,⟨Z3018,(R Z7561 u44 44),Z3018,Z3018⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4290 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z5253,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z6880 u44 44),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7612,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4716 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,Z5448,Z1049,Z1049⟩,⟨(R (R Z2294 u112 112) u124 124),Z7016,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3521,(R (R Z7755 u28 28) u44 44),Z3521,Z3521⟩⟩,⟨⟨Z457,(R Z4917 u84 84),Z457,Z457⟩,⟨Z1369,Z5779,Z1369,Z1369⟩,⟨(R u98 Z2602 98),(R Z7198 u44 44),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3756⟩,⟨⟨Z628,(R (R Z5076 u84 84) u90 90),Z628,Z628⟩,⟨(R u98 Z1752 98),(R Z6770 u31 31),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u62 Z2790 62),Z7439,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4386 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z879,(R Z5290 u124 124),Z879,Z879⟩,⟨(R u71 Z2013 71),(R Z6897 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3352,(R Z7636 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z331 71),(R Z4756 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1125 u85 85) u118 118),(R Z5501 u124 124),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨Z2401,Z7051,Z2401,Z2401⟩,⟨Z3574,Z7821,Z3574,Z3574⟩⟩,⟨⟨Z503,(R Z4947 u90 90),Z503,Z503⟩,⟨Z1390,(R Z5858 u124 124),Z1390,Z1390⟩,⟨Z2647,(R (R Z7253 u28 28) u44 44),Z2647,Z2647⟩,Z3800⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5110 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1813 u107 107),(R Z6796 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2910 120),(R Z7484 u44 44),(R u120 Z2910 120),(R u120 Z2910 120)⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨Z160,(R Z4508 u124 124),Z160,Z160⟩,⟨Z938,(R (R Z5354 u90 90) u107 107),Z938,Z938⟩,⟨(R u120 Z2075 120),(R Z6937 u31 31),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3390,(R Z7685 u85 85),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4797 u90 90) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5573,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z7100,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3642,Z7848,Z3642,Z3642⟩⟩,⟨⟨Z548,(R Z4993 u107 107),Z548,Z548⟩,⟨(R (R Z1496 u94 94) u125 125),Z6726,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2669,(R Z7298 u31 31),Z2669,Z2669⟩,Z3854⟩,⟨⟨(R u7 Z714 7),(R (R Z5160 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1850,(R Z6826 u85 85),Z1850,Z1850⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7524 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4628,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R (R (R Z5388 u90 90) u107 107) u124 124),Z976,Z976⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z6973 u31 31) u85 85),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3451,(R Z7727 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z402 1),Z4863,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),Z5693,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2547 121),Z7153,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨Z588,Z5030,Z588,Z588⟩,⟨(R u1 Z1672 1),Z6748,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2722,Z7398,Z2722,Z2722⟩,Z3879⟩,⟨⟨(R u32 Z761 32),(R (R Z5206 u90 90) u124 124),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1893 u38 38),(R Z6850 u31 31),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3022 57),(R (R Z7568 u28 28) u85 85),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4306 u90 90) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),Z5269,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1984 7),Z6884,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,Z7616,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z318 71),Z4736,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z5467,Z1082,Z1082⟩,⟨(R (R Z2316 u46 46) u61 61),Z7020,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3528,(R (R Z7763 u28 28) u44 44),Z3528,Z3528⟩⟩,⟨⟨Z462,Z4927,Z462,Z462⟩,⟨Z1374,(R Z5792 u107 107),Z1374,Z1374⟩,⟨Z2619,(R Z7217 u28 28),Z2619,Z2619⟩,Z3762⟩,⟨⟨Z635,(R (R Z5083 u84 84) u90 90),Z635,Z635⟩,⟨Z1767,Z6779,Z1767,Z1767⟩,⟨(R u63 Z2839 63),(R Z7446 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4403,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5305 u124 124),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z6905 u85 85),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,(R (R Z7647 u28 28) u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z335 7),(R Z4764 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5530 u124 124),Z1129,Z1129⟩,⟨(R u48 Z2408 48),(R Z7073 u31 31),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3591,(R Z7827 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z515,Z4956,Z515,Z515⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z6149,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2656,Z7273,Z2656,Z2656⟩,Z3806⟩,⟨⟨Z679,(R (R Z5129 u84 84) u107 107),Z679,Z679⟩,⟨(R Z1817 u107 107),(R Z6802 u44 44),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2914 120),(R Z7491 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨Z164,Z4567,Z164,Z164⟩,⟨Z943,(R Z5359 u90 90),Z943,Z943⟩,⟨(R u57 Z2091 57),Z6944,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3417,(R Z7692 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z367 71),(R Z4811 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1194,(R Z5663 u107 107),Z1194,Z1194⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z7112 u85 85),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,Z3649⟩,⟨⟨Z575,(R Z5000 u124 124),Z575,Z575⟩,⟨Z1590,Z6731,Z1590,Z1590⟩,⟨Z2676,(R Z7323 u31 31),Z2676,Z2676⟩,Z3861⟩,⟨⟨(R u71 Z733 71),(R Z5178 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1855 98),Z6834,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u121 Z2961 121),(R (R Z7535 u31 31) u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4183 u84 84) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z4643 u124 124),Z247,Z247⟩,⟨Z983,(R (R Z5395 u90 90) u124 124),Z983,Z983⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z6978 u44 44) u85 85),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3458,(R (R Z7736 u28 28) u31 31),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4874 u107 107) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,(R Z5703 u124 124),Z1296,Z1296⟩,⟨Z2560,Z7161,Z2560,Z2560⟩,Z3713⟩,⟨⟨Z592,Z5042,Z592,Z592⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6754 u28 28),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2731,Z7406,Z2731,Z2731⟩,Z3883⟩,⟨⟨(R u48 (R u32 Z774 32) 48),(R Z5220 u124 124),(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨(R u102 Z1898 102),Z6864,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z3032 57),(R Z7584 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4335 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z5275 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),Z6888,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3325,(R Z7623 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z322 71),Z4743,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1092,(R Z5477 u107 107),Z1092,Z1092⟩,⟨Z2334,(R Z7031 u44 44),Z2334,Z2334⟩,⟨Z3550,(R Z7777 u31 31),Z3550,Z3550⟩⟩,⟨⟨Z479,Z4933,Z479,Z479⟩,⟨Z1378,(R (R Z5805 u107 107) u124 124),Z1378,Z1378⟩,⟨Z2626,(R Z7223 u44 44),Z2626,Z2626⟩,Z3778⟩,⟨⟨Z646,(R Z5092 u84 84),Z646,Z646⟩,⟨Z1773,(R Z6783 u28 28),Z1773,Z1773⟩,⟨(R u120 Z2852 120),Z7469,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4068⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4416 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5318 u90 90) u107 107),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z2030,Z6915,Z2030,Z2030⟩,⟨Z3376,(R (R Z7657 u31 31) u85 85),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z339 7),(R Z4782 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5547,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u63 Z2420 63),Z7079,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3614,Z7831,Z3614,Z3614⟩⟩,⟨⟨Z525,Z4961,Z525,Z525⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z6716,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2660,Z7278,Z2660,Z2660⟩,Z3824⟩,⟨⟨(R Z700 u110 110),(R Z5134 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1828,Z6813,Z1828,Z1828⟩,⟨(R u128 (R u120 Z2924 120) 128),(R Z7501 u85 85),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4583 u124 124),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z964 u84 84),(R Z5376 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2115 121),(R Z6955 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,(R (R Z7701 u31 31) u44 44),Z3427,Z3427⟩⟩,⟨⟨Z386,Z4841,Z386,Z386⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5672 u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2518 57),Z7123,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨Z579,Z5016,Z579,Z579⟩,⟨(R (R Z1602 u96 96) u127 127),Z6737,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2686,(R Z7355 u28 28),Z2686,Z2686⟩,Z3866⟩,⟨⟨(R u71 Z742 71),(R Z5193 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1859 98),(R Z6841 u28 28),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7550,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4686 u124 124),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z992 u28 28),(R Z5408 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2210 u44 44),(R Z6988 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3501,(R (R Z7740 u28 28) u31 31),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z430 65),(R Z4899 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5757 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2573,(R Z7167 u44 44),Z2573,Z2573⟩,Z3719⟩,⟨⟨Z596,(R Z5052 u124 124),Z596,Z596⟩,⟨(R u65 Z1701 65),Z6759,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2744 u61 61),Z7418,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z3903 u84 84)⟩,⟨⟨Z795,Z5229,Z795,Z795⟩,⟨(R u102 Z1903 102),Z6869,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7592 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,(R Z4266 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28969 ok28969)
