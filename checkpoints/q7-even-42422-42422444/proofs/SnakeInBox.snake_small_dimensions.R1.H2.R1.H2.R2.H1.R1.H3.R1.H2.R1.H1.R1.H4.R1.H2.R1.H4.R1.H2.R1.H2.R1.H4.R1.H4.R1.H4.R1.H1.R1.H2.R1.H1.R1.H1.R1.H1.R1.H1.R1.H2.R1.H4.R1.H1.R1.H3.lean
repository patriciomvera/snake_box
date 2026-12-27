import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s35724 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14362116182) (lf 90117) (lf 90117)) (node (lf 3288719403) (lf 8486457131592242069548) (lf 3288719403) (lf 3288719403)) (node (lf 135254427492562) (lf 1053958868151599188) (lf 135254427492562) (lf 135254427492562)) (node (lf 3211543) (lf 7453367386077380771848) (lf 3211543) (lf 3211543))) (node (node (lf 112161730035853) (lf 6863008536317934354460) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120705079) (lf 8633995059783214399540) (lf 8120705079) (lf 8120705079)) (node (lf 1603345245796859940) (lf 137997836304392) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3424597) (lf 1044942875085275148) (lf 3424597) (lf 3424597))) (node (node (lf 1286284) (lf 8264916056523206393896) (lf 1286284) (lf 1286284)) (node (lf 116561454579844) (lf 9150548930943806783542) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449960527) (lf 16845094938) (lf 7449960527) (lf 7449960527)) (node (lf 3359103) (lf 127556502716442) (lf 3359103) (lf 3359103))) (node (node (lf 3288670247) (lf 8855446054063609479208) (lf 3288670247) (lf 3288670247)) (node (lf 5436465223) (lf 8634031095177303195712) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 138004280311896) (lf 8121147495) (lf 8121147495)) (node (lf 102266661453876) (lf 7674737355146901635140) (lf 102266661453876) (lf 102266661453876)))) (node (node (node (lf 106663500726404) (lf 15435874404) (lf 106663500726404) (lf 106663500726404)) (node (lf 132504104607917) (lf 8855446056262632734764) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762043093) (lf 9150593984532266614870) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162407) (lf 1044953869933281288) (lf 3162407) (lf 3162407))) (node (node (lf 1812111379) (lf 8855274910680699322396) (lf 1812111379) (lf 1812111379)) (node (lf 12550824107) (lf 8855401024664405458996) (lf 12550824107) (lf 12550824107)) (node (lf 131407143297191) (lf 1130484879725854732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 882786895388737556) (lf 3408225) (lf 3408225))) (node (node (lf 12013838499) (lf 7527091329569755938856) (lf 12013838499) (lf 12013838499)) (node (lf 5436399625) (lf 8855491097756464660534) (lf 5436399625) (lf 5436399625)) (node (lf 1657386792661942320) (lf 1130496975964553252) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 864785690750451719) (lf 114355518177312) (lf 864785690750451719) (lf 864785690750451719))) (node (node (lf 128104984289417) (lf 7896017206044386557996) (lf 128104984289417) (lf 128104984289417)) (node (lf 132506252353741) (lf 8634085138372831739968) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 666607513386516488) (lf 2039929) (lf 2039929)) (node (lf 117659958689846) (lf 1044946177512521798) (lf 117659958689846) (lf 117659958689846)))) (node (node (node (lf 13221601413) (lf 7822176177757792567324) (lf 13221601413) (lf 13221601413)) (node (lf 12550856883) (lf 8043600170231632674868) (lf 12550856883) (lf 12550856883)) (node (lf 16779010250) (lf 1053962166686482522) (lf 16779010250) (lf 16779010250)) (node (lf 3473717) (lf 666609716973174796) (lf 3473717) (lf 3473717))) (node (node (lf 117110136348821) (lf 8265096193911231774748) (lf 117110136348821) (lf 117110136348821)) (node (lf 12886425782) (lf 1116991671688265780) (lf 12886425782) (lf 12886425782)) (node (lf 1117024664621465768) (lf 134700106776596) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3441003) (lf 891794096388620308) (lf 3441003) (lf 3441003))) (node (node (lf 99517145063587) (lf 7822284270745919422504) (lf 99517145063587) (lf 99517145063587)) (node (lf 120410282221763) (lf 9150503897146556252218) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 1130500274902138922) (lf 974931) (lf 974931)) (node (lf 131951865233436) (lf 1044942876695887908) (lf 131951865233436) (lf 131951865233436))) (node (node (lf 129205167038635) (lf 9150404810258172526636) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430134419) (lf 9150539935839179931724) (lf 14430134419) (lf 14430134419)) (node (lf 25636552814) (lf 127552475840520) (lf 25636552814) (lf 25636552814)) (node (lf 128655343566906) (lf 127557845106776) (lf 128655343566906) (lf 128655343566906)))) (node (node (node (lf 11275411588) (lf 8633850931400998748188) (lf 11275411588) (lf 11275411588)) (node (lf 134152566751396) (lf 7527136372163099492404) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843416) (lf 9150639026026098540640) (lf 1843416) (lf 1843416)) (node (lf 3342663) (lf 936825693675978764) (lf 3342663) (lf 3342663))) (node (node (lf 10404224881745549475850) (lf 8855446047466539712540) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13624729795) (lf 7822338321638029361206) (lf 13624729795) (lf 13624729795)) (node (lf 16175177963) (lf 138001863180310) (lf 16175177963) (lf 16175177963)) (node (lf 3252619) (lf 936856480001851414) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120682653817520134) (lf 8634031081983163662376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495237412451287052) (lf 8855491099955487916090) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056403) (lf 1130517868833275972) (lf 2056403) (lf 2056403)) (node (lf 136350717116456) (lf 7969930279830390702118) (lf 136350717116456) (lf 136350717116456))) (node (node (lf 11068316684945203691532) (lf 8265006130714777223212) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1098997070630109380) (lf 9150639015030982262860) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260681) (lf 6272640657369000624136) (lf 3260681) (lf 3260681)) (lf 123158993305676)))) (node (node (node (node (lf 286727) (lf 136353804124246) (lf 286727) (lf 286727)) (node (lf 7449468971) (lf 8043744281021662281772) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 9150621005030519259220) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 1044942874816839688) (lf 3326231) (lf 3326231))) (node (node (lf 9961593105863934033926) (lf 8043600157037493141532) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 8120606761) (lf 8043735278220454035508) (lf 8120606761) (lf 8120606761)) (node (lf 13208400242012121219110) (lf 1130496974085505032) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359063) (lf 1044949472155140108) (lf 3359063) (lf 3359063))) (node (node (lf 53330676293661) (lf 8855211866882985787432) (lf 53330676293661) (lf 53330676293661)) (node (lf 6912925767) (lf 8855419040162426601526) (lf 6912925767) (lf 6912925767)) (node (lf 110620845065368920025317422) (lf 137999849668640) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473791) (lf 127557845057562) (lf 3473791) (lf 3473791))) (node (node (lf 26940786647049) (lf 1116985074618499112) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 8265105220901695832128) (lf 6375989323) (lf 6375989323)) (node (lf 974935) (lf 130857453920366) (lf 974935) (lf 974935)) (node (lf 117659824472116) (lf 8781541999571487998020) (lf 117659824472116) (lf 117659824472116)))) (node (node (node (lf 2483101701) (lf 128658296356966) (lf 2483101701) (lf 2483101701)) (node (lf 131954281685164) (lf 1116987273641754668) (lf 131954281685164) (lf 131954281685164)) (node (lf 123159866687700) (lf 1117010363385938006) (lf 123159866687700) (lf 123159866687700)) (node (lf 3309863) (lf 666609712141336588) (lf 3309863) (lf 3309863))) (node (node (lf 14161191059) (lf 7896071240443822080028) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 8486484157588052852788) (lf 4094124077) (lf 4094124077)) (node (lf 8781695141208057757862) (lf 137998104789004) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 972858889278324756) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 8264961092519480180776) (lf 15235080355) (lf 15235080355)) (node (lf 5973254153) (lf 7822284280641524072506) (lf 5973254153) (lf 5973254153)) (node (lf 132507192074417) (lf 1130514568150859812) (lf 132507192074417) (lf 132507192074417)) (node (lf 98966515908636) (lf 6494001601647080685604) (lf 98966515908636) (lf 98966515908636))) (node (node (lf 1044928033423917192) (lf 8486313016404165951532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131956429430988) (lf 1053947873035321408) (lf 131956429430988) (lf 131956429430988)) (node (lf 136905708437736) (lf 1044916486537379848) (lf 136905708437736) (lf 136905708437736)) (node (lf 126456051843126) (lf 972886377472131142) (lf 126456051843126) (lf 126456051843126)))) (node (node (node (lf 73735) (lf 8633832917002489233436) (lf 73735) (lf 73735)) (node (lf 12550824083) (lf 8633895980591412068404) (lf 12550824083) (lf 12550824083)) (node (lf 6510338127) (lf 8855473103149164445786) (lf 6510338127) (lf 6510338127)) (node (lf 3277113) (lf 738667307118805004) (lf 3277113) (lf 3277113))) (node (node (lf 954862087519248530) (lf 8855392004271011168284) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362477601) (lf 9150639001836842729524) (lf 4362477601) (lf 4362477601)) (node (lf 1630363545429098570) (lf 1130496974890811412) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3309935) (lf 1044953870738587668) (lf 3309935) (lf 3309935))) (node (node (lf 99517145063557) (lf 8486367057400671240232) (lf 99517145063557) (lf 99517145063557)) (node (lf 119860459299010) (lf 8486466146488078221370) (lf 119860459299010) (lf 119860459299010)) (node (lf 679987) (lf 138000118562858) (lf 679987) (lf 679987)) (node (lf 100066832859176) (lf 7969930278730879074340) (lf 100066832859176) (lf 100066832859176))) (node (node (lf 128655344107691) (lf 7896044227642150830124) (lf 128655344107691) (lf 128655344107691)) (node (lf 1744981) (lf 8265123241897275113548) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 127552475889672) (lf 3195139) (lf 3195139)) (lf 116561118134336))) (node (node (node (lf 614411) (lf 6862999529118679597084) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 8265006135112823734324) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 1117019159478976612) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 6125057699778824273932) (lf 3490121) (lf 3490121))) (node (node (lf 18143888236565) (lf 1116978477548732444) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 7896161326730020814902) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 16845094934) (lf 16175177901) (lf 16175177901)) (node (lf 3449251) (lf 114355518177302) (lf 3449251) (lf 3449251))) (node (node (lf 127004935774371) (lf 8265105207707556298792) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724082829) (lf 7896125303430559924288) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 1130534361507938372) (lf 1728691) (lf 1728691)) (node (lf 105564659515436) (lf 1071984265803972646) (lf 105564659515436) (lf 105564659515436))) (node (node (lf 130304007577771) (lf 8855301941074556616748) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098997070629994644) (lf 8486466160781729382484) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244301) (lf 7453232278088559411208) (lf 3244301) (lf 3244301)) (lf 131955086458956)))) (node (node (node (node (lf 548883) (lf 128657491050586) (lf 548883) (lf 548883)) (node (lf 35737416605737) (lf 9150548925446248644652) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288983) (lf 981902373222563926) (lf 6510288983) (lf 6510288983)) (node (lf 3277083) (lf 891787499318853640) (lf 3277083) (lf 3277083))) (node (node (lf 5435957261) (lf 9150404801462079504412) (lf 5435957261) (lf 5435957261)) (node (lf 1405189058732654632) (lf 8634031088580233429044) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 128108608643271) (lf 1130514566271811592) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 882786895388655636) (lf 3359067) (lf 3359067))) (node (node (lf 1297089473536073744) (lf 7084360464600666636328) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 15436669122) (lf 8634085132875273601078) (lf 15436669122) (lf 15436669122)) (node (lf 131957436268774) (lf 138002265882656) (lf 131957436268774) (lf 131957436268774)) (node (lf 12482723847) (lf 936839987327189024) (lf 12482723847) (lf 12482723847))) (node (node (lf 92919941079177) (lf 8855491090059883266088) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 8855401031261475225664) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 630578716367486984) (lf 7986667575) (lf 7986667575)) (node (lf 126455917625396) (lf 1044949475913236548) (lf 126455917625396) (lf 126455917625396)))) (node (node (node (lf 4630618117) (lf 136355146301546) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 8855491092258906521644) (lf 3691421747) (lf 3691421747)) (node (lf 136354476007636) (lf 9150639020528540401750) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867))) (node (node (lf 10182981046450943836164) (lf 8486367050803601473564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362575901) (lf 1008905279289163828) (lf 4362575901) (lf 4362575901)) (node (lf 136905372803303) (lf 792710508083281932) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506533) (lf 7305793440084505690132) (lf 3506533) (lf 3506533))) (node (node (lf 1351717) (lf 7084387486198430908456) (lf 1351717) (lf 1351717)) (node (lf 1477229061658427400) (lf 864793389747929146) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 132507057660081) (lf 1130496976098770982) (lf 132507057660081) (lf 132507057660081)) (node (lf 112160655638556) (lf 1044926384021225508) (lf 112160655638556) (lf 112160655638556))) (node (node (lf 32438747504683) (lf 6863008545114027376684) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107603027) (lf 8855473088855513284672) (lf 6107603027) (lf 6107603027)) (node (lf 2056427) (lf 747672307484508168) (lf 2056427) (lf 2056427)) (node (lf 105565599039546) (lf 1071984267951456326) (lf 105565599039546) (lf 105565599039546)))) (node (node (node (lf 1122313) (lf 6715389547731715719196) (lf 1122313) (lf 1122313)) (node (lf 3557187621) (lf 7527109350565335220276) (lf 3557187621) (lf 3557187621)) (node (lf 53332690018385) (lf 1035951066443448416) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 936825693675896844) (lf 3440955) (lf 3440955))) (node (node (lf 1252030384766599174) (lf 8265123215508996046876) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 5033730115) (lf 7527136373262611120182) (lf 5033730115) (lf 5033730115)) (node (lf 131407546245323) (lf 138004279754772) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457393) (lf 882795691481792534) (lf 3457393) (lf 3457393))) (node (node (lf 774711505958748292) (lf 7822338313941447966760) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128657491845314) (lf 8855419042361449857082) (lf 128657491845314) (lf 128657491845314)) (node (lf 2007267) (lf 1103489672657010736) (lf 2007267) (lf 2007267)) (node (lf 116559507521576) (lf 1044931881713664038) (lf 116559507521576) (lf 116559507521576))) (node (node (lf 26941055131685) (lf 8486340038001930223660) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486623764) (lf 1008918473428697164) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3318163) (lf 7231862342004387381256) (lf 3318163) (lf 3318163)) (lf 12885721152))) (node (node (node (lf 81000833945388945089052676) (lf 7896017197248293535772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7986405399) (lf 8855301945472603127860) (lf 7986405399) (lf 7986405399)) (node (lf 15504007363) (lf 9150639029324633423974) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 1044925282898968588) (lf 3342667) (lf 3342667))) (node (node (lf 33537051025429) (lf 9150666010240467468316) (lf 33537051025429) (lf 33537051025429)) (node (lf 6778626117) (lf 8634031089679745056822) (lf 6778626117) (lf 6778626117)) (node (lf 62129856929895) (lf 137999715434522) (lf 62129856929895) (lf 62129856929895)) (node (lf 3219847) (lf 91262015504410) (lf 3219847) (lf 3219847))) (node (node (lf 126455112851618) (lf 8855401018067335692328) (lf 126455112851618) (lf 126455112851618)) (node (lf 130306155323533) (lf 8633995066380284166208) (lf 130306155323533) (lf 130306155323533)) (node (lf 958565) (lf 1130534361642156102) (lf 958565) (lf 958565)) (node (lf 119858310889516) (lf 1044943976610185258) (lf 119858310889516) (lf 119858310889516))) (node (node (lf 130304007577765) (lf 918828888695078956) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151174) (lf 8265123246295321624660) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 1044926382142177288) (lf 3211535) (lf 3211535)) (lf 123159530176596)))) (node (node (node (node (lf 1597573) (lf 126458870415456) (lf 1597573) (lf 1597573)) (node (lf 91880723694654925561987088) (lf 8855419034664868462636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769429) (lf 9150566962934502342742) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 1044946173351772168) (lf 3211553) (lf 3211553))) (node (node (lf 3288604689) (lf 8043618171436002656284) (lf 3288604689) (lf 3288604689)) (node (lf 1414163272303001642) (lf 8265105214304626065460) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 131407277777063) (lf 134705744773128) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 891794094777647124) (lf 3490139) (lf 3490139))) (node (node (lf 2885984291) (lf 8043591156435308150824) (lf 2885984291) (lf 2885984291)) (node (lf 5436399685) (lf 1053942375477182518) (lf 5436399685) (lf 5436399685)) (node (lf 1974385) (lf 16443572256) (lf 1974385) (lf 1974385)) (node (lf 15704342539) (lf 127556502716448) (lf 15704342539) (lf 15704342539))) (node (node (lf 128104447402121) (lf 6862999537914772619308) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192781) (lf 8634058116775067467840) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 7231754255613330292744) (lf 16577781975) (lf 16577781975)) (node (lf 102266795671606) (lf 8781623064364780814404) (lf 102266795671606) (lf 102266795671606)))) (node (node (node (lf 11074084997) (lf 6715371533333206204444) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 7084369478396991160372) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224275482) (lf 8634085152666482901082) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 7305577262904345001996) (lf 3178801) (lf 3178801))) (node (node (lf 117108525670547) (lf 918820092602056732) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953542839) (lf 9150593965840568942644) (lf 12953542839) (lf 12953542839)) (node (lf 136355549880550) (lf 137998105296908) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424615) (lf 882786897133862932) (lf 3424615) (lf 3424615))) (node (node (lf 55528894341157) (lf 837761896379007016) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 9150449853951027707962) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1085498367919390896) (lf 1130517866820010022) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 123155772080156) (lf 792723700679311396) (lf 123155772080156) (lf 123155772080156))) (node (node (lf 90067113590792198824411146) (lf 8264961094718503436332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 8043735291414593568844) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 127552475807752) (lf 2056429) (lf 2056429)) (node (lf 119859250413626) (lf 1044953874765119568) (lf 119859250413626) (lf 119859250413626)))) (node (node (node (lf 1122436) (lf 8043555121041219354652) (lf 1122436) (lf 1122436)) (node (lf 3557072917) (lf 837768493448773684) (lf 3557072917) (lf 3557072917)) (node (lf 1585320401457315920) (lf 8634112177562782056544) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408193) (lf 738667307118886924) (lf 3408193) (lf 3408193))) (node (node (lf 32437539397651) (lf 8855419025868775440412) (lf 32437539397651) (lf 32437539397651)) (node (lf 13356277955) (lf 864791190724673590) (lf 13356277955) (lf 13356277955)) (node (lf 9224444023324234498250) (lf 137999715434518) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3391859) (lf 936839987327189014) (lf 3391859) (lf 3391859))) (node (node (lf 1368103) (lf 8633995053186144632872) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1116994970223149114) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 138000521216048) (lf 2023651) (lf 2023651)) (node (lf 11275108392) (lf 7969876236634862157862) (lf 11275108392) (lf 11275108392))) (node (node (lf 24741897609229) (lf 7527136367765052981292) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 1117004865827799116) (lf 119311307530437) (lf 119311307530437)) (node (lf 3514795) (lf 7969732104954111623176) (lf 3514795) (lf 3514795)) (lf 136352327729216))) (node (node (node (lf 112711552966797) (lf 8486313007608072929308) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362526773) (lf 8043699249423435006004) (lf 4362526773) (lf 4362526773)) (node (lf 1053968771877191842) (lf 16845283354) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3490125) (lf 1044926382410612748) (lf 3490125) (lf 3490125))) (node (node (lf 10478020865789331144716) (lf 7084324435803647606824) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117111747289221) (lf 963870382527004726) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584211023) (lf 138001863180314) (lf 7584211023) (lf 7584211023)) (node (lf 3441021) (lf 90166262005786) (lf 3441021) (lf 3441021))) (node (node (lf 1384489) (lf 8855419032465845207080) (lf 1384489) (lf 1384489)) (node (lf 1062963875027697804) (lf 8043735284817523802176) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007253) (lf 138004280246352) (lf 2007253) (lf 2007253)) (node (lf 128654404042796) (lf 1071984266072408106) (lf 128654404042796) (lf 128654404042796))) (node (node (lf 1062946280693907620) (lf 7896161321232462676012) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441748167) (lf 9150566961834990714964) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326223) (lf 8781415865796572561416) (lf 3326223) (lf 3326223)) (lf 131955623329876))))) (node (node (node (node (node (lf 155653) (lf 126458199326806) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 8634031084182186917932) (lf 3288719399) (lf 3288719399)) (node (lf 1108004270019068102) (lf 1080980466318475348) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3227927) (lf 7674728314962298044424) (lf 3227927) (lf 3227927))) (node (node (lf 918828892453707908) (lf 7084369465202851627036) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120623145) (lf 8855355988668131672116) (lf 8120623145) (lf 8120623145)) (node (lf 1892455) (lf 137997836353544) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 7674737324360576057356) (lf 3473749) (lf 3473749))) (node (node (lf 10537304204) (lf 774711501595705384) (lf 10537304204) (lf 10537304204)) (node (lf 116561924366468) (lf 981884781036519478) (lf 116561924366468) (lf 116561924366468)) (node (lf 7449960495) (lf 16846225434) (lf 7449960495) (lf 7449960495)) (node (lf 3383707) (lf 127556636950554) (lf 3383707) (lf 3383707))) (node (node (lf 26940786663433) (lf 9150593959243499175976) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 8855392024062220468288) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 16846225502) (lf 8121147479) (lf 8121147479)) (node (lf 105565196386356) (lf 7969885260326791331908) (lf 105565196386356) (lf 105565196386356)))) (node (node (node (lf 1089541) (lf 15704342628) (lf 1089541) (lf 1089541)) (node (lf 132504104607913) (lf 9150593961442522431532) (lf 132504104607913) (lf 132504104607913)) (node (lf 136904298930391) (lf 1035945568885309526) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211559) (lf 8781623031379431981064) (lf 3211559) (lf 3211559))) (node (node (lf 1812127763) (lf 9150422815860589019164) (lf 1812127763) (lf 1812127763)) (node (lf 137451504287914) (lf 9150548929844295155764) (lf 137451504287914) (lf 137451504287914)) (node (lf 135805189808295) (lf 137998104707084) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 891794094777696276) (lf 3440993) (lf 3440993))) (node (node (lf 15235063971) (lf 7822239234749645635624) (lf 15235063971) (lf 15235063971)) (node (lf 5973270537) (lf 9150639002936354357302) (lf 5973270537) (lf 5973270537)) (node (lf 202317723467824) (lf 1130500274499485732) (lf 202317723467824) (lf 202317723467824)) (node (lf 981879282806915079) (lf 118753564753952) (lf 981879282806915079) (lf 981879282806915079))) (node (node (lf 792726454291169416) (lf 8043591158634331406380) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131956429430988) (lf 8855446067257749012544) (lf 131956429430988) (lf 131956429430988)) (node (lf 1693419988264583256) (lf 666607513789169672) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 119858981978166) (lf 7969930297422576746566) (lf 119858981978166) (lf 119858981978166)))) (node (node (node (lf 11074183301) (lf 8043537106642709839900) (lf 11074183301) (lf 11074183301)) (node (lf 12282388643) (lf 8264961099116549947444) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 1080983764853358682) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 1044916486805815308) (lf 3522869) (lf 3522869))) (node (node (lf 117110136283269) (lf 954848889621086236) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 8855473082258443518004) (lf 1581121) (lf 1581121)) (node (lf 136355549880488) (lf 137998641659924) (lf 136355549880488) (lf 136355549880488)) (node (lf 3457387) (lf 7674755343157132083220) (lf 3457387) (lf 3457387))) (node (node (lf 99517413499043) (lf 7896071247040891846696) (lf 99517413499043) (lf 99517413499043)) (node (lf 129206375243971) (lf 8265096210403906191418) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 1130511270018580522) (lf 974899) (lf 974899)) (node (lf 136349911810076) (lf 7674737337554715590692) (lf 136349911810076) (lf 136349911810076))) (node (node (lf 129205167022243) (lf 7084387488397454164012) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569923) (lf 963882477154910284) (lf 14698569923) (lf 14698569923)) (node (lf 25636552798) (lf 738665108095631368) (lf 25636552798) (lf 25636552798)) (node (lf 131953878499386) (lf 1071975465952723032) (lf 131953878499386) (lf 131953878499386)))) (node (node (node (lf 106507) (lf 8855211860285916020764) (lf 106507) (lf 106507)) (node (lf 134152566751380) (lf 7822284277342989189172) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843408) (lf 9150666047623862812768) (lf 1843408) (lf 1843408)) (node (lf 3408201) (lf 972854491231813644) (lf 3408201) (lf 3408201))) (node (node (lf 10404368996933625331722) (lf 9150593952646429409308) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14161600707) (lf 918834386253217846) (lf 14161600707) (lf 14161600707)) (node (lf 15906726093) (lf 138001997414422) (lf 15906726093) (lf 15906726093)) (node (lf 3375481) (lf 127556502716438) (lf 3375481) (lf 3375481))) (node (node (lf 88859811120685952419553286) (lf 8855392010868080934952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495239061920055308) (lf 9150639005135377612858) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056371) (lf 1103500669115629636) (lf 2056371) (lf 2056371)) (node (lf 98967589650476) (lf 1044949473899970598) (lf 98967589650476) (lf 98967589650476))) (node (node (lf 11068316686594672459788) (lf 864785693166534700) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1098997070630109332) (lf 9150666036628746534988) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293449) (lf 6494001586253917896712) (lf 3293449) (lf 3293449)) (lf 13691027532)))) (node (node (node (node (lf 548871) (lf 123159932829786) (lf 548871) (lf 548871)) (node (lf 7449468967) (lf 8265105209906579554348) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 8855491114249139077204) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162395) (lf 8781532959386884407304) (lf 3162395) (lf 3162395))) (node (node (lf 1140957193) (lf 819740900799725596) (lf 1140957193) (lf 1140957193)) (node (lf 8120705065) (lf 8265096207105371308084) (lf 8120705065) (lf 8120705065)) (node (lf 13208400238163494748198) (lf 1130500272620437512) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408215) (lf 972854491634925580) (lf 3408215) (lf 3408215))) (node (node (lf 1297071879269613584) (lf 9150359772062875484200) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 98531217821735768159698950) (lf 9150566945342316298294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090855) (lf 138000118136864) (lf 132507192090855) (lf 132507192090855)) (node (lf 3506559) (lf 130849266450458) (lf 3506559) (lf 3506559))) (node (node (lf 2751766537) (lf 8634112146776456478760) (lf 2751766537) (lf 2751766537)) (node (lf 7449731147) (lf 963875880085143616) (lf 7449731147) (lf 7449731147)) (node (lf 974903) (lf 138004683096174) (lf 974903) (lf 974903)) (node (lf 119858847760436) (lf 1044946177378304068) (lf 119858847760436) (lf 119858847760436)))) (node (node (node (lf 4630585349) (lf 131956831289446) (lf 4630585349) (lf 4630585349)) (node (lf 131954281685160) (lf 8634112148975479734316) (lf 131954281685160) (lf 131954281685160)) (node (lf 1117015867454570708) (lf 8634112172065223917654) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162411) (lf 666609712409772044) (lf 3162411) (lf 3162411))) (node (node (lf 1220629) (lf 8043645193033766928412) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 8634058110177997701172) (lf 4094124061) (lf 4094124061)) (node (lf 9076843046387410583718) (lf 1130493675819008012) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 81370168950804) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 819747497869492264) (lf 12013887651) (lf 12013887651)) (node (lf 5973352457) (lf 7896071256936496496698) (lf 5973352457) (lf 5973352457)) (node (lf 132507191877809) (lf 137999715909668) (lf 132507191877809) (lf 132507191877809)) (node (lf 100066027552796) (lf 7231871364596804927524) (lf 100066027552796) (lf 100066027552796))) (node (node (lf 1044931881915957384) (lf 8633886968994110799916) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16107962577) (lf 1080969471202197568) (lf 16107962577) (lf 16107962577)) (node (lf 136905708437720) (lf 74768535699464) (lf 136905708437720) (lf 136905708437720)) (node (lf 128655075131446) (lf 1044953874094030918) (lf 128655075131446) (lf 128655075131446)))) (node (node (node (lf 188423) (lf 8855193845887406506012) (lf 188423) (lf 188423)) (node (lf 6863008549520194945170) (lf 8855256909476329340980) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376087639) (lf 9150621008329054142554) (lf 6376087639) (lf 6376087639)) (node (lf 3309881) (lf 882782497342144524) (lf 3309881) (lf 3309881))) (node (node (lf 954862087049461892) (lf 9150539909450900865052) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187618913386528) (lf 9150666023434607001652) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1630363545429098538) (lf 1130514567077117972) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375473) (lf 90162369609750) (lf 3375473) (lf 3375473))) (node (node (lf 99517413499013) (lf 8633941009990616088616) (lf 99517413499013) (lf 99517413499013)) (node (lf 128656552321218) (lf 9150548933142830039098) (lf 128656552321218) (lf 128656552321218)) (node (lf 13651122103079349665842) (lf 138004279935018) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 102265856147496) (lf 936838888755429412) (lf 102265856147496) (lf 102265856147496))) (node (node (lf 1053944578930204834) (lf 8043618180232095678508) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 46734814781461) (lf 981896875664425036) (lf 46734814781461) (lf 46734814781461)) (node (lf 3219847) (lf 6125057697579801018376) (lf 3219847) (lf 3219847)) (lf 117660629778496))) (node (node (node (lf 1155085) (lf 7084360458003596869660) (lf 1155085) (lf 1155085)) (node (lf 3691405335) (lf 864790091213045812) (lf 3691405335) (lf 3691405335)) (node (lf 7181475939) (lf 1080992560946430052) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 6272631652368769122316) (lf 3162443) (lf 3162443))) (node (node (lf 18143888236557) (lf 8634112140179386712092) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 8265096208204882935862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 16846225430) (lf 15906480301) (lf 15906480301)) (node (lf 3473785) (lf 127557308121110) (lf 3473785) (lf 3473785))) (node (node (lf 127005875314855) (lf 963862685945610280) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 8043699256020504772672) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 1130517868967493702) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 112161729380396) (lf 7674728333653995716650) (lf 112161729380396) (lf 112161729380396))) (node (node (lf 95119232770189) (lf 9150449846254446313516) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 8634040113371674230868) (lf 1761367) (lf 1761367)) (node (lf 3260685) (lf 7674593206973476683784) (lf 3260685) (lf 3260685)) (lf 136353133035596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131956025983066) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695672361) (lf 981879283478380588) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769431) (lf 8486484176279750525014) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326235) (lf 1044943974328483848) (lf 3326235) (lf 3326235))) (node (node (lf 2214731785) (lf 7084387479601361141788) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 8855392017465150701620) (lf 1531963) (lf 1531963)) (node (lf 128108608643239) (lf 1130517864806744072) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 909808493555531796) (lf 3391835) (lf 3391835))) (node (node (lf 10625756967207516209168) (lf 7527082322370501181480) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 126458200121538) (lf 8855446061760190873654) (lf 126458200121538) (lf 126458200121538)) (node (lf 16108085482) (lf 138002668584992) (lf 16108085482) (lf 16108085482)) (node (lf 12482723851) (lf 936856480001851424) (lf 12482723851) (lf 12482723851))) (node (node (lf 128104447402149) (lf 9150638995239772962856) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 9150548936441364922432) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 630578716770140168) (lf 16712130791) (lf 16712130791)) (node (lf 128654940913716) (lf 8781587035567761784900) (lf 128654940913716) (lf 128654940913716)))) (node (node (node (lf 4630814725) (lf 136355548954736) (lf 4630814725) (lf 4630814725)) (node (lf 3959857203) (lf 9150638997438796218412) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 3375405) (lf 6272559594774731063308) (lf 3375405) (lf 3375405))) (node (node (lf 10182981059645083369476) (lf 8633941003393546321948) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094074925) (lf 8486511179185817124916) (lf 4094074925) (lf 4094074925)) (node (lf 132506789404841) (lf 1130500272888872972) (lf 132506789404841) (lf 132506789404841)) (node (lf 3539301) (lf 7453367392674450538516) (lf 3539301) (lf 3539301))) (node (node (lf 29140078370853) (lf 7822257249148155150376) (lf 29140078370853) (lf 29140078370853)) (node (lf 1477229061658411016) (lf 8486367067296275890234) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 132506789224625) (lf 1130500274633703462) (lf 132506789224625) (lf 132506789224625)) (node (lf 116558702215196) (lf 765702102915039268) (lf 116558702215196) (lf 116558702215196))) (node (node (lf 58827026571307) (lf 7084369473998944649260) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107619411) (lf 9150620994035402981440) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 882780298318888968) (lf 2056411) (lf 2056411)) (node (lf 112162668904506) (lf 7969930299621600002122) (lf 112162668904506) (lf 112162668904506)))) (node (node (node (lf 2751602697) (lf 6862963500321660567580) (lf 2751602697) (lf 2751602697)) (node (lf 3557187605) (lf 7822257255745224917044) (lf 3557187605) (lf 3557187605)) (node (lf 53332690018337) (lf 1053965465221365856) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 127552744243212) (lf 3473723) (lf 3473723))) (node (node (lf 1252047976952643590) (lf 981870487385358364) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 5033746499) (lf 7822284278442500816950) (lf 5033746499) (lf 5033746499)) (node (lf 130307900334251) (lf 1130534358286712852) (lf 130307900334251) (lf 130307900334251)) (node (lf 3482023) (lf 90166262005782) (lf 3482023) (lf 3482023))) (node (node (lf 810740302977712260) (lf 8043699242826365239336) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679437) (lf 8634085135074296856634) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 1130512369932877872) (lf 2007251) (lf 2007251)) (node (lf 117659019165736) (lf 7305793449980110340134) (lf 117659019165736) (lf 117659019165736))) (node (node (lf 33538393350187) (lf 8633913990591875072044) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974708232082422267924) (lf 9150593979034708475980) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3416479) (lf 7305649318299359805448) (lf 3416479) (lf 3416479)) (lf 126456722931776))) (node (node (node (lf 81000834017446539126980612) (lf 8043591149838238384156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388647) (lf 9150449850652492824628) (lf 12282388647) (lf 12282388647)) (node (lf 15504007331) (lf 9150666050922397696102) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 7231871351402665394188) (lf 3391821) (lf 3391821))) (node (node (lf 18143888187405) (lf 6641602578033813061672) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778691653) (lf 8855392018564662329398) (lf 6778691653) (lf 6778691653)) (node (lf 7584211051) (lf 137999849668634) (lf 7584211051) (lf 7584211051)) (node (lf 3375485) (lf 118753161642010) (lf 3375485) (lf 3375485))) (node (node (lf 1035927981128999074) (lf 9150548923247225389096) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130305886822541) (lf 8855355995265201438784) (lf 130305886822541) (lf 130305886822541)) (node (lf 958549) (lf 111058526912586) (lf 958549) (lf 958549)) (node (lf 123156845821996) (lf 7969930282029413957674) (lf 123156845821996) (lf 123156845821996))) (node (node (lf 130304007577741) (lf 8486421102795223040044) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151126) (lf 981901273710936148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 8781397851398063046664) (lf 3244303) (lf 3244303)) (lf 14227898452)))) (node (node (node (node (lf 1335443) (lf 128657893703776) (lf 1335443) (lf 1335443)) (node (lf 91882494582086001678942224) (lf 9150566939844758159404) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120901717) (lf 8486511197877514797142) (lf 8120901717) (lf 8120901717)) (node (lf 3244321) (lf 7969930263337716285448) (lf 3244321) (lf 3244321))) (node (node (lf 5436088337) (lf 8264979100320919928860) (lf 5436088337) (lf 5436088337)) (node (lf 1414163272303001626) (lf 963869283015376948) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 135805324288199) (lf 138004279656456) (lf 135805324288199) (lf 135805324288199)) (node (lf 3318163) (lf 972858889278275604) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 8264952085320225423400) (lf 2886000675) (lf 2886000675)) (node (lf 5973270597) (lf 1080963973644058678) (lf 5973270597) (lf 5973270597)) (node (lf 62129856716849) (lf 16846225440) (lf 62129856716849) (lf 62129856716849)) (node (lf 774711497837576199) (lf 1071964470836232224) (lf 774711497837576199) (lf 774711497837576199))) (node (node (lf 97318121808009) (lf 7084360466799689891884) (lf 97318121808009) (lf 97318121808009)) (node (lf 7584096337) (lf 9150566950839874437184) (lf 7584096337) (lf 7584096337)) (node (lf 16577781943) (lf 7453115184498247565320) (lf 16577781943) (lf 16577781943)) (node (lf 105565330604086) (lf 127556502929476) (lf 105565330604086) (lf 105565330604086)))) (node (node (node (lf 13221568645) (lf 6862945485923151052828) (lf 13221568645) (lf 13221568645)) (node (lf 12550840499) (lf 7527091336166825705524) (lf 12550840499) (lf 12550840499)) (node (lf 1558295504352788506) (lf 8855446081551400173658) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 7453151215494289850380) (lf 3211569) (lf 3211569))) (node (node (lf 117110136283283) (lf 8633995046589074866204) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581243) (lf 1035926877187637300) (lf 1581243) (lf 1581243)) (node (lf 1117024664621465768) (lf 127552745021452) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457383) (lf 1044942875622146068) (lf 3457383) (lf 3457383))) (node (node (lf 55528894275589) (lf 8633913988392851816488) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291179273090748661770) (lf 8043699252721969889338) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1085497268139327664) (lf 137999850127398) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 10469802012) (lf 7305793448880598712356) (lf 10469802012) (lf 10469802012))) (node (node (lf 90068884478223274941366282) (lf 819749696892747820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 16779215084) (lf 74768938385416) (lf 16779215084) (lf 16779215084)) (node (lf 123157785346106) (lf 8781623070961850581072) (lf 123157785346106) (lf 123157785346106)))) (node (node (node (lf 11275411588) (lf 8264916049926136627228) (lf 11275411588) (lf 11275411588)) (node (lf 33538661720085) (lf 8486340042399976734772) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585320401457315872) (lf 8855473106447699329120) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522881) (lf 747674506507845644) (lf 3522881) (lf 3522881))) (node (node (lf 50029725442067) (lf 9150566931048665137180) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 8486367065097252634678) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023324234498218) (lf 137999849668630) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3424627) (lf 1071947978161569814) (lf 3424627) (lf 3424627))) (node (node (lf 56628540153895) (lf 8855355982071061905448) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 8634112156672061128762) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 138004279984176) (lf 2023635) (lf 2023635)) (node (lf 126455112319016) (lf 7674737338654227218470) (lf 126455112319016) (lf 126455112319016))) (node (node (lf 33538393350181) (lf 7822284272944942678060) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311307530389) (lf 8634112166567665778764) (lf 119311307530389) (lf 119311307530389)) (node (lf 3383707) (lf 738665111987978248) (lf 3383707) (lf 3383707)) (lf 116561923440716))) (node (node (node (lf 94568470126724) (lf 8633886960198017777692) (lf 94568470126724) (lf 94568470126724)) (node (lf 3691421737) (lf 8265060178308352278580) (lf 3691421737) (lf 3691421737)) (node (lf 1603345245797105732) (lf 1130480481410842632) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3342673) (lf 7231889365801174908940) (lf 3342673) (lf 3342673))) (node (node (lf 10478020867438799912972) (lf 7822194198753371848744) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 116561924366530) (lf 8486466144289054965814) (lf 116561924366530) (lf 116561924366530)) (node (lf 7584210991) (lf 138001997414426) (lf 7584210991) (lf 7584210991)) (node (lf 3473789) (lf 882796790993436698) (lf 3473789) (lf 3473789))) (node (node (lf 26940786663461) (lf 9150566937645734903848) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062962225558880396) (lf 8265096213702441074752) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 1130534362313244752) (lf 2007221) (lf 2007221)) (node (lf 131952938975276) (lf 936845485825196080) (lf 131952938975276) (lf 131952938975276))) (node (node (lf 1062946280693907596) (lf 8043735273822407524396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415303) (lf 1008922871475208276) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195157) (lf 7231916385199915925512) (lf 3195157) (lf 3195157)) (lf 136353669906516))))) (node (node (node (node (node (lf 286725) (lf 128657222615126) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 8855392013067104190508) (lf 7449485359) (lf 7449485359)) (node (lf 135254427492550) (lf 1117009263874310228) (lf 135254427492550) (lf 135254427492550)) (node (lf 3277079) (lf 7969876220142187741192) (lf 3277079) (lf 3277079))) (node (node (lf 139271) (lf 7527091322972686172188) (lf 139271) (lf 139271)) (node (lf 4362510377) (lf 9150503893848021368884) (lf 4362510377) (lf 4362510377)) (node (lf 61029808136231) (lf 1130493675550572552) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 1044943974596919308) (lf 3490133) (lf 3490133))) (node (node (lf 10537304204) (lf 8486276985408123666472) (lf 10537304204) (lf 10537304204)) (node (lf 1630279) (lf 8486484158687564480566) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 138004682096666) (lf 7449927759) (lf 7449927759)) (node (lf 3408255) (lf 1071967769371164698) (lf 3408255) (lf 3408255))) (node (node (lf 2751782921) (lf 1035920280117870632) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 9150539929242110165056) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 134706147213406) (lf 8121147447) (lf 8121147447)) (node (lf 112162266251316) (lf 891820484667686980) (lf 112162266251316) (lf 112162266251316)))) (node (node (node (lf 872488965) (lf 16107044964) (lf 872488965) (lf 872488965)) (node (lf 105564995944616) (lf 1053936877919043628) (lf 105564995944616) (lf 105564995944616)) (node (lf 136904298930389) (lf 1053959967663226966) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227943) (lf 127552476397576) (lf 3227943) (lf 3227943))) (node (node (lf 3422773267) (lf 7527136358968959959068) (lf 3422773267) (lf 3422773267)) (node (lf 4362575931) (lf 8265123228703135580212) (lf 4362575931) (lf 4362575931)) (node (lf 9076870068535266394310) (lf 137998104739852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490145) (lf 909808493555613716) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 7896026211044618059816) (lf 11476983971) (lf 11476983971)) (node (lf 5973352517) (lf 9150666024534118629430) (lf 5973352517) (lf 5973352517)) (node (lf 132507192107241) (lf 1130511269615927332) (lf 132507192107241) (lf 132507192107241)) (node (lf 92369446043676) (lf 127557845057568) (lf 92369446043676) (lf 92369446043676))) (node (node (lf 1044931881915957412) (lf 8264952087519248678956) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15034097868) (lf 9150593972437638709312) (lf 15034097868) (lf 15034097868)) (node (lf 136905775456473) (lf 7453151213295266594824) (lf 136905775456473) (lf 136905775456473)) (node (lf 123157516910646) (lf 936857580453101638) (lf 123157516910646) (lf 123157516910646)))) (node (node (node (lf 13221666949) (lf 8264898035527627112476) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 819754094939258932) (lf 12282388627) (lf 12282388627)) (node (lf 6510338139) (lf 1117012562409193562) (lf 6510338139) (lf 6510338139)) (node (lf 3178809) (lf 8781316788803793485836) (lf 3178809) (lf 3178809))) (node (node (lf 810733704834072708) (lf 8486457122796149047324) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575921) (lf 9150620987438333214772) (lf 4362575921) (lf 4362575921)) (node (lf 1925227) (lf 1130493676355878932) (lf 1925227) (lf 1925227)) (node (lf 3506539) (lf 936830092662407188) (lf 3506539) (lf 3506539))) (node (node (lf 99517413531813) (lf 8043645199630836695080) (lf 99517413531813) (lf 99517413531813)) (node (lf 129207314784459) (lf 8855392020763685584954) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 1130512369530224682) (lf 811091) (lf 811091)) (node (lf 94569274638376) (lf 7969885242734605287460) (lf 94569274638376) (lf 94569274638376))) (node (node (lf 102266125508770) (lf 7527109346167288709164) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698569875) (lf 8634040108973627719756) (lf 14698569875) (lf 14698569875)) (node (lf 25636487262) (lf 747672307484590088) (lf 25636487262) (lf 25636487262)) (node (lf 136351925076026) (lf 1071984269159415896) (lf 136351925076026) (lf 136351925076026)))) (node (node (node (lf 221195) (lf 9150359765465805717532) (lf 221195) (lf 221195)) (node (lf 1098977826827436180) (lf 7896071253637961613364) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101264080) (lf 1053968763756265572) (lf 15101264080) (lf 15101264080)) (node (lf 3424585) (lf 76972122439692) (lf 3424585) (lf 3424585))) (node (node (lf 10404369013426366930954) (lf 1053928081826021404) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15235342531) (lf 8486421108292781178934) (lf 15235342531) (lf 15235342531)) (node (lf 15906726061) (lf 138002265882646) (lf 15906726061) (lf 15906726061)) (node (lf 3408249) (lf 936857579513495574) (lf 3408249) (lf 3408249))) (node (node (lf 88859811120685952352403462) (lf 9150539916047970631720) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 9150666026733141884986) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 134705745264708) (lf 1859795) (lf 1859795)) (node (lf 100067101294636) (lf 972868785286086694) (lf 100067101294636) (lf 100067101294636))) (node (node (lf 97318390292645) (lf 8486367059599694495788) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 8265105231896812109908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178765) (lf 7231871349203642138632) (lf 3178765) (lf 3178765)) (lf 126457528238156)))) (node (node (node (node (lf 548875) (lf 14630551642) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 8486466138791496826924) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 9150639019429028773972) (lf 5973401685) (lf 5973401685)) (node (lf 3195163) (lf 7674737322161552801800) (lf 3195163) (lf 3195163))) (node (node (lf 2214731789) (lf 8633895967397272535068) (lf 2214731789) (lf 2214731789)) (node (lf 1405158271735988264) (lf 954862083760619572) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 13208400242012120989734) (lf 1130511267736879112) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424599) (lf 1044953870201716748) (lf 3424599) (lf 3424599))) (node (node (lf 1297089471455658000) (lf 6715425583125804515368) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 127008023044291) (lf 1008906378800791606) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957436268774) (lf 138000520839200) (lf 131957436268774) (lf 131957436268774)) (node (lf 12214255623) (lf 747687700647411744) (lf 12214255623) (lf 12214255623))) (node (node (lf 3288670217) (lf 8855473075661373751336) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 8486466149786613104704) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 5460866824533992112136) (lf 7986798679) (lf 7986798679)) (node (lf 123157382692916) (lf 7969930296323065118788) (lf 123157382692916) (lf 123157382692916)))) (node (node (node (lf 1409392645) (lf 136354877866086) (lf 1409392645) (lf 1409392645)) (node (lf 1080969475564863656) (lf 8855473077860397006892) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 136354006221012) (lf 9150621006130030886998) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195179) (lf 666609712812425228) (lf 3195179) (lf 3195179))) (node (node (lf 46732801187861) (lf 8265006121918684200988) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575925) (lf 8855419039062914973748) (lf 4362575925) (lf 4362575925)) (node (lf 9076870068535266164902) (lf 1130494775330652172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424613) (lf 127553281196052) (lf 3424613) (lf 3424613))) (node (node (lf 15235113123) (lf 8486322021404397453352) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061658427460) (lf 8043645209526441345082) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 132507057856721) (lf 138004279885860) (lf 132507057856721) (lf 132507057856721)) (node (lf 102265050841116) (lf 7674593222366639472676) (lf 102265050841116) (lf 102265050841116))) (node (node (lf 1044931881915941000) (lf 8855247897879028072492) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1728595) (lf 1116998268758032448) (lf 1728595) (lf 1728595)) (node (lf 1121531563521933528) (lf 74768938352648) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 131953610063926) (lf 8781623065464292442182) (lf 131953610063926) (lf 131953610063926)))) (node (node (node (lf 319495) (lf 9150341751067296202780) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 9150404814656219037748) (lf 1482805) (lf 1482805)) (node (lf 12913153249393756520526) (lf 8855491117547673960538) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3359035) (lf 891789696731103244) (lf 3359035) (lf 3359035))) (node (node (lf 7822230220957683957892) (lf 8634040082585348653084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581232) (lf 7084387493895012302902) (lf 1581232) (lf 1581232)) (node (lf 1630363545428901930) (lf 137998642167828) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408241) (lf 93461307146262) (lf 3408241) (lf 3408241))) (node (node (lf 6641602578041397330052) (lf 8855301938875533361192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128657491853515) (lf 8486484160886587736122) (lf 128657491853515) (lf 128657491853515)) (node (lf 2023669) (lf 1071950177655177258) (lf 2023669) (lf 2023669)) (node (lf 105564391079976) (lf 1044928583178731558) (lf 105564391079976) (lf 105564391079976))) (node (node (lf 128655344099490) (lf 8264979109117012951084) (lf 128655344099490) (lf 128655344099490)) (node (lf 48933972254741) (lf 8634058123372137234508) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 6272631650169745866760) (lf 3252619) (lf 3252619)) (lf 119859653066816))) (node (node (node (lf 42334217805837) (lf 7527082315773431414812) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691307031) (lf 8486367063997741006900) (lf 3691307031) (lf 3691307031)) (node (lf 7181492323) (lf 1117021358502264932) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 7231862344203410636812) (lf 3195211) (lf 3195211))) (node (node (lf 33537319477275) (lf 8855491083462813499420) (lf 33537319477275) (lf 33537319477275)) (node (lf 1613893) (lf 954863183272247350) (lf 1613893) (lf 1613893)) (node (lf 1080994218401956012) (lf 138004682096662) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3506553) (lf 127557845057558) (lf 3506553) (lf 3506553))) (node (node (lf 127005875298467) (lf 8486466136592473571368) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 8265060184905422045248) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 138001997611078) (lf 2007157) (lf 2007157)) (node (lf 116559775957036) (lf 7969876238833885413418) (lf 116559775957036) (lf 116559775957036))) (node (node (lf 130303739125925) (lf 7896125292435443646508) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232775720983) (lf 8855401042256591503444) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 7969741112153366380552) (lf 3293453) (lf 3293453)) (lf 117661971955796)))) (node (node (node (node (lf 1204357) (lf 136354072559706) (lf 1204357) (lf 1204357)) (node (lf 62126769446957) (lf 8486484153190006341676) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901719) (lf 8634058128869695373398) (lf 8120901719) (lf 8120901719)) (node (lf 3522845) (lf 8781541966586139164680) (lf 3522845) (lf 3522845))) (node (node (lf 3288473609) (lf 7527109337371195686940) (lf 3288473609) (lf 3288473609)) (node (lf 33539064422427) (lf 9150539922645040398388) (lf 33539064422427) (lf 33539064422427)) (node (lf 135805726957799) (lf 1130522262853320712) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440987) (lf 81370168868884) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 7822230227550390878248) (lf 1335331) (lf 1335331)) (node (lf 15436792007) (lf 9150593966940080570422) (lf 15436792007) (lf 15436792007)) (node (lf 16108085478) (lf 16845094944) (lf 16108085478) (lf 16108085478)) (node (lf 12885426183) (lf 972885277557686304) (lf 12885426183) (lf 12885426183))) (node (node (lf 97318121824393) (lf 9150666016837537234984) (lf 97318121824393) (lf 97318121824393)) (node (lf 6510223437) (lf 8265123235300205346880) (lf 6510223437) (lf 6510223437)) (node (lf 16712130775) (lf 6051162634893771505672) (lf 16712130775) (lf 16712130775)) (node (lf 131953475846196) (lf 972885277960503364) (lf 131953475846196) (lf 131953475846196)))) (node (node (node (lf 9463472261) (lf 6346436651858344083484) (lf 9463472261) (lf 9463472261)) (node (lf 3959873587) (lf 9150666019036560490540) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 1008926170010091610) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 6493920523659648335884) (lf 3457325) (lf 3457325))) (node (node (lf 10182981059645553156100) (lf 8855301932278463594524) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4094074909) (lf 8634085131775761973300) (lf 4094074909) (lf 4094074909)) (node (lf 136904835915945) (lf 1130512367516958732) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359079) (lf 7674728321559367811092) (lf 3359079) (lf 3359079))) (node (node (lf 55528357437477) (lf 7896044225443127574568) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 8633941019886220738618) (lf 1663051) (lf 1663051)) (node (lf 1085498367919587536) (lf 1130512369261789222) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 117658213859356) (lf 7231916400593078714404) (lf 117658213859356) (lf 117658213859356))) (node (node (lf 58827831877675) (lf 7822239236948668891180) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430150867) (lf 9150639008433912496192) (lf 14430150867) (lf 14430150867)) (node (lf 2056379) (lf 891787497707847688) (lf 2056379) (lf 2056379)) (node (lf 116560715481146) (lf 127556905582666) (lf 116560715481146) (lf 116560715481146)))) (node (node (node (lf 9740061023700435124228) (lf 7084324429206577840156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094074917) (lf 8043618184630142189620) (lf 4094074917) (lf 4094074917)) (node (lf 53332689952801) (lf 1080987063388242016) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 747674506507796492) (lf 3522875) (lf 3522875))) (node (node (lf 1252047979033059334) (lf 8486484144393913319452) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 5570650179) (lf 7896071254737473241142) (lf 5570650179) (lf 5570650179)) (node (lf 130307900137643) (lf 16844537878) (lf 130307900137643) (lf 130307900137643)) (node (lf 3506545) (lf 765703198936973334) (lf 3506545) (lf 3506545))) (node (node (lf 810742502000967812) (lf 8265060171711282511912) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 8855446063959214129210) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 1130514568956166192) (lf 2007219) (lf 2007219)) (node (lf 119858042454056) (lf 7453367402570055188518) (lf 119858042454056) (lf 119858042454056))) (node (node (lf 26941055131661) (lf 8855274919476792344620) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308434414017740820) (lf 1035940071327170636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3449251) (lf 7453223270889304653832) (lf 3449251) (lf 3449251)) (lf 128655746220096))) (node (node (node (lf 95118293049477) (lf 8264952078723155656732) (lf 95118293049477) (lf 95118293049477)) (node (lf 16577388711) (lf 7822338320538517733428) (lf 16577388711) (lf 16577388711)) (node (lf 15772442819) (lf 9150666053121420951658) (lf 15772442819) (lf 15772442819)) (node (lf 3440973) (lf 7305658327697637818380) (lf 3440973) (lf 3440973))) (node (node (lf 33537319477269) (lf 6715389554328785485864) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042086981) (lf 9150539923744552026166) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211047) (lf 138000118136858) (lf 7584211047) (lf 7584211047)) (node (lf 3391869) (lf 6308495386) (lf 3391869) (lf 3391869))) (node (node (lf 126456052383911) (lf 8265123222106065813544) (lf 126456052383911) (lf 126456052383911)) (node (lf 1062963875027697860) (lf 9150503900445091135552) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958517) (lf 138002266046538) (lf 958517) (lf 958517)) (node (lf 11543543852) (lf 1044953872214982698) (lf 11543543852) (lf 11543543852))) (node (node (lf 130303739076749) (lf 8633995055385167888428) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511405016791359471638) (lf 8634058127770183745620) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 7231889363602151653384) (lf 3260687) (lf 3260687)) (lf 126458065109076)))) (node (node (node (node (lf 1597587) (lf 131956428636256) (lf 1597587) (lf 1597587)) (node (lf 106114751766697) (lf 8486511174787770613804) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967257) (lf 8634085150467459645526) (lf 8120967257) (lf 8120967257)) (node (lf 3326241) (lf 936823495592640520) (lf 3326241) (lf 3326241))) (node (node (lf 5436219409) (lf 837755299309240348) (lf 5436219409) (lf 5436219409)) (node (lf 1414163272302936090) (lf 8486466143189543338036) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 128108608413863) (lf 1130534357481406472) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342687) (lf 81370168901652) (lf 3342687) (lf 3342687))) (node (node (lf 11208532131) (lf 8633886966795087544360) (lf 11208532131) (lf 11208532131)) (node (lf 4765294601) (lf 8634112154473037873206) (lf 4765294601) (lf 4765294601)) (node (lf 202317723713616) (lf 138004682096672) (lf 202317723713616) (lf 202317723713616)) (node (lf 774711497837576203) (lf 936857579513495584) (lf 774711497837576203) (lf 774711497837576203))) (node (node (lf 128104984289445) (lf 7527082324569524437036) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223377) (lf 1008911876358930496) (lf 6510223377) (lf 6510223377)) (node (lf 16577650871) (lf 7674476113383164837896) (lf 16577650871) (lf 16577650871)) (node (lf 112162400469046) (lf 1071964470836445252) (lf 112162400469046) (lf 112162400469046)))) (node (node (node (lf 10000375941) (lf 7084306414808068325404) (lf 10000375941) (lf 10000375941)) (node (lf 12148170915) (lf 7822239241346715402292) (lf 12148170915) (lf 12148170915)) (node (lf 137453652033738) (lf 9150593986731289870426) (lf 137453652033738) (lf 137453652033738)) (node (lf 3391797) (lf 7674512144379207122956) (lf 3391797) (lf 3391797))) (node (node (lf 99516339626117) (lf 9150503880653881835548) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581239) (lf 1053941275965554740) (lf 1581239) (lf 1581239)) (node (lf 131957033582760) (lf 1130534357749841932) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359083) (lf 7453376399873705295892) (lf 3359083) (lf 3359083))) (node (node (lf 88253503491431971867082756) (lf 8855274917277769089064) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385855918090) (lf 8265060181606887161914) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958547) (lf 138004279902246) (lf 958547) (lf 958547)) (node (lf 126454307012636) (lf 7674728330355460833316) (lf 126454307012636) (lf 126454307012636))) (node (node (lf 90068884532267570048622602) (lf 8486322023603420708908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698602707) (lf 8486457149184428113996) (lf 14698602707) (lf 14698602707)) (node (lf 7986864223) (lf 738665108095582216) (lf 7986864223) (lf 7986864223)) (node (lf 12483067962) (lf 127557308235856) (lf 12483067962) (lf 12483067962)))) (node (node (node (lf 11275411588) (lf 774704904525938716) (lf 11275411588) (lf 11275411588)) (node (lf 93091568025196665124454420) (lf 8633913994989921583156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1585320401054597152) (lf 9150621011627589025888) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 891789696731185164) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 1008892085149630492) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 8633941017687197483062) (lf 14161584323) (lf 14161584323)) (node (lf 9224435015574619766954) (lf 138000118136854) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3473779) (lf 891820483057057814) (lf 3473779) (lf 3473779))) (node (node (lf 88858040197222780681601030) (lf 8265096200508301541416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104516) (lf 8855473085556978401338) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023603) (lf 1130534360165761072) (lf 2023603) (lf 2023603)) (node (lf 128654135607336) (lf 891803991993270310) (lf 128654135607336) (lf 128654135607336))) (node (node (lf 11068316686594672508964) (lf 7896071249239915102252) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 117112149942421) (lf 9150621000632472748108) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 1044925282630533128) (lf 3178761) (lf 3178761)) (lf 117661435084876))) (node (node (node (lf 112160656171140) (lf 8855247889082935050268) (lf 112160656171140) (lf 112160656171140)) (node (lf 8120623157) (lf 918833286741590068) (lf 8120623157) (lf 8120623157)) (node (lf 1603345245797105700) (lf 666607519493423112) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3375445) (lf 7674611223571009454092) (lf 3375445) (lf 3375445))) (node (node (lf 10537304204) (lf 7895981175048344272936) (lf 10537304204) (lf 10537304204)) (node (lf 954875284410613892) (lf 8634040096878999814198) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960551) (lf 138002265882650) (lf 7449960551) (lf 7449960551)) (node (lf 3506557) (lf 909818389160312858) (lf 3506557) (lf 3506557))) (node (node (lf 2751782949) (lf 8486511172588747358248) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027648652) (lf 954868680830386240) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023543) (lf 134704670687320) (lf 2023543) (lf 2023543)) (node (lf 136350985551916) (lf 1044953872617635888) (lf 136350985551916) (lf 136350985551916))) (node (node (lf 1062944631225090188) (lf 8265096202707324796972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108004270019068102) (lf 8634085149367948017748) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3227925) (lf 1044931879700398088) (lf 3227925) (lf 3227925)) (lf 119861129461846))))) (node (node (node (node (node (lf 548869) (lf 131955757547606) (lf 548869) (lf 548869)) (node (lf 3154468903) (lf 9150539918246993887276) (lf 3154468903) (lf 3154468903)) (node (lf 135254360342726) (lf 8634112170965712289876) (lf 135254360342726) (lf 135254360342726)) (node (lf 3293463) (lf 882780300064096264) (lf 3293463) (lf 3293463))) (node (node (lf 385041) (lf 7822239228152575868956) (lf 385041) (lf 385041)) (node (lf 8120705077) (lf 7896161325630509187124) (lf 8120705077) (lf 8120705077)) (node (lf 13208400242012121219142) (lf 1130494775062216712) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539285) (lf 936825694615896076) (lf 3539285) (lf 3539285))) (node (node (lf 53328528777233) (lf 8633850937998068514856) (lf 53328528777233) (lf 53328528777233)) (node (lf 6912794691) (lf 8634058111277509328950) (lf 6912794691) (lf 6912794691)) (node (lf 7449927727) (lf 137999715434528) (lf 7449927727) (lf 7449927727)) (node (lf 3441023) (lf 118753564753946) (lf 3441023) (lf 3441023))) (node (node (lf 3288670245) (lf 1053934678895788072) (lf 3288670245) (lf 3288670245)) (node (lf 5302214727) (lf 8043744292016778559552) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 138004682096734) (lf 974951) (lf 974951)) (node (lf 116560312827956) (lf 1044943978355015748) (lf 116560312827956) (lf 116560312827956)))) (node (node (node (lf 1409359877) (lf 16643981412) (lf 1409359877) (lf 1409359877)) (node (lf 131953275011240) (lf 1080958476085919788) (lf 131953275011240) (lf 131953275011240)) (node (lf 1117015867454570708) (lf 1080981565830103126) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260711) (lf 1071984263790706696) (lf 3260711) (lf 3260711))) (node (node (lf 12013707411) (lf 7822284264148849655836) (lf 12013707411) (lf 12013707411)) (node (lf 4094124085) (lf 981883681524891700) (lf 4094124085) (lf 4094124085)) (node (lf 9076870068535266394278) (lf 76973665943564) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 936830091722489876) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 8043600163634562908200) (lf 12013854883) (lf 12013854883)) (node (lf 5436383241) (lf 7527136375461634375738) (lf 5436383241) (lf 5436383241)) (node (lf 132507192107185) (lf 1130512369127571492) (lf 132507192107185) (lf 132507192107185)) (node (lf 94568469331996) (lf 130849266450464) (lf 94568469331996) (lf 94568469331996))) (node (node (lf 8560081976655523119240) (lf 810742497637990444) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16107839692) (lf 1035933474257403968) (lf 16107839692) (lf 16107839692)) (node (lf 1121531563521933528) (lf 666607517949919240) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 12214632502) (lf 1044949476047454278) (lf 12214632502) (lf 12214632502)))) (node (node (node (lf 13221798021) (lf 756690506016423964) (lf 13221798021) (lf 13221798021)) (node (lf 12550824099) (lf 8486322028001467220020) (lf 12550824099) (lf 12550824099)) (node (lf 6510338135) (lf 8634112174264247173210) (lf 6510338135) (lf 6510338135)) (node (lf 3227961) (lf 76967961608204) (lf 3227961) (lf 3227961))) (node (node (lf 954848892909928580) (lf 8634031075386093895708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575905) (lf 8855491096656953032756) (lf 4362575905) (lf 4362575905)) (node (lf 61030076604459) (lf 1130494775867523092) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 1044949472692011028) (lf 3285391) (lf 3285391))) (node (node (lf 95119098552453) (lf 8265006128515753967656) (lf 95119098552453) (lf 95119098552453)) (node (lf 129207314768067) (lf 9150539925943575281722) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 1130514568553513002) (lf 811059) (lf 811059)) (node (lf 98967321215016) (lf 891802892481642532) (lf 98967321215016) (lf 98967321215016))) (node (node (lf 128654404575394) (lf 7822257251347178405932) (lf 128654404575394) (lf 128654404575394)) (node (lf 8043744303020015894674) (lf 9150548943038434689100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3187075) (lf 972852292208558088) (lf 3187075) (lf 3187075)) (node (lf 112163071557696) (lf 130857453863006) (lf 112163071557696) (lf 112163071557696)))) (node (node (node (lf 352267) (lf 6715425576528734748700) (lf 352267) (lf 352267)) (node (lf 134152566636692) (lf 8043645206227906461748) (lf 134152566636692) (lf 134152566636692)) (node (lf 1859683) (lf 1080990361923141732) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 127552744325132) (lf 3457353) (lf 3457353))) (node (node (lf 1286173) (lf 1080949679992897564) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 8633995060882726027318) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 138002668584982) (lf 16175177933) (lf 16175177933)) (node (lf 3424633) (lf 936859778536783894) (lf 3424633) (lf 3424633))) (node (node (lf 100616656707747) (lf 8043744278822639026216) (lf 100616656707747) (lf 100616656707747)) (node (lf 130306155323595) (lf 7822338327135587500096) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 138004280148036) (lf 1859763) (lf 1859763)) (node (lf 102266124582956) (lf 1044953871946547238) (lf 102266124582956) (lf 102266124582956))) (node (node (lf 97318390292621) (lf 8633941012189639344172) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098995421161226388) (lf 963886875201421396) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195149) (lf 7305658325498614562824) (lf 3195149) (lf 3195149)) (lf 128656551526476)))) (node (node (node (node (lf 286739) (lf 126458467762266) (lf 286739) (lf 286739)) (node (lf 35737416622121) (lf 8634040091381441675308) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426882133) (lf 9150666041026793046100) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244315) (lf 7969885227341442498568) (lf 3244315) (lf 3244315))) (node (node (lf 3288473613) (lf 8855256896282189807644) (lf 3288473613) (lf 3288473613)) (node (lf 11511308769138041061416) (lf 8486457135990288580660) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 131407277777123) (lf 1130512367248523272) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490135) (lf 81365605466132) (lf 3490135) (lf 3490135))) (node (node (lf 10625756967207516209168) (lf 6862999535715749363752) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14362927298) (lf 8486511180285328752694) (lf 14362927298) (lf 14362927298)) (node (lf 131957436268774) (lf 138001997414432) (lf 131957436268774) (lf 131957436268774)) (node (lf 12214255627) (lf 882796790993436704) (lf 12214255627) (lf 12214255627))) (node (node (lf 97318121824421) (lf 9150620980841263448104) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731143) (lf 8634040102376557953088) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 630578716099051528) (lf 7986798647) (lf 7986798647)) (node (lf 12080414772) (lf 936856480941473860) (lf 12080414772) (lf 12080414772)))) (node (node (node (lf 2483134469) (lf 131957099724906) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 9150620983040286703660) (lf 1466419) (lf 1466419)) (node (lf 136354476007638) (lf 8855491115348650704982) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260715) (lf 6051198665889813790732) (lf 3260715) (lf 3260715))) (node (node (lf 10182836931262867980292) (lf 864776897073512476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362575917) (lf 9150566944242804670516) (lf 4362575917) (lf 4362575917)) (node (lf 9076870067985174806694) (lf 1130496974353940492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 6493992585651732906004) (lf 3457381) (lf 3457381))) (node (node (lf 8338730055520019054755) (lf 8633895973994342301736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229060987322376) (lf 8265006138411358617658) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 132507057856689) (lf 1130534359360454692) (lf 132507057856689) (lf 132507057856689)) (node (lf 105563585773596) (lf 747687704405524516) (lf 105563585773596) (lf 105563585773596))) (node (node (lf 1400875) (lf 9150395803058917769260) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 8634112159970596012096) (lf 5839167571) (lf 5839167571)) (node (lf 136905574121688) (lf 738665108095549448) (lf 136905574121688) (lf 136905574121688)) (node (lf 136351656640566) (lf 127556637147206) (lf 136351656640566) (lf 136351656640566)))) (node (node (node (lf 581639) (lf 6641602571436743295004) (lf 581639) (lf 581639)) (node (lf 4094074931) (lf 7084387492795500675124) (lf 4094074931) (lf 4094074931)) (node (lf 1843297) (lf 9150639022727563657306) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 909804095509020684) (lf 3391803) (lf 3391803))) (node (node (lf 954862087519248516) (lf 9150548916650155622428) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1597507) (lf 7896044233139708969014) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 134705744871444) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441009) (lf 90162369658902) (lf 3441009) (lf 3441009))) (node (node (lf 810742502202319010) (lf 9150449844055423057960) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1053962173263995074) (lf 8634058113476532584506) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2056437) (lf 1130534359763107882) (lf 2056437) (lf 2056437)) (node (lf 112161460944936) (lf 7231916401692590342182) (lf 112161460944936) (lf 112161460944936))) (node (node (lf 1417261) (lf 837764095402262572) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623812) (lf 9150566957436944203852) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3285391) (lf 6493992579054663139336) (lf 3285391) (lf 3285391)) (lf 123158187999296))) (node (node (node (lf 80999653353768227677749252) (lf 7822230220953321111580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7986405415) (lf 8633941016587685855284) (lf 7986405415) (lf 7986405415)) (node (lf 15772475619) (lf 1117024657037197412) (lf 15772475619) (lf 15772475619)) (node (lf 3260747) (lf 7305649320498383061004) (lf 3260747) (lf 3260747))) (node (node (lf 15944730714125) (lf 9150638988642703196188) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704884293) (lf 8486457137089800208438) (lf 5704884293) (lf 5704884293)) (node (lf 1957999) (lf 16844587034) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 130849266450454) (lf 3187075) (lf 3187075))) (node (node (lf 100066833784994) (lf 8634040089182418419752) (lf 100066833784994) (lf 100066833784994)) (node (lf 114912724033677) (lf 918839883811356736) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 138004280164422) (lf 991349) (lf 991349)) (node (lf 117659287601196) (lf 1044942877098541098) (lf 117659287601196) (lf 117659287601196))) (node (node (lf 97318390243469) (lf 8043699245025388494892) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 9150548947436481200212) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 747672311242735624) (lf 3162383) (lf 3162383)) (lf 119860995244116)))) (node (node (node (node (lf 1335429) (lf 15033204832) (lf 1335429) (lf 1335429)) (node (lf 62126769446953) (lf 8634058105779951190060) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288981) (lf 8855419057754612645974) (lf 6510288981) (lf 6510288981)) (node (lf 3178785) (lf 7674755336560062316552) (lf 3178785) (lf 3178785))) (node (node (lf 5435957257) (lf 7822257242551085383708) (lf 5435957257) (lf 5435957257)) (node (lf 32439015923739) (lf 8043744285419708792884) (lf 32439015923739) (lf 32439015923739)) (node (lf 131407277777095) (lf 137997836861448) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473755) (lf 747678904554307604) (lf 3473755) (lf 3473755))) (node (node (lf 2617548835) (lf 7896017203845363302440) (lf 2617548835) (lf 2617548835)) (node (lf 126458200121538) (lf 1035927976699265078) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040935654) (lf 15570214944) (lf 16040935654) (lf 16040935654)) (node (lf 12885426187) (lf 107758448312352) (lf 12885426187) (lf 12885426187))) (node (node (lf 128104984289447) (lf 6715425585324827770924) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965261) (lf 981890278594658368) (lf 7583965261) (lf 7583965261)) (node (lf 16712130743) (lf 6124949611188743929864) (lf 16712130743) (lf 16712130743)) (node (lf 136351522422836) (lf 1044953873959813188) (lf 136351522422836) (lf 136351522422836)))) (node (node (node (lf 10000343173) (lf 6641584557038233780252) (lf 10000343173) (lf 10000343173)) (node (lf 3959840787) (lf 6863008549512073887796) (lf 3959840787) (lf 3959840787)) (node (lf 1558297154224275530) (lf 8486511200076538052698) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522861) (lf 7231790286609372577804) (lf 3522861) (lf 3522861))) (node (node (lf 99516339626131) (lf 9150449837458353291292) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009373) (lf 8855446060660679245876) (lf 4094009373) (lf 4094009373)) (node (lf 136905372803241) (lf 1130514566540247052) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408231) (lf 7969876226739257507860) (lf 3408231) (lf 3408231))) (node (node (lf 55528894308389) (lf 8264979106917989695528) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979623499) (lf 8855301948771138011194) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367919587504) (lf 1130514568285077542) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 119857237147676) (lf 7305703376888051138596) (lf 119857237147676) (lf 119857237147676))) (node (node (lf 58827831894059) (lf 8043600165833586163756) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698586323) (lf 9150666030031676768320) (lf 14698586323) (lf 14698586323)) (node (lf 25502318652) (lf 936823494652641288) (lf 25502318652) (lf 25502318652)) (node (lf 117660227125306) (lf 972891875030270032) (lf 117660227125306) (lf 117660227125306)))) (node (node (node (lf 11275411588) (lf 7895981168451274506268) (lf 11275411588) (lf 11275411588)) (node (lf 4094074901) (lf 8264979113515059462196) (lf 4094074901) (lf 4094074901)) (node (lf 53332287299617) (lf 1117015860944076896) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 972854491231764492) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044238822162438) (lf 8634058096983858167836) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 6644392003) (lf 8043645207327418089526) (lf 6644392003) (lf 6644392003)) (node (lf 129207851638955) (lf 16844587030) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359091) (lf 909818389160312854) (lf 3359091) (lf 3359091))) (node (node (lf 810742502202318980) (lf 918826689671823400) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535388921869) (lf 1080966172667314234) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 1130517867491098672) (lf 2056439) (lf 2056439)) (node (lf 123156577386536) (lf 7674728331454972461094) (lf 123156577386536) (lf 123156577386536))) (node (node (lf 33538124898341) (lf 9150422824656682041388) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308436063486509076) (lf 1053954470105088076) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3482023) (lf 7674584199774221926408) (lf 3482023) (lf 3482023)) (lf 131954281152576))) (node (node (node (lf 112711552835717) (lf 810733701544968220) (lf 112711552835717) (lf 112711552835717)) (node (lf 135252212596902) (lf 7896125296833490157620) (lf 135252212596902) (lf 135252212596902)) (node (lf 15772442787) (lf 16845283350) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 7674593209172499939340) (lf 3457357) (lf 3457357))) (node (node (lf 10478020867438799962132) (lf 6862963506918730334248) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 117111747289283) (lf 8043744286519220420662) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856897071) (lf 138000520839194) (lf 62129856897071) (lf 62129856897071)) (node (lf 3416479) (lf 747687700647411738) (lf 3416479) (lf 3416479))) (node (node (lf 126456052375714) (lf 8634058103580927934504) (lf 126456052375714) (lf 126456052375714)) (node (lf 936861435992506508) (lf 7896161332227578953792) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 1130534361910591562) (lf 2040053) (lf 2040053)) (node (lf 126455380754476) (lf 127554758098986) (lf 126455380754476) (lf 126455380754476))) (node (node (lf 792728653582860428) (lf 9150503889449974857772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038389123694614) (lf 8855419056655101018196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293455) (lf 1044928581165465608) (lf 3293455) (lf 3293455)) (lf 128657088397396)))) (node (node (node (node (lf 1597603) (lf 136354475212896) (lf 1597603) (lf 1597603)) (node (lf 132503030833321) (lf 8634085127377715462188) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709622509781) (lf 8855446079352376918102) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178789) (lf 1044949471886704648) (lf 3178789) (lf 3178789))) (node (node (lf 1543675923) (lf 8633913981795782049820) (lf 1543675923) (lf 1543675923)) (node (lf 11584825526706189451290) (lf 8634040095779488186420) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 127008828350631) (lf 1103463281961631756) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375457) (lf 747678904554356756) (lf 3375457) (lf 3375457))) (node (node (lf 11476967587) (lf 8855247895680004816936) (lf 11476967587) (lf 11476967587)) (node (lf 5973352519) (lf 8855473083357955145782) (lf 5973352519) (lf 5973352519)) (node (lf 202317723713584) (lf 1130494776941264932) (lf 202317723713584) (lf 202317723713584)) (node (lf 810740295393411083) (lf 127556636950560) (lf 810740295393411083) (lf 810740295393411083))) (node (node (lf 128104447385737) (lf 7822230229749414133804) (lf 128104447385737) (lf 128104447385737)) (node (lf 101553901350691461298487312) (lf 8486511185782886891584) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1117028512710705334) (lf 1044912088490803208) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 116560447045686) (lf 1071984267817238596) (lf 116560447045686) (lf 116560447045686)))) (node (node (node (lf 11074117765) (lf 7527028272577902870556) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 7896026217641687826484) (lf 12148170899) (lf 12148170899)) (node (lf 16779010258) (lf 1035947767908565082) (lf 16779010258) (lf 16779010258)) (node (lf 3424565) (lf 7969660049559096819724) (lf 3424565) (lf 3424565))) (node (node (lf 117108525670533) (lf 8043735265026314502172) (lf 117108525670533) (lf 117108525670533)) (node (lf 1532087) (lf 1080962874132430900) (lf 1532087) (lf 1532087)) (node (lf 136355080093864) (lf 137998641610772) (lf 136355080093864) (lf 136355080093864)) (node (lf 3391851) (lf 7674737328758622568468) (lf 3391851) (lf 3391851))) (node (node (lf 95119098552483) (lf 7527136365566029725736) (lf 95119098552483) (lf 95119098552483)) (node (lf 99740291233317385788735498) (lf 8855355991966666555450) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 1130534359494672422) (lf 974947) (lf 974947)) (node (lf 128653330300956) (lf 882795693226885156) (lf 128653330300956) (lf 128653330300956))) (node (node (lf 102815948431523) (lf 8633895976193365557292) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134467) (lf 8855392030659290234956) (lf 14430134467) (lf 14430134467)) (node (lf 210014640652382) (lf 747672307484540936) (lf 210014640652382) (lf 210014640652382)) (node (lf 126456320278586) (lf 1071971067906211920) (lf 126456320278586) (lf 126456320278586)))) (node (node (node (lf 1376393) (lf 8486276978811053899804) (lf 1376393) (lf 1376393)) (node (lf 99517816152213) (lf 8855274923874838855732) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101264080) (lf 8855491120846208843872) (lf 15101264080) (lf 15101264080)) (node (lf 3211591) (lf 909804095509102604) (lf 3211591) (lf 3211591))) (node (node (lf 50031738707987) (lf 8634085118581622439964) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 8855301946572114755638) (lf 15235326147) (lf 15235326147)) (node (lf 9224444022773874507946) (lf 138000520839190) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3506547) (lf 909834881834975254) (lf 3506547) (lf 3506547))) (node (node (lf 88859811084653856798556166) (lf 954855486690852904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104460) (lf 9150620990736868098106) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056419) (lf 1130512371275055172) (lf 2056419) (lf 2056419)) (node (lf 131952670539816) (lf 1044946175365038118) (lf 131952670539816) (lf 131952670539816))) (node (node (lf 11068316686594672508940) (lf 8043645201829859950636) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 119311307415701) (lf 8855491109851092566092) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 8781388844198808289288) (lf 3227913) (lf 3227913)) (lf 119860458373196))) (node (node (node (lf 112161729912964) (lf 9150395794262824747036) (lf 112161729912964) (lf 112161729912964)) (node (lf 4362526761) (lf 8486421107193269551156) (lf 4362526761) (lf 4362526761)) (node (lf 13134604253569890156580) (lf 137997836271624) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391829) (lf 7674728317161321299980) (lf 3391829) (lf 3391829))) (node (node (lf 1286292) (lf 8043555127638289121320) (lf 1286292) (lf 1286292)) (node (lf 112163408068740) (lf 8855401025763917086774) (lf 112163408068740) (lf 112163408068740)) (node (lf 61030076833871) (lf 138002668584986) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539325) (lf 936839987327189018) (lf 3539325) (lf 3539325))) (node (node (lf 22542605918217) (lf 8634085125178692206632) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 8486457142587358347328) (lf 5436465227) (lf 5436465227)) (node (lf 991351) (lf 134705745428568) (lf 991351) (lf 991351)) (node (lf 100067638165556) (lf 1071953475720167472) (lf 100067638165556) (lf 100067638165556))) (node (node (lf 1062946280693858444) (lf 954857685714108460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 118761685926086) (lf 9150593983432754987092) (lf 118761685926086) (lf 118761685926086)) (node (lf 3162391) (lf 7305793433487435923464) (lf 3162391) (lf 3162391)) (lf 123159664394326))))))
set_option maxRecDepth 524288 in
private def p35724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0410e822102de361c6768d05003e0d446bb8435124e25e413890710b81004e85590a71a3a055c697826919da012c85680d10bfe171c2ee8013032a3274014809300a9004e0d981cf0b9e055c69781e71a9e0464855826919da012c85680d10bfe171c30f813d0c02172c2e48067036e35ec01980130052016c64e40138b6616c400982cf069e35dc16882ff1ad104f6011803d027a096466940338232019c1b783691ad235dc01982d1002506de1348ced0096347485680d10c0617342f990ab0366173c0f38d4f00ce16d42d883930136361c231907708aa02244bf81b7126d42b60518d04a157055c69785cf02f2062c84b8c9ca14f055c6978d3f02fa34fc8538d5d215606cc2e781e71a9e081c033804d1b0e33b483b80890be61734312826d210142ae0d985cf214e357468e85b50126327401a906b0582087402d50a782ae34bc69f81170366073c68280652152429c04c8d1ca15341dc6c350a7840601342da808920fe17cc16185cd05821894134815c82af173c0d981cf0b6a07ac0f78d4f1aba019c1008d8719da347483b804b013202242f985cd0c4a055c69f818120fe4204852c2c3214709a416041578b9e06cc0f58d4f00ce07bc6ae82011b0e41dc676804b1a3a026404485f30b9a180c2f785c70c72341405181cf023a055c10c909f82f205bc849c26901a1055e68e85cf036607bc0ab4cbd85920862310c6ef0c41173e65e81b320f6347404680630b72427c6a781fd0b9e361c6768d0501d6028c0259077212602241038d3f031e05bc13480d10bfe18042e385cb0c2e1834086844501c5173e65e81b31a3a3414075909f1a9e16e40fe811d1a7e081c026801f011a018c2d985b106a2361c6768d7720ee028c21a85cea1431bc4306509f997a06cc83d8d1d011a018c0e785b50b6616c40f281cd1a5e007c0178d0501d601bc2f285c70c160d446c38ced1aee028c21a80e2a0f716e42da85b103f607fc337c11f0399173e07180890c1a1bc42f841b38b9e422c6a780671a3a361c6768d0520ee41ec05181b3011a024c04d8cbd193a35ec01a807f06a60da41b78d771ad210d416880e306721844363866e8367028c02580670b6a16cc2d89093011206c40d980e1169e182c22285c7213b185c08650938146012c849509b80ce080416490998132042c04489cb0c2d425e01a805aa12b028c04490938bde17c42f985c70b96173430b860d0c060434071844301a54246302908f8d8e189a6b8c0d100aa215e2ff86ef0bb91c8e30c85fb8de217ea2e7c8570b661c8c8458d4f0b6215842ab8d8719da341405185cf1aee408c6b8840707de2822846c7030dad422e2da85b1039142261b4834ca10f161c8194a0b809603422e8c5d10c51215e2d985b10ac2155c6c38d051a3a112c222843520f635dc811834d080e215c505810106d2118a842c7050d7f1bdc35f50838c5202242e885f682af0b246ae414f829e005c0ab50818236057283fc21920fb022431c89cb8dde17ba2e7cd051a3a41ec83b80650b6a16cc2d88435142e272c0db885901c6040407f860d0c2200f403f85cb0b9e0d4c2f8866f06720224168809b1ad20dbc6bd507b81ce03a40758cd3197a41e601e807aa0ef16cc2d8838d071235c48118d76a0eb04740b75073823a05c2838c7090da3147c2ebc5d70da141be2bf85c11fcb3f942d1414d8032007c0a645d58e021c1c2ed85d50d961ae428f8181091141b620a876ea0d7158c834c55704ed40be2d885168b5710741cd902e825315e421085aa824f049c094856a8bb3176437650678af216ea832c5810b45418e06e80f6a0c315fc2e1505f8b4615bc82ec5d30dc918f637b863ca0a315ec828505b8bb6416637985b6a0af0e6c82ac6f508b1414e2c6830907e1414611c8262a09f165c821504d88b61bd635085d38ba61bd42db45a78aee169a825d0110041412601f8150a08b15dc1da84212089411e2c585c2a08b03041f1501388b219fc37b86a08c7f16dc809863ea08715dc2d546db8db6152a340c6e90d0141062bb84b10b2616a281fc67d0d231c0c348503d8d221c0c37145a78962169a81dc54b0d2a1ba436d503987e219f4344c7030d1140de374863ea06b006c00e8478a06716fc28e90318e021c0c365502f8b46116437386e90d4540b62b9840d075e0f3a815c015003a0bf2090c121023e0a8a814c2a3204f047c0e3502585c20d22811c2e106a140862bd8260854716d4151501f863e384a80ec3110b320c3a80dc6c70c09406611d8260a02f15c424090158b6e1ab4809c6e90df1404609081230ad50ffe2cc831107fd403e27384eb144d40362ac85650801402e2c985aca0130dfc1cf45af8aee16ba803c4c3097a164c2d550058336016a801c19f00b51016202855b07fd40066488435192d3ff616d8ffc9fff0b641884ffd86ca0d227fdc5610aa616ea7fcc3371fef10dc7fac5b70d223fce38186f29fe304940e24fef8dca1aae37b86aa9fdb07747f5c5b70c6a1b4c37d4fe98ac2154c7f3c4eb0b753f963718fe38e061c027f0cfe1054a0ac44504fe1916a0aac59b4fdf85620adc4f44fdd916a0abc4314fdb87720eec0104fd9842a148a7ebc2a505313f5609281769fa7110c1d984369fa310441ca8fc89f9f105420e8b889f9b08540ee45a38ade168a7e5c39707362f4a7e4c3090659) (ReplayFast.packedGroup 6 0x1e4a33fc6f70d25193637486e683671a3c353870a83631bdc33f4195832a16c43ae4195832a06cc67b4195836216c42da81950c9a0b020cac1b10b62065410e8223211628c467a86f3032e340a379c5b119e6081c311848309ea143c85341958ac6155c13b8d0119aa33bc0c78195219a055c6788c81002633d4308839104121c82326c21d0ef108de28984a6836306c411b461f8b720e8429c42378b6216d43e041b18362193438186f3055208da14ec589088e170a11bcc790b6d06c6154829b053a08dc11a81b10c3e320438d8ca503b20754678819b19ed1c6e01a80588c3f01240338cd51a0233bc04980d10bfe181437786c70bba17d4044838d07120e0c30f8cfc8e030a6c280d05b0c99086e381870120c106de106855f0aae16c40d9894d0026002410290d5120e1c7438d81b7121213cc28084a7121615bc2bf890308d623ec10d80950132320a47fccf5098e33f247dc5b311fe16d447b854f0ac615846bb805b04c200dc01d88f307ce0a9c11988fb07623fca86ac20d129a00240d98181030e063468f8c8721a300e402e5001a00232024a6c20d0aae16c42b08517059a341c2508499080e25342d989df13ba112c6c141b3841a16d40d990d120d5434e10082031a61434610690cf9aa60b34866c5b5058205ac81750c1871a0e248604cc39986433465080e91949433607980eb197d330e6618cef01de32a283ec04d0bea189c044850502c9187e30f907ca19716cc2d88d4720463512484c5b10abe155c0db8907094e12c42798908a193186c2efc6e10bbd431e2d985b11922408c64750c580ca33ca861d0bf009616d406880d304d20b041618111088e34ea860cd37204634d285fc0a319e542f6381864ca1770b6c1be50b984da1eaa83ec5b30b62408c1a68cb506d235aa2f3c6f10bcd086e83e821aa16f0c8469c4ff38a9616dc7f986d6a16b42bc2e150b38ade42c683090af8b6e3fcc38045db8bb61c042e150ad9fc61aa2846c47d0a96423435450aba02a11f237cc6f90b6d400e01f807a8c47019c026811b200606ec31186f10c59426e1789016a12b17bc37785e496b716d42d884f316b5424e08a81cca007046c0af4d698b6616c48444cd38146334c3134d538012341e2da85630aae09dc0d9496b85a60fbc185461f804a01522e5c5b30b620e2c1c78d552046354a042c0250116187a004c00920f6422c00985cb010a32ba315c04b12d517360518cf4810b35040478063040a342c66e8d49010a33d22e5c013001241ec2da8067041218ac16682c104d2040468381d51ad20e4404781d50b96335c66a82c90b9935a668a8d011ad2173607588548b97012c1048067011217cc2e6860301a2172c0518d008b97012c2d985b101a2035400780a307de172c67d902319f9341e6548ca31972329404c804b0722341a2e3c04b012a063404485ef0be6171c2e685dd0c0635ee02a800301a135de01c90029a4b1bc431d462b802600243158cb29a0f028c4b549cb806e015a315c20900ce34340468cdf1ab233dc042c39101d625e2004c085007e055c00985b5059a0b04134862b001206440c98ceb1b060e44308804b1396343467b8d411916028c104809312d5272e0258611040a272c6bb81cf00f6352c073909a9397012c6778c83014602544b5cd070111252e3708602801318ac0ab8611023a00fc09885610aae05c44e582051a4a252c24e840702a2073c004804b12d634546b6838f1aed25ae1c8804b040a18446bb8c831a1e02541f7907f12d60b1418e90169aef0264164907e8013335c674809905920e440044d69859234524a5c2cd0b7214dc4a5894d8592346a4a5c5b1129613cc4a64d5789e61d7a692c03f00b5331630186e10be518ae1668157023a00fc0bc81711396331424e805b0ac2155c20385b50b6618ac025818d190632046478c89192e0b241c783ef16562e1c06e909a9a0f17d4669d01b01a133160bc805b197b063464d49cb8c22343467b8d4119be3564104804b01460e4406886030b9a17cc044809300b6322a31cc18d190118ae0c68c7e801308142d985b1043241fc31c80090096013c2e38cdd19c618ac81181bb098e3392308c06500ce33d22e4c6ef0bfd02162dc815703f2004c30880670412272c0428179212e17224e5cd2319b233c46838d2b01320e444bc80e701d201ec01e8cc4810b004c0ab86110412019c2dc81f90b6616c40428d0d19ee337c6ac83910e42322c01a807f00f6039c4bc809b1aae0da46aa84c7086a25dc0cc8d5a92f3012c84a4721809600a4049861f80aa02244e585dc810b004c0ab8611023216e40fc81d1010a16d416682c104d2187a042c5b30b62021404c809d0b96344c8448d108c3f082403385b30b62187c6778cd71a2a028c02583910b96022468885f320461734687860307de035a30fc20900ce187c31c85c70bde18ac0dd82c90e421404044461f841232f2308c5b51a8233d466e8d491a16081403280a300960e4404c80890be6173430182cd21260b022e7c6c70c21172e10480670b6616c41c584c7142e06ec31685cb0be2022404c8cef086a34522e4c1870316322a138cd25190a0c7469341b78b62241c27e890483670b3416041578b6a16c401940138b7216d42d881b302ae429c009813d83f200ce09281cc8027429c0d985b50b6616c410690ab0026)) (q (ReplayFast.packedGroup 6 0x337c295821f19ae339c231845512e9057e841815e852f00146748d2319b6035c66a8065009216c4103829719da145c289848305aa057c314869b0bee022416bc095012e337c2958ce685ab060c66f816119d50a5e0028cdb040e33a46918cd500ca31dc02485b30b6216d485d8ce5086a131c5a785bd052a0a5c66b8093011217c4378866d067e0b5416b8ff282c316c44a640d78b6216d408a811b039a3372002c0051a2a05842d88cef030a035c1c08203040e082c6868d0b1a3a422c1108512870333bc13683808a9f1bdc36c854a81af028c0b08005009216cc2dc85b10b6a0b0413480d71a2210d41c08203040e082c6868d0b1a3a422c63c8513195214ac10f8d1306f20d5c4a943818092334c6b840d78b6616c42da902306a2343c00f83ef039a035c6858605040e423c8404271812a003a0ddc533045505866848005809216cc2d885b5012600140b08cf3218a34ec8608d07037609a416082711a7e0e0410e854f1a62073463c8719003e32b40808d1f06a203ac0c58d37086a210a2a7d0c5041202242f785f30dde1b8430b860321850e0686085b10b6a0724698820912f2039c07480eb198e41e465642718b62144c2948d3c8377341c00281611a76430485f90c519e6024c02485b101a2153c2ff860501d61bbc3638cad0c2e17d463c8111011234c422a82091a721b9c69f416184da024c0dd827102c233dc678871919ea081c0c2800e84e306ec049804900ca028c068854f0bfe181407586ef0d8e17742fa862706d609c42e5436b809205fc014805484e3024c1388cab0e3206146578207001d09c60c28380841f16c428b84b10a2500162da82c321460b0c049804904e20014679806501a217fc30286ef0d8e17942ee85f506d602241078d1f09ff00a40c58054841f024c024820f00aa008c0128cad0de601ec69981eb21a5083e67980650586024c0bc820f1a661bcc1128cad039e0094337436ba18234ea002c0930b6616e42d8836b0376001467b819502c233c438c8cf5040e003c0bc822b1a0614cc2948d05200623fa0b0c093009216c40bf8117001e35ec105869b1a0a18a40b0400583760dac049804900ca03442ff86050dde1b1c2ee85f50c4e001465985cb004a05fc02a41bb8126060c101800e800b012406886050d8e189c2ff86ef0bba17941b580930b6206ec317800f00aa082c002802909fe05860b084830a2d18be049804902f205fc112822b039e240c317820b09fe14a46a587191a59240e03285b10b6a045400281cd195e19be075806e8c5f019431385b102ca120c28b907d09ff353c38c8d2e8377012406886050d8e18bc03280930236081c0078179044a073c67c81ba86d7024c024836b00ca03442ff86050dde1b1c2ee85f50c4e18bc1c08179030605fc2e58c79044a08ac38e81cf1a4234b408d82070a5206ec044816509fe34ba2e5c5b10cde046c103808902ca172c24185171ab909c616181011a6a0dac032810100920dac06885ff0dde177430286c70c4e0e040bf818302f2180c370860f0146039c13880e3086a356438e8d2a8703024c02485b1001e0154101820704160014014866f02c231e424185171a9d0dae049836b001e080c1038cf718f233d21b5c179030605fc1c04271809216cc2d882710d8e181406880d519fa408c67d83ef1a0109c604985e106d609c21c0c90319ed0dae31385f50202024c02485b30b6216d40158d5520460d346b4836b00f2357c6b081c90702350c10380889aab00a40028d29216e05e40c18d54a16f024c02485b1001e058410584830a2e429a138c1010092014402a8179030605fc1388d291aab1c746aa42718b6616c4811834d06d609c438e8d069a6b040407380490b6616c467980650146034430186e10c1e038c86d8d37204635a485b8d34a1b710d469d50d98b620e1c1c58d6d1b0e435e2508516a18316cc2d890c0a1ab01442d985b11a52408c1a882db04e142ee2d985b120460d446718ce185b60c7467050a999d6424e2d884990a2d35c62d885b5210205748498d0a801f01246bd869b0c52057400780051ae135ee02485e30c0e35ea84ac39120ed416e2998226a0070d3485d83509a8331e46514d238b6616c41c4838d19ca408c6714cf9840e046c03385b10bea189c0448165090613fc28b90a8997f252c307466f8b6216d4691866f1a811c6608f87188cc3195c3304c798b6216d40f381c8929b14a42894909a12a022238cc5b10b6a07940e5464fa192042a11bc55f0aae16c411b40d18146034231cc067037118c637b864e8a9f0124049810b01a209864a5861a832b06541308cf70c72153c65f819502f2272a130c54f197e06540bc89cb032a05e4640804904c20b0c677818b030a024c6788cf31a0604740b8849d093233ec682838f0b6616c438c881102ae33d410480890bde1bbc30b8111088a3402130c261032a05e411581790ac6155c13b818b19e2340c08e853302e233fc24e832119f517b6318869b0bd9240e678871d83de0892379c1ef2005153e05586f3032a05e42a785570b621c741448259106233c42d48d7719020614679811d02e212740a98cfb008e23ee18e8cf88e3b16c43c946f38a9e158c13146e78a56144a349c4ef095d17662ec868484c316c43d58261032a05e466a826d20ea33ca130c54f0ac609840ca85b104f6) (ReplayFast.packedGroup 6 0x189627a8c468c2f195c3384611894e004c305c4f30b8d17fe2d98d31195e03ac421817d1a9635dc69045f3800a320c0ca85b30b62040463d80eb11ad17360028c81190640046428c7b014600bc075808d00de038c2f286ef0c1502260028c871912081c26380891939143e2ff8d48846f007400a830082cb16c42da81cc823716c411b411580724012044c069009a00142d885b50702324c2e6837f011217cc37086250a1e059408a811b039a3222287c0050b62120c28785291935183e4d18a1b0c1b0a1c4ef4605823a0542301c03b00b117fe2638d868beb17d404445f985062ce22fbc26d111917c607588ba8bdf157c2ab85ee80e7242403945ef80b6068425345cd800a320c04d8c9280c300ec0d08060846f08dc28745cb8092022402485ef0be61bbc37085dd0c06427c02a40d78b7216c406b45c78b6616c462684fd18910986130811089ff081c84043818b621b9a19ec65f05ab1bc433642cf8112331406941bd8b6616c41a840df931613cc4c640d981b213d45b040d98b6a2d6c5ae40d78a26145c24c853a81a316c427984f516b60374475405183a206da002c5b100a202540458097000a33dc6528cff1ad21b9c317400580a2025c0458095012600140ab85b30b6234346858ca91a2635a468880d11a3a131c68a843500a625dc0cb8d1a81a3014404985b105aa144a028c0050b6616c406b805119f6408c2e3862e80a3036400281570c2201242da80df037a004c1048d0b19ba173402880e30c1e183437086f10c0618640684051800a055c0de80df01ae004c1048d0b00a2432c1c080d90c22012407386d901d632bc379803d1a4201f4014818b06a601542ee86ef0cd6140c19e41bd81be001402880d7070203640ab8611009216cc2d880890be21bc4306866d002606f407180110146338c66e902309fd06f600281570c22012404485f10de219b406c80510b6616c40de85cb20460b3c00880a309ff181467242cf8b6216cc2e5902300a206f400281570c22012404485f30dc2180c2f886f10cda036427f8cd71a22181406983eb059d13fe2d885b32046039c00281570c22012404485f30dc2180c2f886f10cda17bc37785dd01b2014407584ff0cde0fac1678605196e1bcc47f8d28859f0b3c18745cb81ce035c028800502ae18446878ce301d632d437988ff1a4d06f6073800502ae18446858cdd01d632bc37988ff1a4106e62fc808881b733a421a8ce481b3035c028800502ae184402485b501b20e0406f8013041202242f785f30dde1b8430b860301b606e467480d11a2906e606d800502ae035c06c80df0026082402883810c2216cc2d884350372408c688897919c906e606b800502ae1844687897919c5036e00281570c22014406b83810092036406f8013041202242f886f10c5a16cc2d880e701ba036c0de8d6c81b70374073800502ae184402880d70702012406c80df0026082404485f30dc2180c2f886f10c5a16cc2d8843501b6408c68880e901d6332c65b86f3037241e206dc0db19c6112c33743818b6616c42e590951ada43641c045cb8b62144c2e3852b1ada0e0c6b541bd9a2a408c07480eb1aea333465c84c720f2073c0de40df81ae001484985c71add036686584351a91035e06b85b301b216c42da80df169e17dc2e5830500a200140ab86110092157c2ab894d0026022427e84f319462d345a88953094a028c299832119cd037e2fb85cb000a055c308804918ee037c47d80a312e9037e2e580db0bfe240a06cc0d90bee172c00281570c22012406f8ca30112253618285b30aae16c42b08407129a004a651c051000a055c30885ef0be21bbc37886170c1a038c0518cd719d20434227845519ce0eac2998cea81bf03642fb85cb000a055c308804901be23ec63bc0890bff00140ab85b30b62004c1048d49086a351c1a882db0bfd23ee2f986e10c0617bc3778617009216d447d897501a3042c85280d092eb16cc2d88ce9086a3394670835081b3037406c89538b96004c182800502ae16cc2ab85b10ac2101c481894d841233746a483ef0a063052481c051000a039c2fb81570c22012404485ef0be61bbc37085dd0c0623ec07584ff0cde0fbc65c86f31a5623fe0c5872089ff012465186f309fe336247dc0491a2a335c1f780d28373073c00281570c2206e40de81191a5e131c86a40d78b9616cc2d8862f01ae0d4236ccd0b01d23322337c04901a518be00281570c53065447f8d048c0b131c19f45ff863a350a2fbc5cb071e004a2e5c0510b62144c295800521260c846bc4051800a014400490931ab5171e2d890d680a3171c002909300a2346a2e3c00900090e068118d7480a300140048051000a424c6c142d78bde0222028c0050b6201441c8838d20ee145c84984a11add014600280090ac200142d885170942155c203909300a2055c2da90cf059a0b0413482d7040233746a283ef0592250a16bc00502ae18442e390a880a3014465e42d5812a025c686852b1a250a5e67b81611a05035e16d88fa800b001402485b10b6a335466d8ce900ca035c691829719ba073400f811f19b205fc16a8ced04160b5c0af80950116350466f42d7890612141888ce285ab001466a8ce90b6616c42da829719ba073400f835119ca10d466d811f19b205fc0e48d2301ae019402485170a26120c16b815f0406))) (q (q (ReplayFast.packedGroup 6 0xbec00c83029a270da41d14d118dbe175c2914d0f8d0a1bea686c5952085342e1db83e29a130d146494d0783621aac23d8545079d34160d883ce9a070edc1f34d018b6616ea67fc5b10b7533f611d826499f701e40824cf98476098a266d0590d6a133267bc59d080d33d6111853699e70ed41f24cf18dbe33be36184ce99db0ed41f14ceb84720992674c57b0b75339e0e082a299cb102422f4ce389e61332670c3450879337e0d8844719bb1a8422c4cdb8762336634a8cd78d020f4266ac2230599334e30a85b6999b051464544d589aa16ea665c0bf07cd332635a9058998f10641e88cc581560412661c3b7087932f62a685ba997303041324cb789a216ea65ac221059932ce0e084da995f416411990bd053d32b6060826699571934360435f87320d7a654c46b099d329606083e296bb13942dd443b876210ea034c06907160b5a085c10b16ba01ba651c46f09b1327601a807c993714ac2884c9789d60dea64ac19d20b504360378b5d0219324e1de843c9923053c0a8823d04c50a5e23b8296991f0b94171856a991b0ed41f048ff83e623fa645c23920411c0611a87008c7f18fc12e4c8989c61372643c26d141532162e4909c990714a41134c818a6216ea63fc1f10b7531ee0f884dd0ace048c131815298f3031c06780a7204131de27385ba96c304340388b5d8bce18625adc70306012d3e01280eb0a1d140628082988bd30b6418740af80de02bc2fe85e891f7138426e44ff91f613fa313c6490c4d263613686f092f3007c0a9452d8a5a16ea17ec2d905f925d600f82fe92d740440a849538aee16ea4a6c0d3197e038a2f6c5ed00dd242600d8154920740440aa48ff86e201fa47dc6270c920a32476d01508fd23ae13684ff21221bc245dc68f0a952266348843690af0dbc03f471985b20c02370c06f0dc217a2381c2df05ba15aa37fc1f50b751bf602a88570de11bde85785be8ddf1a9422c46e98cf21bea01cc03900b11b862ef805480e7018c039415f809a057a36dc03700b10ffe1ff84008daf0e244b54623840e188a002c00520011b4e195901e80ab012402a447f8ae211fa070c06501c10576026815c81c70194071406f80c601ba19dc06906750c2e027830a81cb01940724163809a058a069c04b01a5035602580d4867301a419c407180c601c2364c39906b909762ba825c87a715cc1e943d78ae60f5a1eac57307a90f462b983d0867f01a419f43cf8ae60f3a363cfdf1fb91ae61578fcc890315c4240447b8ae211ea23ec57108f91ab637486da8d4f1ba435c468d8dd21a32332c6e90cc919ce37486ac8cd71bdc33946478dc2191a2fec6e10bf90b5e37782d68cbb1bbc335465b8cba196a32ac65d0ca9190e32e86428c6f197431b46158cba1852352c6a70d491a6635386988d1f1a9c34746858d4e1a1233cc6a70cf119a635386688d871b4c36146bb8da61aea33bc6d30ced199e36986668d5f1b4c35746bd8e061b5a35ac7030d791a7638186b48caf195c34e467b8cae19ea34dc69b0d91192e34d864a8c931b1c32445b78dfe16da37dc6fd0b6d1b7e37d85b68a971b7c2a546dd8dba152a36bc6d70a95143e04980490a1d13fe02684fe8de3028c50541298b2a04a2373c577201509962bd826489b716c426d43e38af20f8a21fc5b3087d13762d884dc888316cc220443d8b6610f21f4c57907d10f962bc83e487c315e41f043e78af20f9a26fc5b109bd13662d884d884c715ec13142678af6099a2d4c5770b5116b62bb85ac80270cd400946d9800a431a2d3c5930b4d19c62bd90188cdb0b84187465f800a3272327c005192d18d60028c948c5f0014649462d800a3242314c005191d18960028c8c8c230014645460b800a32222ffc005190d17de0028c848be7001464145ef800a31ea2e6c0051901171e0028c9a8a1f193c02a429788ea0082138c4e30b750656369863482cb13ac0fc416182c203ac0748e3a82c3397c0778ea481b7349431640d989d60dd2068c18304e10226136800e802701a42d885b520d60b04044871918f2422c0b28101039e088400b85130026036c2f780d901a2065206cd06b0b6a16c41608089211608842898165002e01a438c8c79039e036c2f7801301b2182a06dc0050b9a31fa06cc5b520d60b04044908b02ca005c10e800500b64002044c5b520d60b042d9855f0aae16c404480d901b62c1c08d8161044606842898c4d094e189400941618b6616c458390970237001463f826d190d036e044819520d616c406d8435217234ea06cc089032a16d483582c10b6616c408080d90236058431788d682c316c406d84351a76171c2fb40d9800a40042f940898b6a41ac16085b10112036401a829702c218a4289822300b50a5e83585b501120b042af85570b621844044909701b1058621a850f02c2360a06cc20d01b20a5c31440d9820241ac2da80890582157c2ab85b101b217fc308c2230342144c30845ffa0d6040406c85b501120b042d985b10bfe131c8538513044218bc44c81b510b118be4e58cc28bff17fc68545c79a2a03ac65c4381888e282206cc5b9066e036c21a8d151a76143c65c826d070203ac1bc88848113001463f8c8704da0222068c5b30b62171c06c85b101ba034447640d98b6216d406c411b8b66157c2ab85b10446068408d84a70026360c21a85c78b8e) (ReplayFast.packedGroup 6 0x32ac2675191879a3b142298ea6a29710643cb410d811a0432642c09319092d860468b60a26f161c89b4089830a022286cc2f121b1034610180d0a27f0e4c89f50638556418a89ec4e5229544d6050913ca1e344cc89a4d4389e6350a36bc57921e1013e02786d68aa3124c2a8518f869a0d2c1db82db07cd46361a582e7087d462e21f8569054546261cc8458a30f15d415386dea30b04e40f041df9fd6077a8c1c523041a0b328c0c25508f945fe2129042a2fb1b34279851ea2f719e436a517988d243928bbc4b5212945d61788480a2e711ac8724173823a05ca8b8c26d022d17462b384aa87170e2c26d416384da027c5058027030a181c80d85d10bc2058c0438054a2df15a413b415d831e41d208bc11702fa05728b6c2a7054a1e0a44bc897054a0aac453516b854a0aac4545169850e1e02779c2f51aa9397e15a82b7135d395e72b8e5f1de5459e3f482f50ff144fe190913ea2630a8c0f290288da744ac70f86d31c4144ae898912aa2cb02b4696516398120bd45ee46e1804a1b828b0c48122bf42dc28f515d823e05428adc3b7087d45662b5870322af11cc0104fe58afe3f942df41d98832417a085c08701d60764017810aa2ab125c1885153824a071a370c08b0dc1321664286f0a2a3024c02a514f89c611d41a184d8a29b04740bb514b838207e22a8c5590aa2157c2b281972293049c0b85147808201ea8a2c3191c39450e1d883ce96c300b45b0415f822e057a37ac6f508b9253621a894c9caf03cc0748e56a2830fbc069513f9f0e0c9c7d3513d805a03bc0584b6181e62d8289dc431085e44e61da83e69b6f0c646db513789ea121a2ecc4f51ad512b62ec85a285af12b419642cf8aba101a0c1c0950306080c16b82cf0bba000c02a51359f0e0ca47d55133863a0c8c7cb513186460c847dc512f9c260c6c704512d89d216ea0afc17b02bd0146028860a9c2f004c3164d9d9c2e0d646ce512b9f4e0cac7d551298aca156420144ad8cd21bb2254c4ad0ab212a2893c57f0b7d44961a284d89b4713ac03c837c9b27364c6d18d8d01d636826c9d1251b2603bc6dd512581e603a46c8512382721202890c6ab0d15447e234847aa23b162485a511b84da36ca88cc3211c49445e2ca85a88d3f0ebc1e745db8bb61a7a377c5c30dde1c2a88ac5970b51444e0638266a223438466e48bb8b1a22ec829510f8342017a0afc20302bd44361f080caa21700ec02e51098e861cbc1438728a20f049c0b75105877e440e174856aa203029c00b823d0189253605180e9129943fe2bd8fe6a1fb0cd422050fb8dbe1b0c26450f98d861a5a87bc78f0e7602b43f950f58eca01b439550f38b6a16ea878c3b521df16742b550ed87720bfa875c2f321d311ac23d50e7877a10f46918406a1cb0bc423d4d43888a350c2a28541099242142df4d43888a350c86150e38afe168a870c41721bf0bcc68343cb8a8a0f2c23f50d3856e434a86ec10101fe00f403f50db868a0dea86cc46921af11ec1ae90d58cf21ac2869c06d219f1b7c33b8362a19716741fe50c789e634762358d1d0991431611f80bb04c9430e22284368dd31ba436450c189d601e40fd50bf855e04d410881e2a177083428f50b989fa122285bc6730d9d42a60a281f6a14f15cc82d50a59eae09b477050a39da209b4795509f826a120284ec3970a39394684e8e5106aa392a84ec35706b23b8284ac5930b51424e25a8176a1230e6482a508f872a1162846c4231a191c0606e8700a1073f8c2e050818a8a099c05583d4a0fb0bd423d50778d0a0f3a835c2230a75416e11a85008c831abc320501f883e33b280cc46b08f9402e1d883d08d0f190c3435005804a0152247c48f0ad5400636f85d70a39194e36186528da31b4436f4ff98dbe1abc23d4fdf826a34ea7eec6c309953f3685785c08a030aa428045e38bc60a32325c3b1088a3fe22f1c64b0bc53d4608a82cc9e2f1a141e84f158d5a1c1a77dc3b11d4b335c37c4e639a1e0f3a72fc0ef1cc537f6092817092bf04740c7817092a3257c17889509b0f14fc2a283f09af713f42e987051ad514060da8500825704ac096856a9aef15ac09682a29aeb3f4c20984430cfe1a8422d4387823a064c0b8433d870e0b4c185833d067d35c605182ce9adf3bf41ac8efa9adb35b422884571e2d35b67ca84551e2935ae2c385c09ac3079408f81c49abf00741008fdb018d35766ae8dfd030a3d426aec181031a37c210dc21b0dc5356e17990169ab3107c652c3b519493556235847e997f0d5c1aa8e368cbb147c2f2c5d70dd50e2e26f84e3069103860518cbe80d3028c070400b8716131c104809106ae01c42f2865d0676002c0344d4fa04640946a5c4e309b5352604f80a31c550b3e02582ce997f038465f80d29a8f011c01046398232076431c420188e2166c2b540db8402086406d86389a8b005c02b4d438d321c2c34b86c309e6132429f85be9a8307cc03f4d3f9fc616fa69ec39b2065225e44b82b1165134ee234847c9a7311a427a847d091234de34e86a89a5b0ebc6964d3588d24232699c40b088e0a74698c45b1a5f1a943854d2d88160a741e886810e0d033e1de843e8193033c00a80c89a5713cc2e04d298d86338a693c3b707c1349627085ba9a470b841884d2187c2347e2ad90429a3b11ec68ac6730d810c0e098902085f7)) (q (ReplayFast.packedGroup 6 0xad4056920719e21be420c8af18a8a335a46bc8d71d4e239a46bc575056a02b490391970832336c62148c78aea235c5fe8c0d17ea231c15a905923a21a44204841321862fac13e83ad21962bc246bc81b23ce235c44688eea3cf15d415a91c7083247428e3cff5189d464e75183b108323362677d1c723261e3467791e7083232ac6a18aa6a3d7193487151e9887603c41e851e79a862aba677caad157e33bc75151c795922aac55a888d152122d62ba88e7238e22d256ecadd116503ee66980faa3c311a47fc51d7882e336e66d8ea2a3ab0e6c37a4ff59fea3a8a8dbc6bf23671b3428e51ab873614728d3c58709ea16fa8c9ca8911832a4c6a18a8a917f481415a88bf11813a9e2ba846b232e133c15a86c51d4e23620bdcd3b0a3e05ec2444d29826234a28b2c2f3090141362bb90f2a07f164c252503d8aea43dc12d91969e4f16a42d78595085122fe45f8d4311913bd627984fd18b53ab627984fd15853aae14289889d4f1a64751c3b121853a865348a73111b0ec48618419111939961e783f1063211626bec021049235d61e0856a9adb0a0c5214d63a18640fc1e74d058896306a660c8db22ca306260ec3c119ed2fce1438c4e95830bcc68386e4923b02b4397488d8afe330222bc0470601079e2a981e708ad109e5608c6083cf0d4416d82e903ce400c10f801d0032033417382bb0b6a408c0d7833506fa254c64085330ada15542a682bf111a109c68282ad232e43dc6674427884e47c2446d1b72326358c48e44578aa6115c0f5900306a200640df81530b6a254c00e80cd05b60aec0d7833506fa22342ba8c1d1a0a0ab48cb91eb066a06bc2ba82ad232e0d4400e8019019a35b44618bf3021211147328ef501de3aaa6b6c335035e15d4156919706a20b9c2da9023057e479c2a6852d1ada48044744d6d821202b47564d05835e0afc7539202983b35d48f482bf183a09e45784c1d95ba042405682871d562b062228c4e911b400c2da89530576223419a81af057647bc1a89003003a00640668ea3207a47bc1a882db05d20b9c2da9023035e0cd415082bf1ac62b042b5488d95222aac43d8a6f156a2af456483b10212106444685390a7612cc28b488d8726117435082f31a09115e19a855320460aec1a882e705d20b6c00e8019019a16d44a981ff06d2118c0d782a1057e35f42ba8457111a0ab48cb91eb1ada475a446c575183a08c456c91b31105115e22b91e923aa3a8444688ee9afb06bc8f7904d1d4635f42b5903d23de2b068d381af05622b0408491970b322a9c28b8abb088a13f4793504d95222aac43d91b114de2ad4228903b888a04248264c1d8aea478481d91b9183940ee2ba8ea7115622dc45783b10afe11ac81d90c29d4f15d415a919723553a8e533886b14d629a490c8445232e03b40788eaa9adb35b4750c0ad02123a8c75083191d4d479e20391e4a07b479c43a4d7d835e358a660d03d0b4530765c0919716f9237e33990ea884f35d42b58407084e307446f840b198235f422288d69aeb22cc5d08ba917022e64056844505e63ae26b1d1ef0a9a101c2138ac110ea21dc437841705e6358a560c2b1232e2a9c5588ac1153604246ba521b8516246a8dbd1b9236d486690c8a62a0070e84801521994ce29ac21d8cef88d633bc34b51e7a3ce2ac2657c575195d485e03c8100a42b0a243ae519394d2452c8c951ffa3fe3012909c309090d47e62798fe4899b465c8fc84cca4230bcc816520f8d0a1bb4871520d861e12ba8d1c409208530764668c1d082e468a905c5d3237d154e21f85531a014826279906ea40f465c6648c6ea40b465c6648c02984f465c6648c26a40722dc13e8882a3ff0a1c5be51fd976a09e459151e5a3ca47f48ff88af24030a0444551ff815a34b41438b8aa3fb23a48b28c28a3f747ec5c08c0d05022bc28fdd1e923f647f4459888d850222328fec0ad1a5a0a1c5c751fb91de459461851f989e62afa8fbc29d153d47d636187090b8134ce534886b14ca34b407a8d32a3e70a0452251f1a3aa2e028f7c56f0ae62a52694c20d03fd31568cb86df1a5231528f0d1e123db0ad415688aca3d70a1c62b51e998c20a1c5d051e788d60ac467851e1a3c2479662b91e3850e2e728f0c575232d226e15382b51135477e13e8b0ca3bb318413e8b10a3b716cc4a94eb7881a1ffa46fc8df18a6307405682f3081a3ada8ecc1090de9475e1438c04a3ab0a1c60651d3854e0ad444f51d18ba6473e37290e2a39b21f41558a5ea397345423e51c98ce6470a8e3c2ad232d471615a82ad1165470e1798d54a3830a0c3bf51bf8dca168a8deca49149e0aac43551bb84fa0a243a451b9a3720ad415688a6a37321bc1588a62a36f2a3454891b58ae2465a8d9c2b5232d46c643d82b114dd46be08480f6a35b0e6c68851ab975a46a613e8ad8a34f21fc8d2c28110cd330605681091981468e05681091d51468613e8af0a33f1fec20987eca33b11ac26786c10ce60bcc23f519b8f2e46663c182810efd32be1538caea32f11ac6785191854e0ad415688929adb0a1c4744add850e23ba22bcbb504fa2b72229cce310f91146204845308a2115c6b683cd1d55114e8c88f8f08a63c4a8cac41908162a8a524c2b1054a21a248ecac9123a0a0c5244a5d94ba0aac43d4cc99992338a8c9ca7314de29ac655d0e308d6) (q (ReplayFast.packedGroup 6 0x493a937c57311bd40f6036903c95cf09e4573526d8d5e43a2935c9970502266a934c57524cf0acc92b526588d604e423e52638ce611f2930c03f0105488691086f8a49b10242d352458aba16a25ebc0ad056a15cc57b833511ae49345eb503d8ae60bd481e4bd78b6a2f5c5f092450aee09042cb834b22070b9c88148d78ae627d45128a3305ea1bec34283d707aa10241d683af11ae283a8f2cbd7248a0ae48f2525f815a0ad42b989f5144a0bd437d827d0d0a26fc1eb83d50812103c1d690cb141d4936036924ca4bb1b7c3619254a4b712dc2d452598ae6495e09c9218a4ab11b427e84c8a4a711ac7fc525180da0d82927c4b10b51493637d867905de0d82925c2b70562266a46fc8df0df1492615682b313b5491e3398ef2a48b27d45738139046218fa72fc9531cbd49064d582b72481490e0559230a48315cc4d58abd15020bd4036903d8df619e41b046ffa07a2a5437f8b84a07b40f462a46418c82097291fc131026e07e410f894e928f0a244a3523d8836474291dc1f903f600fc03e5239883215cc8e8523785ea48d623d92339fde438a918c68507ad48be2cd922d88620ff2915cd07239d48a61748478a3e347c4548522794c20a0451d5225835a32740ff5223878a10fa8d0c2b92341488633990e4a43f0e5486c4885857209f4442521d92a62b2253fd04114fd47ee27e8d6aa3cb0a1c5b851a5896240fa858cc510816308a699c21f0a75343e22387050b12170a660cd0f07ad2fc61d78ea497130bd434f4b0b8b6a09041004af785c20d2a43fc10917f51bfe13c8af488a30a144c142cf84f22c2a066c8cf0b6a254c078921f0dfe408c1a882e7057e03348dc84510aea47c416790b117e22fec5ff8aeb17ca11ac2bf823107663fca167c2cf054511465448a8b152a111485940cd81e2487c1a882bf05ce16d44a986ff20460cd42b980cd08a221fc57b82a3045e15742038b8919820ec48f2846b1fe615fc2c58b1499830a1c61e4af78b6a254c43f82bf1a660a8c2ae84070ae61bec82c86991fc63a8c14e8cc105022bda699c87f0546157420385730df6416434c8fe31d460a745c3487f855a48848f6445181e20afc90f835105ce16d44a986ff20460a8c2ae840723f5033690f8351003a006406682db05ce16d44a980f10dfe408c19a82bf054615542ae921d080e1144534887515722a9454c82b1244511462288d3310fe093c15891a490ff15cc37d887f0d323a8c60a5223889642ca858c57521620a1c5fc8bef088a4472858cb79170a11148584b89972a48045c45221856a22dc44788aaa077111485a487f90fe40ec5574d338ae6299c53284450b1234cc85a46ff8b6a08840fc81fb0dfe1554151521d8b6a487290fc0f1231548761b48c8103f5486623590aaa1f711ac87d520f96c623bc06e8c4ea417164c25752078212205a902c599095d480e29c821f097d48062c4844b216947ce20e8816a38b042439f51b1a38a46c2608c4471821332e17c8cca8d831b0433990e8a3d319fc66e51e7a38e31828e9c28b122946a61438289128946764788a6897430a1c4788ba082a700640a95181850e1f2281ec28704fa2b4a753c28723512eae5d5828116352b5e13e8ad69b0b0a1c5cb4cef97520a0458c4ce3843a07fa664c3bf00412fae1eb83cf04b20f2a078c55317d603c2663c5b512a620c2470c8e107a12fae03c8bea9957162c2e04c5594c60a0451e4c27a3e629aa60ac28114812fd60b584a897d70d440818af1803a00640654a5d8a7e168a474caab11d22a42478c3b11d461a543408cc691d32b2455a919311c302ac67d48c1a3a62972078c55301e2230246bc59507f923460be8488919f0e8423148c98d0a1ac2460c1cd003e0d4245aca8911822a42447c3b108323a8c66b86948d8b21e41588a6c8adb0a1c3ea44538832206a0f3c4f520dd03c682681e70aa6408c19a851301e110ee15a82ad116d093e43f82b114e503c60d7824f0b6a3fa42dd856d0a9a03c421d84530d8a481415a88c319c611ac360867323011b162a6856d111e1b14664841b19560ec47538ce28d8b0ad405686c519e22bc437c488f8a9a15b490382b511b623a41d88ce309e61b046c286810896233c1fe840907a240f48ce4453835e114c4479205056a2322447c1af11a222d447388d90afe11ac1d884cf0d821ab411882b9111d234615a80ad232e1b1462188cd8762231e90783d08d8b102420783fd184d114e47882b5240d10ee3fb8fe90876114c47286c5117f2b0487146c58812103c1fe88cc88a73fa415a80ad08a60ec437c868107a21336204846088a74744204840f07fa305221dcc4f11de0ec415a80ad0df24164340869107a210dc204844b07fa30c2078cfe9117e13340788a930d8a2a52078cfe911a203c443f843b08a503c67f480f10d8b338c21dc4f30afe47d2078caaf0762338c36086c50d021a6421d843701e2112c1e888c715452346556887d157e0ec423584cf0d821b143408699087610dc078844b07a22a84463c40907f922fe5648aab10f62a442bf83b1117e482c2d186e5036219fc8f448bf8812103c1fe8a9e849f33bc2ba88c7117e15d446b8c55056a238c46e88e111a2338c2bf846b07621b0412786ac91af235c5f58bf50832350c6554ea78d82335e340825707a132ae65588d297eb350c46d4beb8aea) (ReplayFast.packedGroup 6 0x2e8609d83610aa60cd434b846b17422de45c28b7b088a2b745bf8bd309de2f225e9c4c9210a449a5e4c13b0aa6408c13e828915a625042598bf4974315d48118335055a0a1c5fc8bff088a2b7437d905918121a647f18fd32186411c5f783ad245e2bd25cac21f03fd1a5e09d91ff06c109ae209826a86c3154c34b836096db0bc491a436182762a2c2a98a89088a2a542bf8a6323de4a7c1b0899f160f0abc85a4361827613a41b0821f23a52b7692a908508a1286e1d7897b85e618e24a3d0770d6123861d8888f875e306234ad24b109e0abc43543f3855a0ad4159885484d7110c7e986950d1a1ab413583f28277154c09d84e7069921ee15985bd8272405a09dd04d0b7a04ea2f6c56d0f2504ee09d85530bda0cd4447894711c221ec63048e1911a238450f48e985e6398a447ca171556313c61c82b3247121ee2b9888f14660acc8e345ed8aa60d341b082210aa60cd409d85ed10f623a403c897b1742331a4bdcbf31731251e5558ac9111a2ad243dcadd10f523c638285c08277413409d4697a43a118a09dc13b0b7b233c94f40f185b6115a066c0f1019a368c03c82db08ae07f22a6ca69134a2acc157925c88a313f42c385be87fb0ec4731413b8ae6154c19a813b08a20ff42a6869708d623c41d889471d4610dc95182b3057243ec82c8b150b7a08c435e494788d61a6437d82b305722704118858b0a9523c62b9926714351a5e51482b3254115362b983350a9a1a5c44692670572238e13e89b88d2f1a5c470c2b324791a5e15c827d136d192e17a8d068a9b153444782b923bd153613e82b916050ff619a83fd155e2ae475184450d320ae4385904714990ff681183350c9649bc470888d134a3fec879854d0d2e102420783fd1531238655289a308321a5e23590e30dca1aac35f847d03ae32a2325c335154e22345584639a4da1a0c1e74451827615cc2a9833508a218e4325869713d62e941598ff48d2f1a5c447928513c1237e1298ff2911f15cc44746978ae6223c5ce464b876215cc1568287254211ac87d91b520b206bc34884370b7a4a6a31cc63913be4a145cb4639866a0ab42b982871436495c950445188a23a842b98639135e2ae41578ff48c730ec42b9857f111a2ac44d2846b055e33c47f981af253111462b98aa5155e299c4d18419055e474209dc553027608841a68361819a03c4860413b8bda154c31c813b06c2192c4718ba501e2430410f84508c97154c19a80cd01e201e486081fd043e04c4755864b1d46472434a464b97360a144bd436186c2033407890c1043e0a1c4a343618aa60cd406680f100f24304478821f235104ee0e78293066a0d843258ba518ae04ec5e9464b839e15cc32588df1d461a5434b86990ce61b0c37d8ca9055a06bc5ba923f1de5237e5e7813b1735192e2b98bad188a2f64156864a86c3073c14988df11c20ec48f1828716da106c1b048e197922e5461a813b855a04ea46fc5730832237c447c88f1fe9237e6c2846b050e48dc5b546398aa60cd41a680cd0c722abc55c83b11d461a54340914b11c118e62a98335019a03c403c90c1043e18e4478921b233918e6533828b12310d8617a83cf0d061abc33b86c31de60d84654813100d606bc0fe45ed9df6237c2a990b101ce15cc19a9241015a0ad42f685a105722f5c8018639188204e437c9059206e1a4412e823116223a8c5834c41866a49da31ccc5318820cd48eb45eda4820ad405680e70ae6408c19a8e5f200617b45eb91e5057209f431c8b189cbf15cc72f91e70ae646348c94e5f9cbe31b2920c0e70ae60cd455589ab24820adc8019059156a1a44751521d87420d32858c0e711be46c42a98efb0b6a42c44a9921ca4ef285c8eb8a1ea43b02b42b98335247a28cc6368c4f0c720ec437c91c717c21a046308ce507a1464e50b9193143d42c607391b124393bee2a980e7019a0d3272fcc412326314a46fd277253e397c15a80ad0ae6154c2da90b10742117c204895311be15cc77d8c44a1630ad4056857311be15cc811833525420d4417486f920b21a0435a9255254a13bc264854507a2102468685a721614a968d28c3f23ae3142951ca1b1d46288a950c57318ae3fd46225277a4ee397a94fc55306993aae7558baca52716542b5500386a2006403d90029cbf039c2a985b5253e0d340668e5f25254a7e949929d85e6106c915529b9fe64a6611782a2a527039c2a9834d019a4a4c15b89a6a527154c1a68573066a1be482c86810d22039c55383b11d462ac41d0845f081243dc1e8525f8502276a918c2872525465e0d78ca8a31b04e481ec6df0df21abc81b88d784ba151c23e4639856a40f22f6c2b5015a497c46b45538aa6139c8c64503a4621ac209dc2f50ae643ec36f91970a061abc33b8ef306c20d7409d8639012217b294bd2550d861c248fd5295888e16fa949c27d13654a4637586bb090d4a3e23684fd24254a3620e8bfa9ccb10748e8468f8d4a1a3c34285891cc94a2e22390b49ccb0ebc2238e64a5130904943c59b04ed398e2b98e62a50b0acc92c5283856642d2940cab9053a2a8a8e1c5730dbe1abc8e1527f855a42d293ed23321d549ee157926e920f28cc93a8906a4f309f43d55277856a48f2672c3a119c9487691e921ca4eb165c92d523d8ae648f2939c4fd158949c61d085349cbf397c937524f8b36))))) (q (q (q (ReplayFast.packedGroup 6 0x147c0e981db23964c6a785c4f3259e46aa777cb9916f23aae279930c83bf0a8c08081af00d6077a662c4f30b89305e34c8b918e160a725c3c445088e305a1e3c57124a50e06279931a848f11141c0412d82723312070c0e1256a04b411d83c681c33dfc2b892b5025a157412085b50d2e039c149824701c209e475540e1970e2e4491b87d50b5a13cc25a850d1f863c2c777841101c1091e7bf812d0ad208ec12082470b6a1a5c2148ccb02aa08a402c92372127068c84981aca21b111422387fc97232e1c5c889e91f7f16249414b87888a2e1a7bfd2b5025a08ec2b885b50d2e4c5c11483ab0a2644347bf8fbf13593dfe93282af1efe42bc92a4f7f89e608547bf510d94e23efe1cd8fbe825b04b481492b50ce20f1e3c785752632304488e412d9df60f1c0808577003603fc00b9029025a19c4886837321e50f768fa931a825b3bec151812d0b6a1a5c1e385530aee35dc2c9822922a640a495a85a5204206941ee9237a46e09e4142874887bb14342b89265262e3ab47e343c7a56a03fc77d801f00360f1c1ed83dd1a414c6e23584caa23b44744005319855a0acc4f15317a3ee492c8574d778b6a35dc77d52b5887e15a477d801720520f141db867125694c56814867126094a2e2c4928aa62734b44d041df855e08540ef5311826a1d1a755ceab0f5518e64f3863913b54c3e85b852287fb0bcc1fe51118736444231cc9df0c72278a986c39b21c246ca31cc41705e60ec431c4fdd8dbe11ac7ee530b8aea277c9338b96a61309e43d1530782b61222982d2d11df5284e5cb82af142543e687c84c8a6070f5446490e8a6030e54178835d1aaa0cd409c89db1986277a97fc2b30ed14bf621085a6a5f72dbc9628ba8a48f491c37c52f9a5f229bc20b82f3233a0ff297cd2c50f8d4bde358866906654bc62da8efb054604ac1d692f0a5eb04c43385197866e0bd48a186830d86465c15152f38e060bfa978c41712f54bbe13c8ae8a5430ab495052ed8ae24862975c2f522864ba64648480a5cf02ac20483d0a5cb0e5c1ae52e381fe040401e80caa5c30abc3b852df8516248296ec2830f354b5e96b8458a5b70efc2b5524d866a0bb41ba51e9842a1b428e8c0ab20a1337e11d8cdda05219c2348c69108712a4620887ec916b105c66f902c8a9b22d455a8a8b154a3fd417783370ae641641fe854d1fc61ad420491d10b4e2ada45ac78b06c30d4c66e8a91066e4a941ca88b506c214f492691e899bb105c66e501385de0e5420b901322854b6622391a6a5af1a9436a51838d9a460a96ac2ef1cc54b4e10a851ea5a3005c00d92b4a59f1b2c7f185c4a59b0abc53952cb89e6162c2df52c98b0612b481652c785de40b2961c6eb0d761222953cd4325414a9653a899f254a298a66ec3b105de0e549619143066e06c49538cdca3d311148f490c2a58b0ec419b841725870bbc1ca83cf06ba4b0633b8682a57f150473152bd855e1be295dd04d14e60abc4d752b98426344258ac41716294ade13e892896f710745bd52b5819603fa959d2b11572105c54a52b1883a106c5454aeb88362baa957c28705121d32956c81f082e1fea8cfc2850ec1466e90e919a98430a748238b0097ff08546884be597ca105c8cf4be597ca106c6104be597ca10545ff4c21881a3082955c3ab06f94aa613e8764a54f111455552a5855e4972951c41d08222a8a950c99d055e298294fc9a1055e299294dc5850b0628fa94cc58520bd4a1611d92778182098a936c4110f113efe2798fbf24cb111c2228a96a49726ac1578a6e958f2a0c5568ac72496497619b91d2a4af244415788f2a48349043c65255853a2a82925c9ad055e29c2920c4130f1148fe21783e0a47310543ff52378f3609ec3a6522f8b0a160c56a521da43a0b0c72f82790f5d487672f87d8a4370e6c7ec51ff86a20dea8f8c7a504f21f3a858c2ad216147be13e87a49a870cdc6a151e7888647a47e94b87888e2e1a8e8c33723a147961da842107c1478e27a851ca3bf0c3c25551d3a0b21a4422290c30a8242d28e8c4f3099214fc2e04cc58aea1be436f9037032a09740f0806b19891b9e25a86e6a39302ac07f4d638762358a8acd123216e3f6279dc5b50042091c8ac4ed19e760fbc76851c7861244da69fd0590b0e13d42238d3ea36b081483f51a9855a1f528d0cf8f1f4a0c7470e519d855a0acc4f351939fc60a728c6c57f056e417a8a5c4e921e5331e2da8cc6a24f0acc4f250b1856627825fac2b302722fd2608c445182130e614e8afa819b30e4066834ca0ef1114823504d855a0acc4f550038b3611cc2b54b9b8896111461042cf859e2e6a7fdc57f160d29b653682af13513fd64d282af14d13bee0e382a29d57499c3b24ea3826e2412750c2b50566217272fc28704fa1e6a6c2c41d08fa33c67f785a2998f090436b40cd819a314e2bc8c4189ce43ca61cd15b01992fd637c90370ce609745e9847e97e716642b54bd78ade47425e9c2ed01560f9a5e4c40907c12e861db813b808e010c1f340cda53e139c2da8953027603345488c0d234204ec06691f08d2f139c4a940cd819a4a7c273904c8aa715dc2da82410b2e15aa1b0ca8915160d8454740cd857603321b0c44515b9033609d87c90d2e154c5d0921d06c20ab45e4834d0aea04ec36f80cd0d5e49945034bc9850e0d82066c4e70199) (ReplayFast.packedGroup 6 0x29be35581b120322e9c1e84a4b81c2207a512c33704d5285e4648ef2913322643544a09a1061b2a070ca0901c2205a504ca0901c2206a504c0e119be1dcc504878d02724bb2507c57121552826159878c93f710842d649f5842e457c80c49f18b160d8627983610b81277e8588ff4937f10a42d649ab8ba61c14823496f89e634f2483c41722211a66222878a8b8b19a435840e18576038229ecd310b850d86856901885d32a5c5448a7908162e22123d1c91a59076e98d90850b89038695a80e103b6091c1b082e9101a14f422287e30d322af451285750ba61b3438290471632090415181af120e31ac93a8987026608447f6490787323f6234cc445066e350c92e8add0ae615d455d8a8d25fa2afa29ec361101a41143f1853d0ae61fca29ed25d10450ba65d48b6f172e49742ba82e886c34c6450982e9055e269c4f88a25208a4b144ff42e994d6411497d8b7c848f4ad407081db048e20341748c1106c214f42ba8abd066e350c6b980cd157d14f62e9925d0e0a0a746124361978629f42c4857521690ba695a80e103b6203411d8c110fc60d842b982e924ee3002174c53d0aee16d419b8add218635cc34c834f05ce0ba4385856b0aa6411c2c98b1686c34ad407081db048e203452587e2860729ac15789a6848f076c31c87d083b7038495a85a10ae2076c181824712de26ac1b085d30dbe1c143578445208e277c92e882f0f2615344df890705e204dc24049df8ae216dc31b89df17be2a044fa8ae7048249d41518959035e285a4efc76b0ae227ec9338571160e4a921b0d2a1055a0abc563924b088a0cdc1b08add0842169c4d449aba56a03840ed8303048e25bc2b889ab13be49743ea49df96e227ec97c8b66935703840ed8303048e4ad44b7857125fe26ac2228ac714de0cdc1b08add0842169c53649ab93b20acc530496f8ae226ac504844513be49742e985b70e0a18dc8238a7f153e2bf46178241054649d40d7896f141e285e09c8a1694ff15c494549df855a277a50bc21103b928264d585712542111494589ed0ae24a842e98705142e11449338a7f158d26ae22289ab141227744f489e7066e2b747e989e50cfe169c3508409211d28262b88a0924ba174c6878b8e94130acc4efd24b253e0cdc60b8fd2935711142b889d916d23efc5304247a56a1dc495a80e1060626ac4ef8571055e1b7c35782471556153609c9174848f4ad40708303048e26ac15789df0a9a27ee2b891e505da494a2a6c571055e1b7c35787ef1de604e42a649df979a27bc9348a78848f0c0c2b880e1256a26ac4ef82471412268c2c4927e93bf15c415785d30e0a0a743fe49ab8ae2299c5b58b9913be0acc09c86df0d5e19dc77993008607076c2b880e1047626ac18189fb208a11145e28cc5066e497456e82af0eee1dec3b685a70812465a662d0130fed2f163b587db055e2c1e1d8841711d127ee2b8844513f6292c15787790ef60cdc56e90410eed292e2e9925d0e0a0a7440249fb888a1f743b58589160d0c0e95a8811256a03842b88a4b208a1f7c4d5823b13f60abc36f87ef0d5e0c0c77949fb94964ad48228595047615dc97889fa974f02ac0988264949726ac2b892b5221a292c15f87a29703064c2d44a4b8b164b8485a49ab8faa26ac070823b0f8e292c3e48ac3818203fa525c417232d26ae95a87cc83b7038495a8cdf03b626ac5258779088a15c415785d30b6e1c1431b9047158604e435c81af1d560a8a561c2af042a2b0c5404a4b97020ab49534a17853a2f124d5d2b501c2337c0ed85711496268c50b82ad1355292e2b88215055e292c5e68ac387323442525c571055e26ae2e986cd09e646aa0edca4b03b626ac3ea4a4b97324c2c53349ab97020acc95341db93b2350c4f340e18b6a1a5c0ed88251356076c95a880d01c22af42ba93191ddd038695a81db135603845258775101a13cc22292cf2435292e2ca857717522e5c535844509e615d498c85d303be1c145be92cb234e0ed421091e519da02e405f8ad9174e2c2c79d49ab83b6038495a90450fa220343f9882309e6077c31cc2af0ee9077e2b98f7e83b716d434b81db105e4ad42da869701c2076c4098cdf0fae077c3bd83c9088a15c415785d323a63dfc38284c7208e4c141178241025a292a0efc5b50d2e1dec22285710b2a16d434b8577055e174c36f87050d5e11443fc83b50842479467680b9017e0bb417b8d551e7604e456141db8ae203840ef8639088a076c78589ab233a174c3829047234e26fc1208cc526093c2e31c84451e152e062b885d30e0a2e020edc63903be076c2b882af0ba61c145c08eef888a174c38291a7208e038466293051d5709043d54cc58b2a15dc1da842123ca33b405c80bf05ee3cec4144b81888a331231cd2b50ee2076c07092b50c7249ec408463990221fbc8f282ed0c72486a0efc1db03be1de407081db208a4ad45c0844503be3aac7858a0283bf08ec2b881de97032e044fd8eab142d2e062b882af0fde1b7c35790eb1021076e3b487d5256a03840ed8eef088a3aac5c04f7f888a3dfa5c0cf0b14de2e04159813923ca447617690169ddf2e642798eef261a2de2777d1e505da46ac31cd0b721d1076e07092b5208a18e43ea80e1208a4ad477784450ae213cc0ed8f7f8ba61c142e241dba56a03848228eef088a13cc96781d388d6)) (q (ReplayFast.packedGroup 6 0x1fb25fad2ef150d27e620d841513f12dde20a8b7696f310343c44ab5881a201254fc599094d27be3fd840d101127b6640846284930aec12449af9dc236cc1908edc8c1b1ebc13d87608adb32041664249849209044d78bf51cbe09048cc424993de1834124856d135e2fd455a8a9f13d92ad666b860c93df183412480e10ada26bc5fa841f13db15e4620915b0ae2438c3728ab521c61b8c7f186e50d5611ac80c81390afe170c87289ef089627b2306c2490af215b462089af17ea183462a4a9f8af2038462085b5203e0ed42ce80bf25e60f82306d15b0ae2038420f8a9f21c61b8c37286ab08d618348728b7914ed2ad661285d28adb26bc6628ab5198a15b44d74ab5850e2ad43b44cd79cbe26ba662c9af17ea1e4c90487949557397c8cc4a9f984a2a7a267c1af099d26be4d78c54953f2aac9008a9e98ab11840704c2f86da1192613cd1f07c530968ce924a984316242c38c2c899f0cd426749af857e0924070842517ea26ba60bc55d2085305616c8312982311ac2644c01835600e40d24bf5a50a09225bcc58916f112b625683d096d315fc53f4b07875e259a55ac57f027229fa556c58320bd2a5e55e9020951313cc32e90e284934c5411d824925c52a162789212949b13b42dd4a4b8d5646ca51dc2f322c11a463489058938313cc41949ab8b12162c58043fd855e0ff2474c705150a0a8a446c3af11d11a6685785d88c1f0bc484f454b8d5e34ea2a1c3b107662fba19dc4f103a509ae08f904883bf1e9c13e878e81c30aec070412d84fa2a9a070c12d01c209ac15f80e1025a33740ef426b848208ec0efcea7184d076e0358104825b2c1c070c0e1025a08ec12081db03be477455a41df83be076c096823b0f19077e0ef81db025a09048f741db825a076c135833b048249e219dc1db01c220c2174c617067509ae09681db04761e4a0edc1db03be107413581df025a08ec34c8a2484d7033c13581db825a077c12081db255109ae0968569087e077c2358241047615c407082e924ca09ac4d18997254647e4307426b825a08ec2b4826b087e499412081df253603849518a4d23f21e5466a874685d304b42b4843f03be090411d8555045e03842a1926505d2268c8fc854b188226b2174d26525360ba45cb854b18821e522a5d29b0a9628f451d83371119152e235857113820ec44d542e988d615c45448a97172e0ebc556854b18821a14174426b97ea077c235812d048208bc2b4826b149648c2135c1df025a090411d926b17ea2da40ef812d048208ec0708ad7254609aa5facbf503be04b412081db24612fd65b481df08d604b4120823b045e03842a1926518aa49ac94d857115ae3fec1d88a650d1e152a5b4cbc50259292e2b88bf483bf03843be80e10ae204b4117823b08d6077c2b48bf50f2d04b66008a4b16d204b415c91ee9803292c5b48287025a1f3a525c12d14952f7e2cc856b179b11c48ab4bc388e605a42554b99a00600825bccfe30896170a5b4ccdd025a1e3257ec2830f492b2e17b83e69593011c17f8aa3803e054221cc5490871091e0558aa283b711ac2bf8246825b076c20e812c8c1f15fc3ca8c530f12183c3c24a85835e1afc98d412d825a28e40ed4a4d826a29fa51cc445144b086c87149c1950e29d4307c3b3144909ae94d826b14720abc82f426b8af24a6c23585710502299422183b304d60cdc9138c410b5629c2096c2bb025918368728a788a87104c8ca8a86848f04e46c2412d825a076c66e80cf0f160a1c3e6412d99ba0384096915b0c1e091c09c812d22b6076c2bf8287173211ac6c2412d83b6091c096860d05660a1c5bc9259173104b60ed843f05460eb40d7812d0a86104c20c89f88a870a1c4ed89dd088e0a748598cd70e0d04b615981390ae204b437c854724c5091e66e824722b61e2a123ccdd0f163374123899f23924c4a123c2a3035e091c2b885d30dbe1c1436191f721fa32a2123c2af253e091c53141db99ba03840ef8afd0a8615e41da844503b615c41518d77035e15f42cc85c3216a1c1415986bf146628bc27e931a83b715e41da844515920a8c6bb81af0b3249cc0ed49afa43a1e5a2a1c54305722bf40ef80e119ba11142b882a3035e308438287070d7e174c4d782b314662704508846b07661ab24d7cac9149a11ac2678b69066e2b2c6298a848a872bf40708cdd135e413422282a3035e15c42e987052402170c508854302592a8e17683e8935f15c44d78aa317864a2a57ec0e103be456c40a4abd828205240104ab9928a0a044934a2392820a0449141df81c2209c07081df1446337c55c8139056631848e18abc83bf0aec0ef46ad8462162c35649ab9e2a411a0efc0e10efa2f340708abd19be26ac117824115fa0b3c2b88bc3076211ac7f991d303be162c263812d149926ae0708cdf179a0afc15181af0ae22f0c2db8637059e111408089ab00d646145264bcda62a2f162b4843e978741349664ba989ce0df25d3c2f50a063bca5cbc4f303a52e3e1df820096d7111440a4b6989e64b2c84284ca960f03844134ad795ae0a1c60a4ad795ae299a57ed1fd15910b3e1678aae95cf4bd453f41d38ae2074c2e9905924321b3435a851f03a24c6a0ebc14904c9074e0e986cd0d561afc80c81d726351b06360931a958f0a043e44abd81c21fea540c571248d29fe2d18fef2031) (q (ReplayFast.packedGroup 6 0xe9a850c39308bd421e20e87f0a07305ac13b4c57980a105c62b501388364a327fec7970272209a14fc233036a0a7a7a1c58b05563f3275ec4e508de136a0e1c1c103860542754c58f260d3a7e10691f89d3b12bc88382730ad5077615481dc9d37341c8df4e999bae0c8c7a14975802e25d2041c03d01053a5e8f7878c9d2b404c0104e9383160634747d30f090111061a284409cab0bbc9154e3f877a42d2028c5b903f201426d5c5791a0100d601a807e91330ec423582f508f60cdc44c4da7a1d6106c6784da5a03e107c6d0c04507c1325e34f83af207132162b985750f0d31f62378c96978713d4843466f8a16328a30cc72f0e860a0439540e981e603a472a45fd8b322f0c95480208bcf05ac0d24591896e16ba169c5730ba5043e21285ac816b02d471840e59c7e3a6c0758ea8816b3a5c0758e9e816302c45228133137502c609b8135132d029601492fa80df006c0624069a60202343018da100d20f2422782c3016201bc089861b0bfa44d46d5406f8792113c161808d00d200b403581051b42044c30d85df0bfa015405a82890e861094230406988c6407c2f4806b020a3684747806922b63b047fe8e991d7901a6161808d1b42113c301901f1d1e043c30c85e705aa42840348c7d22b6369c7fe838d1b4a0b4c21a833f01c6039400180a50a0201ba034c2c3011a3684227901f1d1e043c30c85e72142186c4a5806b020a0094037846122b610947fe80691d2a3a647494069864601a40518c85055219bc2c8905f0e853a6621a87369d1f17a403581051d323a7474783ef0e69368607580f32602407c2f48da126163a6c1918e98a6173684980901f0bd203ac07982c3089e109474c8e9d1d1e0fbc012808d0222202430d85df1296015414180d49b434c0430180eb01e63682982c12b03894c061ef8460a193432402a52fb8312015297cc5bb06da32041d34a0b827242aa0e8c0151415046613e879481b704640e880da8163027c0584a0b803a0bfa125c01f003a092a058c0f3005a02c4088424b84961c0a130c261141519063209122a5e713944a952f18f1a111c3c452ef824a05ba970c25901e61ca296dc2e1062d4b3611c804304c54b2e3e581090e690e161c8838508b14b1638d81a289f313a40fc444989f211242df52b5808e0552957c4e119e949169229020a55311c418684aa918f0ebc20788c6a15715c482f853f21554a9e0609050a54b04c464552a38aca10fa950c5690aba100294dc9f90ef908062bd8200a50716c42718952a4ff13cc5259018a4f70e5c17886278a3a42dc23d428f8c4e0a3a93bc55d204149ce179841b24d733c4240526789ea457c69d526388de129a92ec6bb0e110b5e16b85a2a4b3087489e4347868e10f292ac5d9215a34ea929cfd50349175623684f30afe175469551f988d61abc36191f908f946de2d98ce89fbb46dc2644601808e44422fdc5711fb9096e35581b10ba6120412d83d4816718042fd80b2a49706c4331524788de32ca91cc33509b13f962428fe4a4630c747c85227815a0f5a10dc44504351af611986bca43b34dc2455219845e1af28fcd31b026206bc0fc51af89d2088429b417b88d21c1438387090d561a9c2eb817a99671394659443b856246ba127c43b049d34e62c38d3881a309b406851618b2a47e264bc4e122c11a5603c8c9687e70fcc34a4a49855a292286dc4e321b5357e00f8d5e98f7079463d4d7180ca35c2909c5710ba547f6022902b018d47e621185aca3ef051481051f58556174a8eec1450ce1116e084845a88a7114c3fb51d3839a07f28e5c78705121d427f8c4db1fe212ba8e1d0f11c41404e7df9012a367166c0b591de984315fc61051ab8b3612aa57acaeb15e930f628581cc983301140654b9b9736306461e519f877e0baa72fc59d25b536ce6d98e5ea10b111c82a4db3a10a4abc6d9519d8a0230c28ccd2dd0e99080611c820083bb06d40ee5197854a26628cac41d12351c8e19b929681631c8c05841b78c2206dc2f751618a16136a6bac5991ae9455e7f88a9e80a3184402885f6953f12a454f866ca1df0ef4877515389de41ba0dbd08b036e07543055119823e072a888c2db0041443615982a7139943f604f80d2a18708840e681f880a316c40e48050a16b0b9c1a450b387ce42c62b4826295d7107457550af874201fa842d2af0f05420e1f78d7097f308e4877488f8c6a33a22a1c543111e2fe2829c6b50995413616c8ff2a09308cc2805047883a48e27decfaf22323ef2809c59d1ae93fee0e284dc9feb02dc0104ff3847a08fc0104fbf84863efa42bc04110ad3f4e62a92ac9f7f09140104183809a060a60cc44718313dfe5bb87d89e7716741e082450ad53c5620b8411150d3c2e1d9844b20a53bce7ed802101720f8a5d2d2b3050e2e92777c07906f13b7620a87a0962b10543c44af5962a2bd25d2cb7b170a105c5d24b7b88362dea755c78b08961e22753d10d1016112c3ff4a91882e2a424b3c447088a259a72fc797233e1f626d9c28b0e8d36163ec8d778f5e09fc3b04d7385020a2c3a44b2d965a112c59540a7814e02a42b549ab8afe26aa698c3951a6134f622290129a630bbc20b8f8c99ff139467f4b7796ee103c3e54d1f89e640ca66bc0e1099a0922662c41515412ad655a87f698ab106c3b64c4188361fda612c4150836) (ReplayFast.packedGroup 6 0x2d6a61ec2f312a1304e25a911497331cf43fa80ad0f212e5617a93028e433ee47cb83271c411bf60548cc88ca71054184929120c9132e265865305311b4611c820117311a6e15590628cc300f403e4657991e0c4a319c2f108d6435a315cdf1030a05f46ee462789c6449230bc01f0389184e2748e1a802b006c00a81508c1313d48af8fde8beb13940e081fc8bd70e6428e4435817a10d22eec4e9028e2e522e7caa71232268c7ef8aa88b970ed41dc91b28a5716c4692450985f20f9a250d2cd19151256238830d094912362b786d0889b13ac0ff4435829633f21cfc39720010e3e00e801901890e366098447186d0e1e5c38c3a87070c24246436b9c0a0c9c707436588de12e207dcca701f50ce62348626862f0bb4678429f84660ad409c829f036a4614077825c86170bb419a869484eb06d411a82a9053109ce2778d4a8407139475e81f909de42ea0f2c1b51ee9071e10e82cc83070aa452b4169855e484a0afc4e503821372095c14b01860992092c4e309d60382071c4eb1ddd01c6278846d0c65001e1c1809106ae10d407186130b9e185c2f58339000e01c206ac4eb06f9026e2718ca280cb0474303405386ca0e9a027c4970971013613a856a8023127c251856a800339040298d8d009a38f404d804f1c72000471883830072016471780190622120c032815f0021014e0268e3d0136013c71c80011c620c9c71b8e431ffe17a424b83eb1c8239147148053041635c4715409b813638b2069c11f03ca071a027c04d1c7a09cc02685091c790136721804f1b1a38b40008e311942327c0698e350406026402640d3834214cc11380a59fce0e9a026ce4100a60134032c0651c55014e1c680a51c7101360008e31009a17d480d8e291a9200046438e30809f00047188e291c56013c80d898c809f390c7208e2d0126013c71c80a51c5601940008e31009a17841b58e2f00a617d2052c391071239140528e3a80a7000471882070406014a027ce2b00ca38b40498e411c52352472180011c620e341f791410306420c80d8e35040e1784719836b009e38ba052c2e122a9019e049808880a738cc71a804f83ca3252006c52b0755000e09581cc8003000c2e4804f1c7200040068053094239140b48e2880a705dc00f8310809f38a46a491411c81000e2ee804f00063632027c0011c86065c0c98e351c5e0254052400d800200340c98e42801b0004717869b000636340148269001a025402a85dd0b9212547144003889a000602f8e2d1c52363400680930002391432b811d1c5e00a402a85dd0b920c5c6a480d280033634049800d0b96019c0278001000600a43158e2f040a082471a8d451c65013e006809300ce1bf47154011873e390a006c179001a05e402f400d9b1a390c0068387187900367148e430932391424e8e39071e3634008800d1c8100466c6816f023a30f2006ce3907de3914241826901aa1824330804f061638ec029800d002218ac10282091c6a38cc15e81248caf195c0b845cb872239020b4c1791c5a38ac032844d1b1a05a42e587211a8d172e72083911c5601946a48d8d012605a484185cb1c7105a6102869a80cf09a40b792ef02ea04747198e2f00ce082439081691b19351e08e8e2e9a8b057415f8d608b9701946b885cb07d600ac2f48e368e4338b43908e4082d305a46a243178cae0fac00f83171c720fbc7204c3d831638ba34dce43032e38d232bc4991c85181e3818d468a130c643018e36889b0664721439fa21e38d2139c3211b1904969778125268e38a2092c6090cae19ec303869b25de38a41398dfd0b36120c0928ca1193e0afc11580331c5a390428c8c3d098a11bc722856b07220b9c2848087073e320471e8455089a0fac1f7866d1c710e7e28c8ca1193e10cc222834906a60e7c6408e3ca68f09a424ac6f11c55123e24a848e9c37139c86e4e059c3638141908f8c9c370c6418e8e1aa55b4ab4843c41b210d4d1681090512687010c063410d81d600bc22a810ca63b13a410f931c949f45b415482af149d0fe61fd83f90ad54d060ba914d03594cfe2ce8400a67b128418a516d855a0acc15389c29d8745b43d882ad0f013ad63f58785050e1f1a65fccbf1d690d6699e8ec306b238f299ec35b06aa38ea99dd16318d14ce63a38751015a1c92390c3910e41498e16d8300a3b30ac48ec4f318a16498a6f8cf31031637c24dcca43137204e45864cd98762336421b53378eae1d340848724a66b13842d88952a6670c8418c8e08a6630ed45f9532f844606b272bc39908b903961d7840f07a1036e72b80e4813b027406d506399a6418a87cc33721f210da87dc57121f5414e2ae8567094918ce0ee81b520a618ca996c5970b594cae0778e5a8ba315742e84df39bc2131c6f9532982d6087c25981a4a64f13a44a953258b0633c2991c3c3087933c667890e8a6430df41bc82ed066a431a98fc1c100fa07f298ec14503f1070e3388cf90086070a2a8cdfd0aa2136a98dc2b70ba54326257866d09b1044e8648112a62f0bd48744f4389e63d0a7f7cfef08fd4c563e882870f1d4c4e0b584b8a61f12bc25c530b85121d4a983c4af097d4c0651e8283122935b61448d6c92f3011c4bc8300a2f745ec1b150d586c6435424049238512248a97dd097022a07ea946c135133d48ae20d8786a26b0a243ac436986d2)))) (q (q (ReplayFast.packedGroup 6 0x3fc62378ff083bb077480c52e7a09e4b9c828538d89d601e40fe4e9f8bae3a7c28f538ba54a4bb20eec1dd0d65347619b8d1ca7130aa489f53878af214aa9c2c131015633f29c1c0ab19f14e061e2834700414dfe14b856a886b10d40df518ba0fa23245c441bfa31610fc0df83c49feb0bdc1f04d99817a3fd22f2c5a30bca4272650cca11b314df618e8f56950b11b454251eb8a4647ac367537b89c633a291ac46924694de6218836a886f0d5421b5377875e235a9b3d36704c94dd60609367197137be0608cb90ad20f8a6edcdef02fa376a9b9c2ab0d214dc629580e0a6df139c674536d818e0992360c1b50d813ade17984691d6d4dae06083e6a6d313f41ee53678ad20f9a9b2c0c107d1113603c844ca6c703048594bf18ae62fc29b0c469061211ec69b9136a66706046e752319c8a12f26b8c4e919d1189e6b88626a27f15c48f04ea19d42269c15b8876853f1aa435990bd0c6e190c14f50d590c60ad44d64fa785e24352709ce131c3e48c47d34f6f808e32427a6cf4d030a37da255c5670aba158c2b4910709553b9e15490169d2b0bc49354e13a27e4ccc7094e5f86123ec25c9c2b5172505fe234817e995f03746574e51a4ca3dbc5524d7f8af22f946bf41dd8c6e0772727cf971f560c647dc4b93a44e02b4343419183224342530c59d080644a42b085691121292610882171469255e2b88573180924967ed83e69123397c74a484d909a22445c9828312852246140827f12e521364928b0105162b5241cc5b30ad60f161e283c3004117e615882ab159a17e449842e785ce20e44418283116d20e613f828b11210b9e41c884d050220f2100c2e70401253e72889571c9e0d6c773490b932a242c10a894e84c3028c130417f8d5e199c35d847f065e05fc245486b90d629241f984e50b6a254c88448a594c20ab415a88a494c32984158886ca6bf1054403535d8fae0a1c3ca535b9faa136a9acc14504cd4d5e20787f8977b2ef41798bd49f1711a409b847e9edf112c54c40cd819a330a669cf9f1ede131c7c54853854e214a0eac27d0f0d03be67c9051058102be5148a3524aa28ba050c741015a1e52047c79f0f5e103c3d0402d805a023c0ea80a101de02ba21dccd308754d562b483b907762af465c535385ea140c83e44a78aba159c253437986f2451c1ba524b881a40b4925832ca6a30d1404d534f88220ecc22188baa69b1e3420b8786a6970c4420353498732148a23bcfbf004211dc36b51d9904a45a61cd91d88873111421c500589e640027ced1690f8910e606e84389f27011c38c437f827e051c010435781164012039c35706fe01ca78dc7fb0e8602b43cb44559f3a3c6c22a8f92a68f0b4c350857305de0e5420b8ca708ba03cc86753319fc635aa6a2c4f31a894b3696687d0a6471f5c3af82850f294bde1d0853aa5e7065c01981f6a2bf457c40d52cf903a1f5c08487408d0f1a1c12e52cd8eb20a143c752a9a62a209a001c55d0aaa000a8e6d1cd054e0ad44504a43883a290a001c5630ad2000a44dc89b10ea226c1558a5687e30ecc22583f0a52b0a9c2e952918af231da910c57f19e138f62c38e3ca1b7363486d468f881a1a3a906c27b1a8d47162c49294a1df15e499850c386824c8a028c5b500a141ee27591b6892b166424a426b83d609aa527c1cf149d06de83d81b6a09716c497944f9844213e2801c599255119be270866e9b4b0ed46d24ffb89d2430a7c0c4e11ff538362c9920c8d5b15d43564bf98af62fe2612c5b321dd27be61289ee9aef35cc6bb4e058486400a56bc2d905c60f9a167cad7059d37fe021904a86d70dac7028323063e0c6c701436b86d637fc19483251c1937fe7c0832b1bfd0dae1b58f82a367109422f5185817e02e45e6515fa38a1f5274dc2f508323a6a52ec56f0df2417c339853f21c91a8e20e908f0d421a8c355864d14ba43928aac20d1fa30e4c29145c58b8a3f428a4c5d70bd5450622386ee93f716544fd512589d2419a86dd01b01c1435e2c0905ea177439417892f6a17313d4504508389ce36aa0bdc4f502f6469a752c5731d49418e21283e29d6f3adc908469181ba1a42830c4eb20cd14862e090310a4140ae1c782fea03713ac8794feb88d23aa2777c57108d2488276fc3af25a93ade464847a9c8b164c8214e4388d2121a720c41b1ca90dae1b58fa2974316cc1db8ba112d502160428c7309fa31d2042c4f309ea31c2031c0630092021271ec46d217138ee15b806d1fd6078a304c2130c1138e61a2843d078a031c022803d21b538de23491a724ba44da525c4f3149643a271ac51509b12826504851c9c6713d419c4e3195223adc3f8403187be00c2717c4251a4d032e02283df2056032a716c233054e0972715d14904ed38a60bb81a29c37305c8104e0f884a16ba6f8c4f51a89363627190f291af08d42a7463d82721aac31e88d697d7105c1798bea9ae315946704d49852e23ea6a3c27f0f053516967851e8a4f149c2dd4cc98822110c82a4893876e3382318c49902e910e6830829b8e0a18c433f8439053521564498855054a214a449c2af0552224a660c2b705622782653c5731981328670183571c01255e7288ede92a330f44a88956806301145788300805f009401780311ba1327e647830e8037005c00d80c692a30bbc4a84c95817a02dc5e64c87808a) (ReplayFast.packedGroup 6 0x2d56a158a21899615fc510935f20bd28862658bf30afe15bc82f9059284e107485e8a2118be2c4c13a8b54a85f08ec67c80bb1b35132e9d584caa8230c3425753ab847240e62cd9038899750442658bd70476168420489ef082a2004402846b09e649ec3ee83bb2042098c1f08da1028202ec9d544cb8afe417c20a87b70f421dbc4008805046a06d4279846b099550b68238bd6a8235044a13942b97e650a62b79059217a2f5c20d8c5518821e7c13a87b4a84f166420f83b5203e36941f080bb08060c348268a96a83f4ab45eb541197ae10743b9881b172e205a9fdd42105ee4d8a83bc0c120ed4fc69e68abd04cd4fbe11e93cd0a123fca9f6cf7509fe3d9a016c02d1ef94d5e14087d4a6871c146955257a0be15042c29256a65715bc82c90bd05024d0a98ccf7f0502023a92bd02104c604c405590ab1d4a2bb21ddc56907760ee454b493d923e0a9c49e48f7a82220ec15b88f691f3495c15982ad11f1492610e81aca37b0acc893c2a70ecd29b69f6912714d9298e924899f055e298a8c8c0e1133527e62d089f91de30abc7bf4b318fae0ab43ca4303a6320c0a4d6c0e1135929ae778889d05622cc24d6d3fb14be0aa44d649d5a7e22cc41538a6a91431dd415487bc90c7275445082a910c5275615582b713a93bc615282ab115d341627991c496670ecc2a7499993321eb24f2d40313a307bc03f499985061d7a434d357100d213e4cc884f055221a2458c2ab0e011b1636282b5055a22c22eec5690aba441c253455580ea17720d3d191237904f609e81a68957155425540e996660abc15289d0816b02d4074932b1de1273e4e793ee93c71604a0f438d871a1114682485d90ba278c457483da82620f4157883490bf279442f82af1161279615882b713c923ce4799425856a0acc41a48f3906e0adc4795423844645360d6914d03554db600f801d003205449b649b185522cba4cbc9b105520a9c4cb49b193620acc51b5343a6861e6aa10d197029205048b654098ad2100a8cbd02104ce02f47f949a7a812296415489a6a2db3fcc6cc8262949f293c15782a51361293e56682a91365266e8b68a4f232e266a9cac28715a943d687a879ca6871f543b482750f6100568108263002a4d0a748c23d1d21266615b82ab13314c7611a9394a4a74c740a2821f24a5507e2c1858515f5507614087d2a7bb407c1c793d494e343bc23993dc93d327a415782ad135927a64f482b314e1506e3d682810fad046608c87ac9b3715e46cd54198e9a0a043a454178e9209f43a354159fe64ffe9e68262a1ab0ed421e49e3856e278a59bcb37054a0abc4ea4b3793d20aa459b487da1aa4ffc15b887ca8270adc15888f88d0f0ad43434977856e0acc434429b92fe24ec424829b12ed504615582a91069503e14087d0939f0a9415789cea81b07fca05c71b03592d5e8538b56a8130a9c15989cea80f106c3f95405814e031a498c2a71261500e01f8043020950067ed83e0a7ff093415990d4a7fb0acc15382b513a2038442f53fb85660a9c86a80e113a946062258c969e4746043c34f07876a107c99f4e8b9d163c1c0758f22a7f30a2c392445b888e116a81ad035014d4e6e2da939aa7974f2c400485d855e0ac442e53f78e761f8c0368774a7e74fcc3fa53f58b6a4dba9f9c40f10054fc615282ad14b14fbe4f182a916614fb61568a6c966727941548b32a7d708e49a293e9a06a3cea9ecc2870f212a761438a9c90ab21549ec82ab056e270a9f3c01f003205429f2c3b5080d4f8e9f182b3054e23da9f1c90f055223ca89ad1350f1d4f862bc85b3076e15aa9efc03707cd273615789cc9abf00646af53dd8aca11c49e683e2a7b710543a953cd81864f328c2c565230a0f8a9ecc2b110a949c62739270a7af366482853d59b4a4f526d0cda107c54f5617f8c8ca7a71e1c2078788a7a30cd466153738766112c9b944778b6211da9e7c01b14c14f3605d8020a797103c3f946918766112c3484925817224929e4c13108994f1e15882b514d54f16223853c8d0f0ebc056868707a14f0e0b3814103514ace55e8c8a81e30e8422680e301e2368a5f9ccf9047640840a0814923ba15ec2da8bf308de337a5f9c6fd17e52bd6959827d15e93f4637585d71fa2118a9e0c3bf17bd4efe7ed8ff4a77b13cc2f553bb8732434a83bd35507c50a6e1559077088a037414d40f7a03e107c64680ab01ed4ee62d98c7699eb142c67a52f789ce4bda9dbc41f191910e620f846081f30aac21c40f781ee01a407c51b789ce46da9daccb5119e43729d9c2a924254ec619a8c92a75f03049d183e2a75b06d41ee4a9fa5de2a7a74fc4f31d3d4dc62378d4a81f7042403680fa9ff315c47fc4d9da24a36729b3c0471fb536762bc93709b370ed45ef4ca187ce4d9c1dd83b90296050c010435b808235021aacca11b3a0d541ad8d9aa1db03046f783e907c6011c87653ab85ee00828aad1551b454ea656b85d0a74f01640d453a58c0606a29d1c0c12161172e2b285caa7434c4c0d6539fa7263ac6231837102013a4600d826487df3ac475c83ef1d214e760ce8538a73744b42958248a5eb4bd49765383a70612b26c6d01b1b1a335a9ccc429209d4e5e2bd852aa72b06d42655393874e118a9c8c18d1bc94e3e2a2907c9d3713ac4a9494785ea3a6c29f8541128e11ea8dfc64b237d)) (q (ReplayFast.packedGroup 6 0x47dc338823d285246fc3e34317958e2aac140864d0b0a503c18b89e39366417a18bc31716e519362a085a1028a47dc9ac823d018619340bb93a68ca71b940a286ab21d20bb45b98b3f0b6a194c67e48d7828a33f42da86e50d5643a41768b730ca7087c27481ff25221982326cba10971153e1cd8bd0827b04f43d59357027b153c555813d13c6168c37586bb0dca1aac32688d70ca615bc58c8c5f0f3e43ac95e89ba9633278c58c8da70f3d317e0a28ba189d2087c5d04bab89d22bb48fc84ef0a5a14e256ac2ed099d235e140854fa45e194c2d186e50d5648bc2b78aab027a235c5698ad515b60ebc236854f045e40840988d3b15b1235e355856f283a11b43e487cb075e235c3d88671026234eca07485185620abc4284b73a6aa4daa44fc785066e1e2a329c89f13c6168c37286ab0ca62aac656936316e604c41768481281d2dce329889f13c6168c37586bb0dca1aac2b7935501820f9c17687ab21d22b6458c8b7313760abc2e94ba183f207fc7ea92c48ca7227c4f185a30dca15bc3298bab1742220c2e94ba197422e2a5d5cb8b155615bc8fb823b17420afc2e94ba18ade0ac42e9465393c60a04a0e87d50f9611b427e86529717168430c4b738af22dc68a582c096332c6c58b8b1911422be25aac73b240e1f425a2c31305c60f8259ac56927dd2cbe8c883f2965716d46ce46bd8aea1af24a3c419128d2ca62d9827087e316241f8463d856618f20bdc58702f525de154897695cf16c49bd495787422ea2150c56f12ad000e150800284b715d412d4acf8ae21be2566c5b51af91b462bd86d0959708e49a241138126044a542c56f1cc929c62bc8ba094df139498f49ff882a4c922a8c1970aa127269f9882c914f422c98248a18b1a2a12267d38d099e1a5244fcaab0997132c204889f08c2421a265c9c9114e227c26589ff14de49f44504a6f8eda0aa43da49ff8ef20aa43e0489f913e229c2a080c11596098c2b18cd509da419a4edc04518f1227e26588a71392276a430c861056e0aa444f49db93b60adc154872c93b71c9c155876690c3274c15588609393337c453c1c70a8105969ac80c323ba08740b2941f285a00cc5aa45418996168409e89c9114e150420489db10aa32947e989c7055e0aa420c8b2e93b71024538908693874f346764541914e272426589c301c2279c4ed89c713fe322c82889cf026202ac80c8a7f0d62150478b49ff8996272445389c301c2293c2c284cb1392229c4e180e113ce276c4e38da7139d276e95380c12746293c1f3858505da33c44e749c39392132c9d589c2914f272409e84cb13b6229c6ac89fe94d70abc152876693ff315415789f988361f22453c9db139204f426588550b6a08ec62f8c5508360adc15788a693b7272409e84cb13f221544f38d59138e276c09889cf203229fc35885410b0a1a141e891d1149d276e26589c913f204f442a8d59138e322c52785850b461b9486f89ce938f271c4ed82a91651271e15782a5138d27e64e48cde93bb27fc1578b7c9393477498c49c394d626ce39782b70ed1220e44182b7136522b666088ac857f2b341558882827b132c09e82bf13ce4eac5a289cf159e168c37186e5149e21542b78cf114fe11ac176813126ea27244e182a9165227e459549c38ade497c4ee93771385272642a8acf19e20bb453f813126ea11ac2d186e30dca293c2b782af054a497c4e489f9875e486453749e793f2279c1548b3493f30abc15289d2857f04f426582bf081227e49d788b3a65618e615782b10e4d0afe26582bf027a2b9c4598cd70c7248bc5be8b8b075e4e0a573c23b027a22cc8148cb8916704f426588b310ba0afc535922f15cd29ae15782b105022142459ca6b13ce0adc4594a6b855e0ac4430413d828a477409e8a6a968b16842048b3f275e3dfc15287b5081e1eda59fcb3f0f620aac3974b3f85620a943964acf8b06161491782a5159d29ae8ee8ccd14d64bd4a15857f0996168c3718fe317562dc49048b45237e2cfc1528b72968b2d141528b82975715fc3f387f7237e33ba5b8cd2b175529ae5358145195929ae2bf91dd099629ac8298b711b4e225a5b8d1dd028a04f4a138b70a0a7414c3ea413d896604f25b8c4cb23ba2dc4979c41522d745ac3db505385620a9444f4fe1882a20125b8c57f099647747f0814514d650cc8fb905326be2dc2829c5670aba168c37585d70dca19ac178909d072e0b5c1b184ef060a01ac25792f320a550ce9048fe0a6bf0ac415288948997132c0a2867126bd3e6e7cd8faf063a3892a18c03d006e4bcc0d1542d843a4d640a28cad0186507c03e92f2a82316642b394111fe550ae275814526b247dc11e942918f201dc8e95429839a4e320b2c14502ca00cca0f542789d647dc2b190668cbb19742d1541f828a01640d1540b8ace15749ffc513095d0d2e1a58cc2a6bf132c0e384cb2633333416050a985e60bc43ed413d89d2087c09e871b03fd2d560a2940b2151132e9d584ca95974d5456594208997132c66a8cdf16aa50a297ac5a126312d565aa82c10b6a08ec62f935f0f564bd43d3535f97ae0a04995c4150f95317e2bd83b5203e369405d8bde83af15ec64381d716b52d562d08b55283d11ce23993fe96ab50b45eb840916aa29c62da823b14e12d569958a21883a1e92265d3ab099628845aa886917ad) (q (ReplayFast.packedGroup 6 0x17841ab4c9f8b8e167c2868c9f1c2616ec27683671bef37dc669831d1ee1286e2d084b90996130a323ceed1ece09b49f644a78a26129a043c08713de286a0d0c2910c921784323861b214e144c33681a11bed429e28984a89f8b38841ab8e8c9ed302142868fc49ebf0c3c1b54a1b94361fea7a9ca071afa28a27a6c9cb04cd3cae24d8c9e9e531fec3e2877d214e1eba3b5c42d13de18d2043c57b010e3dbc3b585a90aae157473f90209ce739cc6fb4e7f8b760b340f88baa9ce706147a68f69098e3d7a3b5c0870ed612f26efc18d031606147944dd18316061479683271e5537366ea8ddf098e37326c7cdd31bae0c646e8498d9cb6263401280291b1d1dae3b585131ce537966f28dea9ce7099c63c8019191640842b3855d0ac615a4043857b1cc3441c706476b859a021c73085131ce507763d987e303ba1daa739c22703e239cc1318e778ac633a2739c14b03e2164c739857b018e39dc33684911c2e029a73bd20b0abe33a2739c2bd20e937966f283191bcd398604384bc9cb7061472cce59064e0c847a94e59a6fa3d6a723ce77064e39ca013c027004a0002713c31506d537ce6f98de89c0305dc0d54645833e1886133803718f1021e8bb8179058615ec1268e27089e021c2d481c70a1a155c2ae8cdf2042098c0a480392232031c03d801d06020c4c70985bb09da0d9c6fb82910c8e192430d85e103430d5c733811181260442043ce270586113c0bc824d059a06740d0819704ce31e4011803d0b92015614886450c9218842f0915100aa0d5c0438e591c8e45c472d45c99cc2186c2e44df59bea382c2638e009b770a4432485e100aa0d5c04b8e83063a39fa6d6c327063a3b924c6c2910c9217848a883571b75172614886450b9236b44c6808d02213f1e72e8301003a031c744ce6504cd398632382909cbb011402382669c4f10a47938e651c35364674483271d01363e0158e6c931b363c6cb898d1b2137de70c8df7098e389a6ddce61064239726d6cdad1b8a26346dd4fb587362d0a7d8d0f1225d3e86276807b06ed3dde7e38f77098e3ed27b8cfb11f42131c7b850d78c5e189418c8628985330a42258c44a1a300e402c80c304cd26ae4d590cf89e6282285dd0bb059a067486290210ad2159c11e93f122b60bac1b3834ca17713b484cc3df0d370bdc34d508b903e1044404505d87463f4e1dd83e107c60bdc05d8b35152d3dbe4e590d104cd3d0e1d1836a9e2f3f147be851b1f713aa625e8e65833a0b325c3c15d02de40848808266870f2e1c1c344738ace11c42394a1b9012286c41342d385a64d0a6d3c3af0ae625ec39d8f430f7936761cb90ba9afb0bcc28190ea9aef16249474c1f836a281a5fdc39517c50e1e60f844b070d2d0e96b85228d8327f45fd86c11685356624f827699df49544114cc785e64ba49084cb9803a031a62fc1650985304642482ab1275276e4ed826697a315cc36f86af05e611ec2a28e62975f08749ac91dd028a50c463c4b8d872e2e325d5c22705992e862349352971b0bbc184924a971710544004b738d561afc874924d18212dc62c08583171924c68c28cc6922324c44884b3f89e613f458f4b27881e417a441c2ed219d21464288882963334ec5d74adf8d5606c456dc47b14d315141ea425ba71e096a102c3990bd6395c2918385040a4262455ca67056a22aa4e6c46d09fa3aa249fc283127d26c64e3841913620a944e649e3a3da29a24f0c4f3213926c64d889e08d372cd4131413d827a1eac9ab813d827a278c34d841b0f3d1a6e4f1879b027a10243d38adf15b61cac1588aab0d362c649db469b8e560ac42b787a502120f1c97682ed0262349c67986710f4602ac34d879896330bb41e34adf93c63b7409e4adba75e2aaa4f1c28113c627e409e4ad981c22d0a527c2ad055e1d8a4f1c2810fa2278c52793b705da43a4354828304fa3f8c3a687830a8247ec3e949e393c604f2563c2af10b5293e995813c93c710743e749bb882a1f724dbc4150e69247615882ad10e90c5e2d98d70827b04f418b8d730f350c5e09e831691af1574445c4312811221e48e87c8862f16846bb831681c7368c88880e28ca732b40608f6f26c50c5e141874c827b0c5c09e87aa857f4554226413d862e0afc09e8aab0a82194a15fc317057e2b1c55546538ade194c46b885120b9194e44190d715b50afe5558541062e04f415f88d70ca61b94355856f0ba60ac444390eb1115235e83287a88ca70c5c09e8aab057e1b942b785d30562194c44542bf843e15042bd8adb15b2160483286e50dd6417c35582bf24a6235c2da90eb175526d64da900b136d04f618b8a4f027a2aac4f18541164e356411d824915b226ec1579256949f293c5558317158f15fc56391dd0f320a9482f4ac7a4122b7a527c31715562cfc5638a4f16312b1e5558b3f0a820c5c1248ad913760abc5634b3f8af62dc24f1caab0a820c5c4f180e1164f293c56349e393c60c5c55591dd0f3e50ac3d387a5128e1e7258cc541158f435c3d449e3862e2aac5b982ed24421e9a18bc31726ad276681a80c6814302843fc431793b20c5c140858513c52766a078317155615042c28249050250743b487b1036a4da24e2c2a5055e2712326c9d905522c9a18bc281281e2aac0a283170b0a15bc2d186e5171619c48fa87b0862f2aac18b81450b0a) (ReplayFast.packedGroup 6 0xbe2b888b0800f03ac810802d17c605946458267198610bc92285a107be07a406184eb00fa08f40b780030746073c161824d000e00bc025c75d0eae1d3c3af8d430ea900be0be8dd11bd6365c6f08db11b7e37a46e2802f0122012c0858072800f0b0c003875d131a125c6e68e491cd126364c68d8e800f073c6e8800697c7408411e867123a6408411e82670186158c0018c8b02ca05bc03e84a71d36130a075ccb5005a03ac0b2857b097a171c2dd81f105992d763368e12969f4f6c3b04ab58746384a4ccc5af094918be1d186d2894b172476740eb805a03ac33684a5196a052c0a19415003a0b6c7ed83e1084a059462f85c70da241d485344a581d600b40a1814b282a0b6c16682210de607c4239866d02ca15ec28992ab074618bc80384a50952166c0ae462f866a10bc4a986d90c4a0c6431746f1872a0e6c3f4464985ee4f32075c2cd01d6171c2f0c1f119d11726823908a86af42c41f240eb805a08840f881650986050c15e816f1c2e254a016c57b005a16c407583572042266413343579ea203aa148c2fb06020b6c271801d08ea172426e408d852219242f0808d1b760d5c37845df89ca338a2e4c1c5018e33e2075c2cd01d600b411185c919163a444ed826718f2006418785df02ee06a425c8e1b0852178e57393928bbf088c8bb842d06d62b9c1d345c981d605e4161824d0de6063c0ce85c9085a27bc7768f671f8a09b42f145c981d6067479385a90aba098c0a480c7005a45dc573801d06260bec22785a1031e1bcc0bc82c3049a17242ef84fe92bf19b424b84de92970bec8888c888bbf0c7478f8f03169e3a12006c3a3001a453a086cfcb17c6303c6988c6281d7177c9cb802c814716c467440079bb6028c0be8dd51b5e36f46e18d95000e375a051cdcb1b8a365c6df810d1bd5001e05180eb000d24be28a84da911b381c8a28e108de300ac1368e4a8b0b1cec3a1872b0e661614939467b8a2a0a5c26d45df805a2eac06dc5b10af62d72016c02d19aa3dbc06d8e91191600b42ef8645844606b42598e288bbf036c338802d01b6177c92289ef085a3a447fd81cb191605bc161824d0c56191a30ecdd91e920c847a24045808a0c022efc0db005a0b34810852f1ced000e27c8003204107963d7872b231a1d9206dc5df005a32d41668cf904c61bcc001855d0c3a16a421689ef01b61cfc39681e50e4d18762ef802d04c6158c30dc2cd0be314bc67445df805a335412f8cb5002913fe78c8f011d022d3c704428d874214c42dd85b3069a385a130d021047a38a2045c08b1bd90446021896a81173d641938f6080170ddc00580251be637146cb8dbf06aa17c2012c3771c8e009404581110c3618742ef867b06ae191414180eb11de232c45e88db05de0cdc7aa408d830a13fc14686490bc20d5c73d83271cf9002e0058dc51b2e36c46df808d04c1002e723800b004b3c3c1938f108017022c01281110c3618744a5867b0c8a1bc40758ed51db23b6c0058ed68c8b3bf477f8d6f20111886103820b1bf10a6e14d892e895b12b46f5831f1bcd12b6191832b1eb500b601684ad156a19144468cef085a257c3104cef8b52157401c90208c8b12b4322888d895a3d347a884ac90c330341778be0895b00b42568ab5038e337c430888d100a2ab4418488d911a00b42d490950aba33bc8104baf9cb23792446c4ad1eea19c45d7802d10c22ad440287f7111a208a7bac02d0262286c41884ad005a45dc5514cef82622a8e4178cef105112b60168ab515463dd42d78831100a1fdc3ae83af0b060a0c25691d10f553e4e41887f7104615fc9394f7589862a8c730d2310b5d2a8e2168aa3204215742d48e61097939fe402844b10213986551842d04ce31e400c90210aba159c2b1856919163982551c42d154639fc2d4855d002939fe2168aa30b4a39fc00a84bd047a054400c85670ac615a42168e618af6144c7304e7fa0a2128400d8150954710b42bd8aa30b52155c73f4f098626384a551c14b085a169425e82bd20ea2a8c1808f9305be4ffa735c7f71046204497587e6954700b425e82bd20ea052c16686f303e22a8c39f87f70eba208c3d580b505e6061488d4aa3885a031c00e857b0a2638342af85ba86df2a8c18040878b8e43fa016c57b010e168421689ef005a0dbc4af902104ce158c4ccc55d0ace00dca02495f82f20b0c1268191033e05040a28cdf0396191a1b7cf6f005b021c2d089ef085a0b0c1268e6b133205e42659101182a39744ed8141028a0bec1808cdf003a072c36980c71eea191c1b78ec91e12257c0168e8ca20316844f7842d1d9f0c548e14da785b21b4a4cccda7010e168421689ef0c6a266417d8c2f985e33a24ccce6b010e16844f7842d1332470c187801d0032444a4ccc0870b4210b44f786351332011c17d830121fe2a8a4ccc0870b4227bc2168e6b1c4218d42bd8f97133208ec8e183271f720c3c052936c9b4f021c2d089ef085a39ac76789db1b4d3c3600e8019018d3b3e73580870b4210b44cc823b1d9e011c18082d91def0eac3694ecf810e168421689ef1cd6098c02180c7003a3b2e18791c2933304c44cc4da79c423e5c19383ab1f71266604382bd0b4227bc2bf899914fe1e9c3f98da7100139ae50d80869c9339ac1368ecf1d962d3c7244e699e1a3bdc5a78e689cd70a3427f86491cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c0d48569047a030ca0a828f02ed01360398007000600b40a4814103d20bac70081ab20a202ec11c85b10af60eec14b804c85d7001c03981e9035605040a48003034200b41dd9415051f0bac336828e85d711bc2d8857b05d60044251933d04764c1426f41e9800e05040a48073000600b40f4866d282a0a3e1a183a71c2507a600386f302ca000c01681e907760e9c1f08463085d07a6271837a83430514924416580e6001c001802d248a383c2d49095250601a40a481410746156c2ac941516ba023618a82ea80e7001c001802d0af6023472e8165034201cc8629021047a3f4c8888cc3059a16c497c84650b92072e08b8ea71f6d06861ef8e8882cb0234016807304ce0f7c70d41178de220741cb87e0811b001c001802d011a0d9403984b9204208f413380c3282a15742b486710b6233a42728117038a257c17584d1095d045e0cb82cc81b705941b5408d800e05e400185b1005a0b0c12685a122ee4a0c0398c8b204219c41338e1b0ad2159c11e80c3084a0e8ca0a90932096254c0cb8d41038a0c541758091175e1344046826d1b1e1884147811680e73994003c0030af614ac00340698b5216bc2ae83df04c5001e5d580db000700b40018069191640841338563047a030c6749415000e0bdc276864500d219c46458267005a000c810800707be386c2b18ce9018608f4a0a82f709da0b640e585670aba15a4161824d0a4201cc3158b4f0c8d01ce2929306800f01a4810856319d207a403981a9034614bc289800700d200b4810807303d2068c0d0866d0ac633a40d4852f0ad20f8421285670aba4c3a253c86317ad06860d0807303d201a40d1802d2042158c67481a90a5e000c13380c31f4106860f4806900e6068c1068007005a40842b18ce9035214bc2b483e1084a000c3388c8b072642ec3368315087a132c41981a1135600be63688ef16c600bc6274073859a07a400380692042158c6748003191615ec25380730a4e14bc2ee83151c25129e1468baa83d300b403490210ad2158c6748267018615746458003094e14841668223032e07a2290c57b220d129e016800700d240842b483e1084a158c11e8c8b0af60e4c166816f190205dc2658833135620c20d0cb2516462c042c484f30a4101a60d08cd500d10d5e1ab826d0e861fac3be806d1c8d0d5e4a788bd168227dc5e781b501ba3b320d0c069000e0af42bd81a0812326bc6d68090834341d4231807d851a0b32034c003005a001c0d0804706ae129c7e9807d09da33a42f780690be5129e1ab857b1592401c2e38c2e86db33a41b686d286af0f7c131856321320d5a0d0c02d000606841f083bb175512961368f62869f39cc3d582831061068601682bd094a001c859842500060d3c12f80c30af60b340ae9027044e0504a0a81a1062a171c67484ed2186327c73f8f9a8343001c1668003044e05e422782c3099609340d08830894b00b400384251cca130a1edc809089620521a7c6f30599001e016857b000e40841338563047a030ca0a834f094a0f7c16c8ce907b615b436944a5800e4084016834f0ad20f848108563085e491424dc95307b714bc166434f805a001c810823d04ce030c00194150ac60d3c17b835789da33a21a7c007069e00b4810856907c10d3e0168007204208f413380c30006322c33894150396158c161857b049a10bc2d092450b760eac1a7807b2126065c2768377218619b40468ea711190d3e0039021005a099c06180030af6158c2dd83ab069e19b47d0434f800e10bc92284bd204215a42b3857b0ac615742898e9c812336dc6da400781223354048802d000e10bc2e486352522000c564834f005a001c217800306ae2664061860502a24f9c09191df0ab60f821a7c007012210bc2e481dd8c6a186a075c49b06d5001e0489041000e12dc93a9422800f0244001802d000e410c2ab855d27ce1a5c13180c305fe3482003c091000600b42bd80070b52155c2ae826307be16ec9f380eb20823c22075c5310599001e048904100064f9c1898091000603ac01680070b4a15ec86b81dd002e40441ed8c9083bb169453893e7000e435c34b834f2082168409882c3049a054415e80c3007e05cc67c9119011a0b341aa820d021707743f3408d975e396c04640eb8a660b32048c02d012203ac08585c9094e417425c84a51c42305489544a781d6042c04884c1133230542608ef6821703ac0488ea90b5d03ae0488003005a15ec21780eb02920504166819d0b52156c2ab855d0ab2098ca0a85bb09da0f7c08581e996ba3e82085c31506ce0baa075c02d085e000c1d58091097a001c2d4855d04c6030c0a8801f1e11024601680eb0006024472285c90c6a15ec7e98a4c81d7024472285c90006042c07580471c8a0b0c12684c30c0a45746ae864682cb06dc795410b8006089a075c091005a000c722835701860f842ad85650772130c30291de812310bc8bb807380062eaa003c04707be3242001c02d02ca03ac81080030ac6001c03990ff272501ce810823d04ce030ca0a80731c3613044cc8c1505ee18ba039c42f097a4912003c02d01d6099c0619021047a000c6458165000e01cc2128c5f02de129a003c02d01d6099c0618003204205940398007059901ce2b48c8b1c360f84261904d0955001e0759021047a322c016816502de000c003866d2815) (ReplayFast.packedGroup 6 0x15a49828431255a0d3c2658af7021a3eec7c68f731f66131c430434f819e0e2a16fc47321de08fc11e93f0840f001c16680670746081c16f82eb85f6384a16fc0030b3206744459020840f001c166800308e643bc11f823d27e20064103815d033a17f2103c007000611cc877823f047a4fc400c8599281215ec16680670746099c1ef919f1c26065c04f8cb72815058e6eb817d1bd5001e003852e80974084315823d02dd001e166806700062e1c00384c1040e099c67c82631ac2159c0b18d2305d643540f884dd0a220d3c0254163840e001c133806702c5081e033800709820b345c383a30006081c2ae823d04be4f3431582df05b20d52103c067000e13041d180030af640841038311191e0b641fd8144840f019c0038163859a15ec63f8206800f0b345c380670906129413184c30956098c1d1834d000e045c7638f6302c6387a252c00300ce030c05d84a504be366a252c003204208f426184a5279914c625382668a5f019c293c431255a14c2253c14109723802252c30d09550d560038749008e129216fc3b508060f7c16f42eba7ce0c42103cac905bd019e03380030b2a496c8208129059a088400a8569047e4d2c00c93e72225019e00182cd044608840338c8b20a2042e11c810b002904462bd8431279d042e2ce857b076a044204fc599179a12ba033c2cd013e019c67482fb0a5e15b207cce3f05c2081c80e88a6813f0b3400183b500ce03e41338cf904c635842ae8407040e0d34085402785d6253c1aa8027013d042e11082630ace33e41338d6111f6093400183eb0792088c679840901020834085411d9b260d54398410b8262324401181e50b16129c08e809f05d6042a253c8f720be1d821a6ce5d2099081e57b8c7d1a4503e605d80c3059a088c1108b8700ce15ec15d915b040e0d3425381c919d2149c297834f0e4a1d843a5875501f21d5a253c66f1a92185c188434d8446000c1da8407080a166427684bf1c25081e8ad852b0699019e166857b094d018e10380631cce019c72942078416081c7bc411d929e1e7414187ea8023167413b811d14c21bf464780110621186e2d885b32046155c2b084068bdf329495686348bbb369c18045258a4a15b621881448a63130c1924525876a4daa27fc82505e61fe2276c3df23f913464a884fe894f32041d144a389220fe21ddc5990dfa5014248840684df38946d4826f1b910bf636982fd02890db67d891c286cb0d546fa8958800f001c6dc43598b6211bc059432587460bec39042ff89c214ea059cd752782008204fc09f016643f2175c359197e3aca16fc4bf156909be6e08e19129a36e2113c5b108de43ba0f4c58b219d0516390812f825e0ca41928e1e825f38241958f90808f011c034c3950736256a023c981072e2552016c761083a1d5a001c003005a3d441334003805a000c05e8058805b000c07f800300d200b4023812f028a10a405e81e9059a09bc0f78227033a16a42ab828fa73e254a137c101000507a616690210ac6254c08088ff08c5051684c9362825f000c09782cd04ce2794082412f800602f402382cd025e2744080412f859a40842b189531a820402023c1e9005b00b470d8e450b5e01a4754402d805a09bc0238003028a0a3418082d908c2172431a812f06d90a36060869a84df00b472e80031bde04bc4f78635028a0c0416c836c828b00b400182fb12ea03046f7936707c504be097800308c2172431a802d1cba01a426184b9057a3f4ca10826f0262051414682df05ba007400f857b229e252c247823b0c2d0a3650d80e11e523e4a137c4c31fa6099c055888f09c6286c41888271afa1fea0eecf53146504be001802d00d2022e261907705f501ce0e4812e805b1184001936513de00b43908069075500b6001802d26ca27bc31a8ce909c601a425c8a1b057a0eac1b5849d011601cc133813110621ebc419882704de0d82039c0ab0ff6207c6968808805b1184001936513de01a41d1872100d20e8c2bd800326ca27bc31a85bb0986399403484b90986000ca108471003e19c41b5866d092e12740d1821d038a00b2034c1dd000601cc0f48e5d208201a417d8301059a1a5c00f82db1c2e0af40bb4069818201a4656909904c612dc5648563264d07a60018ac3085901ce0ee800300e6410c2ab855d0d2e098c06082fa80e7077400181e9018237bc03983e283d307744f782fb0c6a4dba0eec1dd0af614ac00181e920824d8c2148cd5059a0af40ba828d08c507a6001842d085e03049ba81051942500c857846283bb07a400181dd0b5e4d8c4f78cb519aa4f9c76541e9800607742d7936313de18d467484e71916408411e8f97265e25440b7862a83bb000c9b184611c6207720b2c50b0cde2a7c63e40738ac20ee4023929105fd01362858ff0805b137c27640079dd60c9c7714003805a43442bd80030a5600b4039804d1cba001c8108267209a3fcc1ef82f7074e1b4a003c007005a01340a081a102ca0b320d0ce5d05b650520b2c007031e05040268e5d02ca01cc00185b1005a15ec15e9415003a0b6417b81e9034208ec2cf86068343001c0b2802d000601cc02681411cba505416c82f708ea0eec0d08d6109be10f41d386d3081213bc106828f0afe1974253428f87b63ef20f4c5d1074e098c1ef86d2809b001c03981a1000600b40268c8b2042)) (q (ReplayFast.packedGroup 6 0x10c0038067005e32e4180402f8576001c001810b00ce010c06380cf003a0674055815d026242346b0939319d22b9c231836708c21024289810d0622132c01780a50f8a08d40f2410d8952081c551410b800e043487f810b04ce000c846866108720b0c26182fb00961342086cbab02170b3410e800700ce178c00380030ce2033c810822f04ce02ac846810d09964a84204802f014b0a840ee85010f89019e21c8002800f0af400380118ac6408416686f3000616cc2ab85b10ac2004481184068047130c2e340118c5a06dc0ae8012800f000c2bd80110b2a04a42d4800719164144250823900cd001e003936f000600442ca802321ce00440018129004616542d48007097a3a6c7e38003002216542d48023097a001c00185950b5202947328670814b000c1d585950b5204a4166819d0a2a099c8108e9120f215a42b381c506ee353c2034023800600442ca85a9025215ec01180a504c6408400d814b0775029600380110006008c83d84eb1a1a1024094822f047602940a58e5d00ee099c0fe81ff015606bc10683ab06ee0cd408587bb0f6a336c3dc410b821604448eb8737055604be5e8880c82231fbc2228fb50ff1042e3f8873905560a64328868107ae402c1798c34814b000c2ca91770ad214842b38023025215eca028ff32822144c1339177068631ec1664023a2ee2eaa008c011196a008c645801102863334001859d04721284828857b014a1bf4715859d02c60442052c0231916004466684c30286001c2758131000608e42509051076a1b5c05d8649052e0f8423980a50a1a1024914837b0de609ac15c81711aba37dc60889872156264a008c003004608e425090511916001c2bd810b025e4a442188010825f04bc0118003000e15ec130937b27d5098609780231916050400182390942414400386d701760a5c914847905ee0fea103c50d1bed04be01182390942322c9d580d58c0a4a1a011c02326de001a011c2df0046001c06a834f1a460eac103826719f2098c0988567069a0ddc01f8ff3218614c426081731aba324413584eb025e137414d420784c2130410380430e3215b2130c4a704c10d3e16f802300060c341a7826704c608fc1a68abd09860eac2b6434f80060b7c06a8023069e1244021871907560d3c1aa4491875612921a7c57b069e010c12f81410166124424f81aa869f06b424e81a281ab0b7c01180070756035413382630de608fc1a6837705c22af41aa40d5800e008c16f83ab01aa348c10386f300861c641bb40d585be008c00380030af616641d5834f094a1bcc021825f09462d6c06a44a5a0420d341aac4c30ad90d3e0018599004615ec10e9079069e4084643819d0ad90d3e0018bf3000e0b7c2cc80230af615a42b3834d260a0ddc2188145092e033c6a742df859a008c001835500460b7c66a8221069e128e12f801486ab235c131429b86aa0a6c2bf8a7f20be211c155893886ab26544b2898313120214986434f8006235c81042df80460b7c1a784b92042098c02180c708624ab400e8fab1c420c04899434f91ae000a16fc00300460d3c13190210086006c16f434f80061664445402f805e2c8a16fc5990dfa48b2011c00700064dbc01182df069e348c25180a504c60d3489c40a580060d3c691936f0af6030c18882f727ce02941aa44a384ce4084061834d07f70eac1aac37509d6138c7d0434f861a11cc59a90ee85bf008c003936f00060ed42bd8fd321320fec89d80bb05be04346ff825f191d0b7e18682de8047001c9b78023069e13041d586d32132384a1a7d36f0006130c255847321dd008e003936f00463f4c84c84b90756384a011c0030b324f92003c0030af6001c6459051094208e42ce802302524454033d40504ee064c24990728047000c003859d09424144645857b0046019c218900d2809058e11c857b1ab25012033c2390b3a15ec64783b5017637fa027c431267d008e011800720a2019c1d184c3069d008e0038067275612e4003905100ce0e8c1a7400780ce000c00385950b52013c0118163097a000c68685950b5215ec251830d1756052c7f9416380ce001c02783550047000c2ca85a90252099c63c8019062245dc24e802280ab058c0c581851e59008e001812904ce31e401e802313b60b0c12683a300aa374408b816280ab16841d18951008e0154701404f800e019c02784a5059a13b40f8895289db000c2ca85a9097a41d42ca85a9025200542b38c83095d1296027800706ab000c2ca8e650b51013e003804f00050bae2ca8c830b51013e8108569004f1654203400780ce0e8c1668007009e009c0868149033a10c417e420798f20064188402785760b34003820700060d540a08149282a0b9416c804f00ce06741e48d23043a020410683a307d615ec126812f028a0fe412f82eb004e1faa1aac04f000e019c086c4b902190bae2b7857f21c61b9437585d705d6218c82f42eb8a460e6c1cb873923ea2cf2103c0670746081c175804f00ce12e2103c04f00ce0e8c25c820704c60d3e70984ed0da5081e00382cd009e019c25c810d02820524a0a801d00060ed410e83a30af615742b3823b260a384c300851509be2932086d021035208f40bb404f800e0b3403383a30006081c18682df009e0bec2b6404f80060c3416f8bf30b3208741d1857b033a1244027902105f6) (q (ReplayFast.packedGroup 6 0x7f615b82af116d07766078c631a5a30ca0d5c4691059029e40f81090fb10096006802508c2057411d867123ee15ec814852b02ba08ec0018cf90ce2052401281ab084a031c8fb82a3205245dc2da857b045245342d280a709a616ea0d5c15d0ce204c411d91f70b6a000c2bd81cb035631dc295813d0fd6426c41341ab82ba08ec8fb802508c615ec1d380f919bd044685481aa81f316c413840d197a21fb43da87ef0d221cca012c0d1004a337c0ae40eb88d2283a012c02501a347dc11d815c804b034407c81f10b22034407c81f10222052401280eb04c6031c0548ce1003a000c95681dd20f23a9c745861883bb07c40a480eb028215ec0ee41f1885210c42ca925a81f315ec088814102920344148802501d6098c07c80c7015200741d5803907fe3d7a07cc0c70152007421484310b2a0d649a540eb84763fcc30b80f8804b034401280eb03cb12dc79340eb804a03440888149074603ac37381e503e20c4c718814902820a441b5819f1c9d07c600e80c7182e098a0f2c0251a1a03ae0888025029203440a0857b085216540758ff300420d641e0934a81d7000c0a480ea804b04440a4814101a20a44001802501d610c41d280391ebd03be2598c7d08de19bc285915681d7007406380ee804b04440a480d1086200940a0857b01d63fcc0eec35906221012075c01d08ea031c1318cf90aba3e041709408804b000c2d8811101a205240a08291074603bc95684310af607742379405001a03ac01241dd874612e408b8fb8839718e44d941ab904e503c3d340d1a70e03420cdc5b120cd05862b8903a824b1f3422287ce81a304440a08149282a11d47ed85b1000615ec092815d047615ac0068fdb068e0eac11481610b263a9c0bb8515062a45348a785a50396045c2568e1d1dd203447bd41618b9210bc7fa81ca82bb000c1604125801a000c088814102920b0411d85b1285e15ec7ed941508ea15ac2ca84b902ee047611481aa8223000c33882c0821b406469d8c708217238475240f98ace024c7f940d398ea4bb463740c19ac219ea05ac1c5125d019e4e48066814b161c85c409f8b6214346a9819d0336171a049c343191102467ed940480fb300c8058c4280cf312c8058c08801b00e4006402f9ece06047be4003805e3d440014063991e100a017c003001b1b6c1334003857a000a003c60504ed000e00182cd000e158c810815d0c36385a003c007001a0b342bd85bb13da4e7a006c003000e00342b182630182009c88b9021005e47dc025907500c632d425e40638abe0c341079204805f000c003800d0ac6098c06080272042155c2b0802f24b64f9c820934b000500be0018007001a158c13180c1004e445c81082cd033a2eaa013c4310bdd00360068d71000e000c017800d222e012c0e383bf097a0c3401340558dc23a32017c02f0599012e8cb8143029645b2017c00d038e001c2bd8fe70a4e32b40f89066804b17740a24011a4fe1fda006c2cd000e000c012802f001a088c0088263017a0dbc02591170af63204292404b8be20032008c025001a088c003825f27ce3fcc01f80fc801b0094017815d000e000c2bd801104c602dc05e800d02a20dbc1d581230096343488b83f9097a027c2778091175e09b43d287ad0f4e4c343cf404b89861492006c00704c602f405b8003058615ec1268179284206749e0911702ba4ab421883250c8e35840698125068600341ba8fff0da50046012825f005e004411e8151007e041400340118aba001c0019421033a16a4008402f800e03049b18e5d051a27440814025800e00943098ce8804b001c810855d0ad2099c05e9197195a000c2bd80110b52009488384bd05d65042012c007204215740018cad0ce2465c13380110b523434204823d038a159c11780bd041a05e48bb819700c60c141d5834d05c2145426f80ab01ce0b0c033807f12a6015403e8455004a0e6c7898f6b1eae3b84701809304120222012c025005e012c4178d7d0ff101f605284fe80ab01f402a881680fb205c2b882f315b227f42808bfc80cf0ddc033807d08aa02d459f87aa816b045c852407d80fa02961cd85230d9e1b5433286a506621174015850e80fb00bc8b3804b144d019e1bb881700ce015602a8a1f18b24e245a9406785e20bcc5dd4063a04215740018569080d015677a8d7d0d81012e6018b5718d500be58d8b211afa2bca012ca31140a35f480740118aba15a49568431245a0eac1a6830d09721c82003c2bd0022001a005c41f276e1c0c9ea4007857a0b3401782210af6001c63b822300962b249f3815d000610e40408519211a113c16180150ad2157411d825f114e033c9a58349254231f4204807d023a002c6c890f5004a0614136894f0e9d002e040811d0a3214a403181850015012e0018007005e088421c857b18ee088c846844f058619c481085690aba159c20380cf220e229c95080f9069a102447d807d0542015402587490e961d54458872480ab020428c852900c6019c0f28e6b21463734193805480cf05f4005406392a223dc3ae874906ca4a641ab402f859a042c2f082cd005e2eac001800704c6042c11f8abd211a06740ae900319f205e46b0901f0de604c41f58463074e33a45738367193609bc2c28f93016a3ddc031838907220584782402f8216001c001825f005e10e400a402f8216) (ReplayFast.packedGroup 6 0x59c13b8559028201ca1e0c0c3277e4f32148c09f01d216841e08ce517c90a3629981a2849301ec12440e9804a08e400180e9254e215414683b517ae102482880bb152e100c16c90ca851b0a3401280e90812000c1fd92a7171621541b3814102923f6c1f082ed078e3f82146c57f0006009407492a710aa417a074c3fb004a08e4001857b06ce050423c8291139e271c07489e7051a10e427e82f514d634743e64291800600941fd83670262414405582910802501a148c4550522273a23cc36702620fec2d0800313de15fc5eb89cf0b461b940d886ab14fe34ec6158bdb1712301a22ad05f0a7e160421dca0f104110e661292291925101e11c84058b3a09da1fdc57b0b62349404f436fa0a200921b2c18f032614da17ec29705fa008204fc025047240e4012836f07f60d946459051028202ec2ce82390af6100c04f860688070ed45e443fb86ce05240a0813106ca000c012836f254e22cc7ed8bc905da405c5c5415d8176030c2bd80210e0605721b7c025047240e41b2802504721684001857b07f614341b7859d080616d433893e9152e409c3819105191e12e46208cd306363dc2201c02500060d9411c90210262501c2018b3724aa03a2201c02504720fec810813108034bb4507846910510ffe861847918490ff616e942087f715ec001802506ca0dbc11c85b106ce05040a488910aca000c012836506de16742048400875302a499f436f8b423dfc94d88691392176427a836e868f05041e2834715790d96012823920720f041b2867102620094953800307510fe667580c305fa4f340b383cb89724e9a1ddd23308f90d9e645802486cb009411c9039004a08e41dd9021028204c482880ab00060f049eb8efb05ba15fc2d186e503620d941b38bd686cb1aac23e8d3b0a8a06c41e883648783000c0128239204204c41e043c3847240840a09051017a02dc14b82fd27ad0f061e089cf20be160441043c1878214fc2c080e9141d0f062d1905f0dca1aac4e78d3b01d10eee01282392072000c1dd867102620ea61d4858110be2f5a1ddc00310aa2f5a1d4c5a30dca1aac82f885d1a76217a1c4c39316e502361ef808c86f3138c0cd437798da2f64634872318890a6e5da88ef053610ec630426b876a3fd44e141fd83fa27ac0fe826a86eb027428f433b976a0cec4f5436fa0624b4a15fc2bf05da447a1b5c4ef0c4d0d96500816916fd0c46534907c85cb2ecc5ba82f523c10b8615791e885b70f7c0eb4145828a0de214dcbb5056223ba137c9c11061029e053874283cb07941b2424987420df493183788453348c188801f0535075e786804482ef20c494b882c82bb030ca00414585b60d42088cb59036a28a2045cd2306220b9471a40258af60094295815d2296337a03fcc0d138e35ec604402582ba08ec33891f72052057401281450b6a01fc147808a80ff05740a2807f211a12e4006823b02ed022e0ae823b004a000ca1092850b6a01fc25c859f085a27bc04581d71f2e453c0884177a3ee000c114914c81b713d4416408b8a2a01fe012800302ee45dc0ae823b250a47dc03f813d13de0924413407f800600940ae823b250a45dc0bb91f728420b7403f89ef104e1fec3be87d907fa205203fc02502ba508467c867102924a148bb817700fe022c8a7842d0db609ba045c15d004a4a148bb817713de454a03fc177004a057411d8671029247dca10928522ee15ec4f7842d22a6453c045807f074e036a0f2c2a9055e2ce20eec7d9054a1f120bbc0250af605742da823b0ce233e4a108149016e4f020a2c0250af605742da823b250a19c467c942123ee02ac0708475028a0b740bb84e109b20cd4881857d03ba07942cf84b70b2214d420483931d4e1bbc3f88cd9101507960ae823b004a4a14a1091f701c211d40a2817709c2136417081f10809077616d82e1096612548d284a9085606441b6417782ba08ec8fb86710282000c0f281dd02ed0b761e1834683bb0b74012815d04764a141b586e717ca07948fb80e1284205148a78cf90156000c11483a91e2e506c0ee436b85ba0574012928508510b760f2814502ba08ec0128671028247dca108003092a05de0bb8229180107960ae8025047647dc0709421028a453c23a86710292050494285b50af6067c0f282dd05f60e8c1b584291c4d0dae1df929283cb0574338819f004a08ec8fb80e1284205148a784750292050494285b503ca12e21b3c9dd2016284a0f2c57b01663cac17d83a326f10516012815d284208ec8fb80e108ea19c40a48141250a16d42bd814503ca145416ec6e7016610a20a2c15d004a15ec86d815d004a4a1421882dd05f600341d2814485bb00940ae823b250a10c48fb80e10ce250842da857b033e34942da84b9092e123c86d82dd1e850d964eb82a513d50d5e560906486ab11a42438d3708f90d3e6068c1f168d0d3692e85d8866312d481f43258dbe329c73186af07950c0623a82fd8c2e024a175c6970aae496a16fc5d3202e1c14133429b88ea3e02148c9c713ce2e9c146c9c50c9909c68098c5684df0e9c17e426b8562219211fc6c7202e31ba06dc19f033a036a11ec23d047e3012133cc6f0bb231a2130c1770351097e69d8d5518e108fe17782f317b108f617882f3178108d65a5919d1421083e9ce8534841320cc4169255104d081e363925510bd)))) (q (q (ReplayFast.packedGroup 6 0xc2bd89d9045243341b240e980f6019c0018025199a01cc03e80b506de02ac1b3814901f62f9407440fb89ce0922074c855054201fc7528bf10a9208d205ac06700fa15ec2d88c7680f7019c05a836f01d2009464580c301f6063c0a0859d00fa139c11c8ccd0af609ac9e6909900f60dec28b8d53220903ee203802481d30dbc06180bb016a00942ce82390af603ea06dc58702c102d6033807d0af64ee41b783670292050405a8025199a019c03e84e701b60e8403d814506f9036e21783c0816b0094666807d04720dbc05d80c305fa007c54b408b831e064c97b406780060094666885500e6019c28680850392022c200836702621be482c86731fc60434133408b80ce009466682390116072403980850a1a000c42a84b91b163de436b811108ce0a42045c07300ce02142868003004a333442a84b91b1202146108fcc80cf0094666807d09c6019c2ce8229016a1594271808b19ed019e03e8003004a3334039836f01b60a8405588551c7220cc37c90590d023f8c03383db234d036e03e8025199a02ec061829705fa05041fc409f96be34ec5ac407d81b608ec338807d023a009203ec07d01b619c40a48141047647dca1085b50af6009404f889108ea03a204fc0db047647dc33881411df601f406d92850ce201cc11d91f719f202ac09885b500060ff404f84e119d1027e150809f032a4a6c41982af042a3fb40d782a2832b06541578270832b0a8408586df1812152c60240db804a08e4645811d01b60094666807d191644640a0813120a202ac953823900e6000c2bd823d032a10e40f2833a832b0bec4f7823d085a3db41a781110a06097a06dc0db00e6000c2bd852b004a333411c9051191602ac098811d03ca102a08ec59705bd036e03e92a70049020e1cb854e80fb020c11d867123ee40a4041823b004a19c40a4857b028216d406d889100fa0a8c26b8c9281b7020c338823b23ee40a49cb811d004a020c3388131047647dc67c807300060db405582a3035e067a046c0db106501f60418cf9015608ec8fb86710292050409885b5000615ec77d808d004a101c448859d0326119c23a9415032a423492d932d0812081c03e83fb1a2d01f610385d30df61b7c38286850d5e10ec2ec807d22ce11fa0cac083004a08ec0468671028247dc67c8efb029215ec2da889108ea505415181af015604c403980030329081e103885c811b020c338808d06da00920cfc2a103fa027c0578833042a3fb2046c083047633e415181af0ce205048fb8efb015604c403980030af602340cac52b054208f40fe819f07fe1b7c11f8a29032a1ae2046c0730af6020c11d8671029205047ed91f719f23bec05d8297282a0a8c09880030a5616d41aa82ed07c213540464355815e07f480b823f175a31a461482151be1020e0128377010505de2c485871845020e04180cf02ed0d1e184835482ef01cc0018025199a21540bb89ef085a0bec11e836f01563c341898f83194e2fbc1848c0882ef020c039836f0176030c1a38cc3066a05da1a3c025068e322a229d18f087908a6012823904ed020e0418025045216741b38b81080d020e0398083047a11540018025199a4a94229445581060dbc05580250006333442a939700e60094952840a880315cc1a78d4c81f70a5c2004083845204a401282290006333442a807320a202ac0418f0701f508a6012822906ef165c11c827717020d9a114c00300e608a41b38025199a04c442a833b06ee15c42e98c210d6e0bc45ee8be1251e2f1a229c85506770ddc2b8833a88170a842e986df0e0a1abc13383ff1a764cea114c02506ce08a41b6c59704720b7e5c0827684530dbc1b38131023a0094666800310aa01cc16f8229004a33340a082fb04723c34216840b0322064c1b6440b84ee15641a48f8085bf0a842e986df05be1c14357933b1a76099a201c57111d904762d8811d09c2419a200c5b104ee15ac0b38fda85b7112c37b411d86de030c01280bb052e16c411c857b06ce05047ed856b004a165c25c8ccd010601cc001800d023a063c16d40b582ce02d21fdc5710ae60fec43f88c287ff1bec36f86850d5e11fc2a2846907aa30221fdc8af16fa2e749a38b6e8223044463643a9985a30242058c5c833f0a840cf433ba02a097a07dc7d90efa1fac3a180fb103d0b965db8bad06762eca16dc1fd10661df43ec87eb0e8608541cb806d19623442146c2b1054a228a138c9f7145e281c5d08a28833f2eb41728b84813f2eb47bf8bb316ea2e845c2407380e63334012403d94de00f42fa40738006027c03984b30a8200942cd816b1e6101ce012807307f603a611c867102823bea039c025013e03a4039819f254e167427382390af6414406180bb04e21b6c03d828d05ee0dec88281b78b8e14cc0db428d80422af40b3828d278509c682880bb01864a9c95982f700f62ea20cfc003013e00941fd80e9041e067c4d885a104e24e2c2294291a54a283a107c4e704720e848108ce9205e083a0cfc02500e6027c07484e704721684148902103e233a4013819f1b010a46039809f01d2139c1fd802503e208e42bd90511e1a006c0eb83ff075247fc01e80c680e7027c074802505224a9c03983a108ca100406182db00f6255a200c025013e0e8427383fb19d6145c107407381d2009414883fb0b4210bc11c90510782) (ReplayFast.packedGroup 6 0x44d42b7857f0a520a243a787250ebe0ad437d86f90ba61a143399343242a13048e582f5015a0c42294c33b191612542bf804d03c615bc29487950f0a150426087932686174c15c84d68a8344d48e585651ca914a619d8c8b092a44d429491cb1c821e120f1d13503c60a24a1287450a921d3a0f1d1350ade1e5417e87630e8e1e1439485b7042604d4036863703c51256026833b0b42150419d8c8b05fa15b42b3833b1916153c17e8495010215b40268bd7081216844db89bb20da11d403681390ab615a4738931304ed153e19d8c8b05fa0cec645856d0a9d160e23491c6892b15b419d8c8b05fa12549e58bd6892b0cec64582fd092915b619d8c8b0a5203242b690f727ee0204000456d8676322c17e833b191614a424ac34f21522f5c2de8c54869f48ac5eb404d867632d4645834f0a6212542b691350b420134144874f169e2972026c5830b3601343c983c717ae0bc44dd458397ae26ec77787908adb14942b2d1cb27a6103c98544958a5212521a7c33b196a322c1a785310aca159e5c58bd68acb153c5eb89bb0a9241b22a7cb1517ad152e3f182ef0fe5125617e923d23950d3e19d8c8b196a14bc2948531069e1f8c24a87f2869f15bc1a78bd70df2315433990a922450d3e5eb834f08363bbc53a4541843a0ae42a093a10345150610e8c9d00b2177c0fb8017039914c615c83fa8a5f088c25985e68a53107c9ee452190fa49648e6433b86760d2e0018510867700940ef85310a5214c429780250a4214dc17e84c10f2611ac19d84f30d7e13241a5889e8a6300940ef852f0a4214dc2a0854b098215bc13e85310f55152e13e879d0eca152609c909a8a8314bc0128bd708124f7458a4537804a0462298c5d3067514be012852f038e0bf2297c0250a5e09f43ce849503a914be0e3802524561492294c27d056a1caa293c27d0f39023e2d093d304fa023a0eac1d50f3d149617e8bd68a43092428bccd50a2346ec8e0941688eb0f8c6d0902b07c1060e8868182821b11a4086409388ea024a285c3b91fe9081e103890289db15dc6bf44df8b12450226bc72905561e0226ac6e50dd64524269c86d23ea2942229c2b5054e20ea020c3b321f100f65378041007a006468184530ace339a229c34902bd0d2e1db834b08a5096e355825a89a30ad4153889c89970ad4153872c898315e467f44ad8d5612ae8b9879289534c5c25493bd151512a655b89471525129e46e88e7277a2392252d13d14b10136270804c847f45e424f404d8af219bc879804d047e033c33644a389ea427224fc41d211e0e541789173088a111c1ae833d0659096e17a825a892f106c964449588360bbc21d4491850e1e32247d09d25ca13bc91c448da7b21f4a23cc41526560a1c3c444138b461b8c7f1841320bd11567e78287248110ee2b785d30dca4afc2d14439875e1af2209d1b123f61b12205c5830b022a745b844078b422e92200c4f309190ffe05f8102870303844d68a890afe1e4c159838087fb4f8c144876287f7213c4bb82b510a509d613e89a504ea295a1fcc41d0f190f163c982a712750f0e10e8d528703280c50f89d3054e07620c1c18313490df64918a3c86ef0e5c1b1436f93460adc439436d90de47d45294367856a0a9c44043659ada4adc48d435586ca0a2413e835486cb46541418a4286ab1074494434b871e0d2a1a7c41b151d0a36146886c86834b04928433b8afe4d0a17ec2fd056a0acc39342fd8ec60adc39442e5883a0a86150885b056621d2150c2b705410b7e20e8aa485430ad44d24291a4f21e4a146c2b7056a2672138cb77050e4f4a020ca6f008217d2135c66b0d91099e14587d50fa617543eb425f871a13d41c3424980060502026c4e1009903963a880e50ea508fe02690250cdd08d6511828b05062b4a114c5b126fd085605b82390af6050c6cc860704021a52107c75905161f4207dc0fb121508261e286d0840f00942bd896a839301f43be41c388de43220cfcd85032b35cc8cc40fb94922edc52480fa831f00940e141618d16361a01fc03f13a105263d382830eb10516012865280ab0154710414182820a2c96e4141804a506208ec41717a1044609a92ec821b163c0ad921d1fbd042e42388451082251c41f40fb842627aa069c1b50bf5027e1d88b06811704ac8108143282901fe57e875680fb10743b9407b8eae104c3a94073970a0ac446540638186366a012c06327560092038c28d116e0aac59c4067884a413a031c06306ee0092031c06700fa4fd40314067804a322c03981310411018e2bd806700f601fc012823920a2322c2ce80bd028201c404593d70dfa10c402c85ef00c5022e107807c80e3000c039807b011600946458131199a0a840f282e50df2034c339810d00e1022e0338025199a0f0c03e407f80f601f40338073000600946669051191602ac05e80b7054204c40a082fd013e022c5f2942100fe03a61e28341087901fe0f2810b00fd022e2738c8b047233a40459068813f021404f8b65146a31bc63a8c212759027e04f89eb175a2ecc59c8bb51a7606d468a8380813f0214038809f24aa31c461083dc816b1aa4057cfe30bb1027e0428071013e02bc92a81b518e1027e4eb809f216e4b4a038cb5918d228a4636821500e101ee03e93fb00cf019c03d80e9016a0d9c012823904c605242ce807d09ce)) (q (ReplayFast.packedGroup 6 0x17e482f840f1a1221320f1c08f027a09242d081a70dfe34240f182aa811f0d2c1248275011e0d1413e80250b6615fc1b1906109ae04643c382d30f250d1601282810689023e01283fb04ea0dbc13e808f0f2610ec06783b7087a0cd45eb8409198a349c17690c688770f5406793d287ab0fec5eb436f804a0fec1a2cbd7019e3b72047c02507f609246848345004a2f5c661808e84eb09d41b7813c84eb32d4124836f236e15c41fd83d5087609f43c9857f0b6e417c32a841d04e910ee1b783d5049246dc1fd857f0ae21b7c82f86af083a2c444dc901887ab233c124436f888209221b5c36b20dd0db62d8929086cf0e84901927086c73fa4670428d86de0ad41b782b310b10a061b3828c84930924012836300060a021b1c5a104920094019813106c604f4173909b06da17e411d8ce686ef22b46608ac685030ddc140893e86ef4b7c568436d8b420b9c428828328250d8e0018248831f063c1afc23b05450d5669d93310d510a7e14f901884930d54124852686ab09243c243118086242406242df92ea4ad2124caab049200cc098831105be1e4c019813120324bb4355857f2686144417e8cb50a6d0b7e124803302620b7c188c2b521350b7e16f831109820bf2188c57f006604c4178922b24d50b7e019813121350926394827d0e5500f69e382ad10ed00ce1888032801716c411c859d0af6002a019c033262a00cc12482df007a322c452403d8492322c16f835f055a0ac41aa803d10e10d5601982df06be0ab4158886b23620d548b9891d0d620e5420e86a5058e11721afc03305be0d7c01e83628083112c020403d80660b7c0d383f305e227fc24b91b1007a46e21b1ca65056a22a21afc03305be0fcc0d3835513c6251c8dc803d23620e543198335066e330c455435580660b7c12481a70b3a09042da8e41237215e400542df86220b7a1a7c7c705161d3a19fc2f308750b7e01985a105be3ad219dd3f90e5d0b7e16f831199160922172c2f507a90b7e01985a11b660b7c1248bd7081200cc172859b02d609dc2b4847485cb3bbc24642df85be0a1c1a742df806627e45eb4249806609240ca42ab855609f49ca42ab94ca0a0451f42a1a3c60c6489b42498066042e2d0804d804a466a019c033009a09246459134809b00cc15082491916013408582890f09042e48982b5107d013612482b90492013415083110216322c14482fd05ca47341cc833f05560b7c19d8a5a867f0a841248c8b02160a24026831105fa0b948e6839905be21e419dc33b0d9a1b3c36a86ab0cd61994352849e867747341cc93bd0bd64d2446084ef041a061c0c684e5194607fc6898c9d1bad0b7e2bf91e309ea0b7a172cc8b0572226a085c3110492322c1508033009a0b94479833b056a114c12a884b021600f41cc927f10910cee645883705560ae448743118492322c1508cb50a610b9648d82b510890b7e16886ce85432a1416f82890542322c026878c85bf00cc02682a119160b9454282de85cb0b9420e8a5c85cb0134019875685bf29ec14489548543000c15042d588de0592150c033009a0a82168c4690ce61a9c4688d3a85430d545eb424980660924288428d946e0aac43342198272283a0fbc2f10fc10266012878c806700cc0128099043207dc53e82b51171086602680250066107446e82b5156107de019802501323a8410e8311009a438c37585d703ee086455f887724120aac25287928433134415a803d094d07de0198025013232d47504099809a0cec019c099083a01343f08033051a013439c82b50542087410c856f0ba647bc366881d02d6068c4f08c9d0bbe206a019c2a10b42086425c821d092a06b40d28c9d03ee3f5415c8032851b0a8410c809906221074012804d14f62adc146889b007a1e4c23584f324f50a360128a7b0ade1bec2e986790d9a0a344f0806b0bbe1e4a150c099004a01341728099083a01343f0856f0df219cc02682a10a9a1dca150c219009a026401282e5083a0094026856f0df619e453d8739134a2adc036828d94f60bc41bb4219996a0264012804d05ca026420e8219009a1f8210cc099083a0864026828d11c614bc7778a1c851b15bc36f86af0a9a0866012804d051a086453d428d813200940268311051a1e4c1e382ed081200946469240851b1384026857f004a15bc6d5903b05bd0866012856f0dbe1abc255804d004a12a47778ab281332f5c04c82b5054e08644428894843301345eb8099056a1ce487186ed0d4a1bac33386e50cd61aac11f4099a1c61b945eb8311004a15bc2658099051a2a0c2699209007a1e4a04cc4cb21c61bb435286e31fc61bac2eb86e50cd615fc5eb802502f20134161856f0542073c10e84ad098a0db489e85df113613540358e5723124d241cc844909f60d7c1b18099088a0864168833f05aa18ea150d0e30dda1a9437586670dca19ac3558025047e0a82265ccb517ae009417e44a989c212cc67a4495843a1394912433ba3e62f5a188c04d0b424ab45eb833b0572132c012878f004a013419d92b1004a15fc15c831086db0094290433b8676013401281df04fa2bac0ea8e550f390cee66a8025009a0cec17e821d2562077c2bf85a306221b94375913d0d56175c3c984a90f090cee02692b117ad0c462b785a30dca0db432584d283c715fc593404d8676322c026849503c6) (q (ReplayFast.packedGroup 6 0x155408c813f089907ee9658f2483df11a41cd8d3b08f6148c09882ed041a06b436d83e881eb11542d0842b0afe092488480c920be3c9407a8ec881db15e41bf93a90c0d01d603a83fe80670afc00185a100660afc07684bf1916050c0a590510dfa08e4943849d19ed03b615f85a10af60a4c274800d01da4a9c3b585ba81db0aac15f85a119164144076842d13de0a42076c2ab057e166c14980ed09d215fc6458143029604c482882390af600cca0a90670a56452c13b81cd093207ec17b861f03de255a0fdc4e9069e3a54204845f0cc214cc0fd40098b3608e42bd8acb01524a1c24c849d09263a741158008840316c4272820119450b4e2d882010cdd03b615f800305a6167415f82392042050c0989051008616842bd80330afe03b41558359255a10c40068305052218d410a834e860b29fc8df87f68603167411c82e7a0420b5e839827681db168411c90210262010c2bd92a701760cec25f8359001a018c2e685f322be03b497642d3857e000c2d08033057e0b4c2158be50472408409890510afe0aac2cd8291001a18d410a8e95069d038e05b80e285a70afc00182bf04724084828804302865054953857b0066168403d82ab1abe10bc006863480f701ec1458fce857f0a4c01985a1196a36ca155c5a1006612fa149c0330b42130a148c2390af6166c56592870152124c0c886350ad507fe85a84dc80ef225c463916a806700cc03b8291096632d40fcc21f09d200942d0848d08d216040fc83a106ce13bc14981ff08ca1c6c20481a30b4605649614293804a12342c0846902623c1c791841b05e63fbc2d141f9804a168410f84e91d6a0a4c0fc81ff0e36068c720815720ce3c8a149c025091a16040988f071e46106c74a4291838e168425c8077006600949ae826b09d60a4494e8f22852315fc20f8da50a163efc11381c50bd909ae01285a11d6a39047838f2280ef0af40128077080e090c79190e1239d01de13584eb00660094121841d052212cc10f848d21c611a42c086eb0d760a4c0ff80770e36068c0ac81671c7a122c24485ed060a13bc8a78c1d00410a4e01284eb006616740988147032629fc2f680931f7e09da148c02504d613ac121841d26ba438c1bc86eb1d3e17b2140c7150e2e41fa135c0250b42090c75a841d05e20a4401285a100660fac25c935d09060bc43518395083a15fc871844514960b5c372833d04d500ce0199217038e00942d08eb5004a0bc423c8281052312cc91a848c850300942d082f108f212e49ae859b02d60e5c2bf8a4b0bca17b427784e5038509d61d182fb2152045c7c641a79f7e4a1a019c2bd004a00cc0ccc16b0b3611e413b8241034e2f5a019c0250b4211e425c84e9006606648a98366833300cc012848d08d216842058479221210bc12185a30dca1bac37681b10d761a940cc82751e460bcc90892270f1106660ac819909160c249658dc70642117213ac5a1085e142c189848d08f209d44498ea71f523f947b24033804a12342348479006604c41dd42758816104a049c09305ee0d0c0f5837a84e31c142ec42498b42102c791935d091a09c48df85a308d20eec75a86e50dd604c435585d7057d090e24887ce840b090c0b38276806300c408241e7827e051c492837e83c7000c06e4141a4464e0206ec0dd059a087428841198a163bca06ec0dd0a220504166846119aa0834204811903c61e141cb91ea83c71184204827d0eca07561598a0a828303740478571028215e40ea8b2b0a560a440f181e714861d8c82d878083cf03740a0857903aa14ac14881e30f0a11ac5b641e384fa49a43b241d581ba0b0c0f181191d2e023c07390e30dca1bac37686ab0cd6199c2eb86a503aa08fc3c241d584fa149c387870d0409050674b81410a4e251c0ea41419d2e07544a3878481bb037428b81e708c20de420481410231079e06e837902320a4490481e3883a3a5a0e2c4f31a56433c1c4870481bb037446780dd08c21024166820d02323f448714153a1c61bac2eb86bb0dca1aac2bf8469223e478c27a8319090d05069048290808b011407f40dd81ba335415d815281bb0aec08c808f03c607148e483010afe0aac83785a306d6079c27786e50716050423780dc838b4b440e240dd95522a3c06e8ab283c7023c07081e319aa054a0f1c08f05560b34106838117ad054e1b281e30afe07649f18283132d05060d8827d0c7a26d2085c557197903de00f8152813b295c11f8a50811f023c0a0809c81bb111420c8a24813b2aac047c00301ba027413e808f07f10376169809d04fa1e4c085824917ae482406e8c53023103768e68cb507f5027613a8a21011f000c16980dd04fa1e4c1418249021615e4161808f0ae21e2c39488b1013a1e0206ec2d30492042c2bc82c3011e15c428881790f560374149809d98a6406c08c82fd0139037614087a30b6e1854395879926e6037407b87a084eb0924085857904ea406c29242d384920de4085c10b06950aae2d08af482170aec08542758afe0a0482f410b804a023c2b881c707f6042c13e87810e521c043c5410b804a0fec2b885b70c860fec3bf879f0f321d943958233027202b412e408f811e042c0ca4235830234e20f1c37d04fa4c0204ec4f30ae24bb420085fb013a4002047c2bb0492023c09e8893011e04f42bf82490b42078c01282e7046a) (ReplayFast.packedGroup 6 0x1da43a681cb02221f52043c571014500b6012800b0b420a2c31c802d17ad01ee03b80550afe08e4012857b00164a9c810905127ce36640918c2500f62dec0928a2480f70a2c3a287510eae0abc0ec407780aa0094005857100f6438c37286ed0d4a021c19d807701474c6c3b440778ae24c6c03b408780aa009403d90e30dca06c4355823900164a9c8109051026202ac021860504ee166c0438d3b0fa5021e14580e480ab002c02a808701463c1c79183f3018d028e043847900160fcc5eb4087801615c405c876901463c8c0438783056604e437c8a0f202e40dc2a383cd04b9021e051800b010d028e051800b01721da402a93b705da21ec3c140a3817211e405140ef8d5618f45e991228173002c52780b91e46031e20d833e8173002c1438763149e01542d08db30ae2031c2ce841f1b4a407c9db80b905da0f1c8f085ed091a11dc14b816b126203bc18684af26ba13bc17040c78016293c23c8bd68147002c3b481d50f050156121805500160fcc54240558486168400580c701463c8c5bd89471d6a0cfc4cd824300aa28e43e640a38486107406380a30f9a28e412140a38016028c1218a85165e03fc16e80bf017211da083c3b519c103d6355863d224602ac176913b19d9031e0058287149e0fe45eb40a38016115405183f3018e1da485581390f05031e1f98455050e2ab43c440a388aa090c00585a121c615fc37280a30ed2031c791894703b23ad44cd82b30436015453340c788aa456c054cea71449028e005828702d21d8a043cbd7117e298a03bc28b11fa240422d883480ab110466b404f8b461b943558cf122461e4a01bc4b31e6100ce7568792801700dc6458033018e13ac027800b19d23d442e3404f991608e40128301250e0644043400b806e031c0058c8b20a2010c11c857b00661684006842d13de171c710804f0b3608545ad816321e1013e0198037001a002c2d089ef085a38842bd8c8b009e031c0518131039e01dc073807900aa0a2c0c687d724ce1f4a03bc037004a15fc0058c8b026202a453f807704ce1d7203bc0370016322c0989051015608e467380772155031e01b8003001600dc6458143026241440218239004a15ec019834f0afe00342e380c71122119c23e86af0dd6438c4fc828b1c821d42063c5a113de3a52054c5a11392495443440a398ee4bdc08a85c6801700dc2bd8033001a171c7f380371916414402181431fb608e42bd8033009e00342e380030afe4a9c012833b282a04c41a7800b01ea10241f0815d05da167480b82b12655002e645814320a2010c7ed80bb254e04c414b800b1d2a000c20483e105da068480b815f25e5013e01b8003006e009402784eb09ca16e464581430262414402182390af602a495394151fb60cec07a840900f616740ae404f806e322c0a180250af600cc051804f254e02a4674901b0b8e073497d40a9806e15fc6458131004a04241a7404f814600dc2bf85a1191604c482880430066041c09f80c70152013c2d08be5085629fc8af8f24827f168464581430262414402182390af650541e082f7081229fc8af8d1b1e3200342178dc90b3a323c18e8f1e820f028c01b857f191604c4012834f020e04268438304820f00dc012833b0146322c0a1813120a2010c11c857b0066505405d8fdb01ea102403d859d001a171c64786071f6103d62bf90e314fe42ac372905305621aac5858b188147028c01b40cb8b66082201bc2bd006d024e1798962806f00cc2d08db301ea00dc049816b01da36940a38f23274a0bcc6b28d671fce09aa049c03701ea16846d9848d03f24d740498f2308360d5a049c581276e0bb427a8153223e38cc354831f0d3a390a01bc0f50b3a16846d9803304861074049816b027e4d741cd80ed028e06a40d28037041a148c36690e11e46172c28480ca81db05ac80181a68197024c2d08db30066172c2bc824302d6107407a859d027e4d741cd8eb507460bc46bc8fb91f2238140e893a5019603b2049c243083a123483286e50126438479140938b421234121841d20ca1b9435591791d6a13ac37585d70b0211a46d9810700f204249ae821f089a04c453f809308fd04261cd8d3b1a52148a083c5a1091a090c20e90650dca1aac8bc8eb509d636cc0bc8033039e4424083935d043e50342d0848d0486107483286e50d5645e475a81cf1b6605e4884810726ba16040988a7f06da17b2083c41d20ca1bb435286eb0bae16041cd85ab08ba147429183910212041c27b828081eb16846d9803301ea05ac23c81991e4610b41798f97274a051c22b871908e246aa0ccc03308f216846d980f502d6172c0f78131033207ec75a84eb0afe29fc93580938bda0bb404981e683f700cc2d08db301ea05ac2e581ef026211e42bf8e9483df4e940d493df274d06662d08db3033203d607a848d08d211e40f785a11b6600cc10f92f716da3ad20f7c479091a11a49ae90650dca1bac35586bb0bae0a8488f40f58b4236cc019824308aa03d42cd816b027e4d7421784ed1b020e6c7dc8fe7074504fe2d08db3043e3cc40d285ed02622da207ac455048616846d98033091a11a483286e50d5606c421790e51d6a04fc79180f505e6087c908847f279207ea09fc5a10486123422a90650dca1aac23490e51d6a10bc37585d71b66142c1898fab061207bc9ae821f03f6))))) (q (q (q (ReplayFast.packedGroup 6 0xbb46938409043646b416491d4847f1f543e7823f0f95090e4148819100608fe223839b0b12347a117c571100e4a2c40e40ed804249d4076908d182604a411581c90fe2060c3fc422b903204743fa40ed8042165c076904308122f4209fc13f223d086610c822b05e6057a115c3c909fe20740a988068433047440c40ed8042165c93a80ed2086304c21287f50fda06a43fc40ed8042304c93a85b1021203b40c9d27504323a9c0c9881d043706a43ff419388d249d401285710436060c3ca88070b2e15dc184934f045e094432b82771e8e064c7d7421b8ae2204c69f87fc843320641c68571100620ac0a3c41120ad04263fa87f10fda03943fc40ed8042304c93a889302123bbc07641098ae220643f286df0cee0e5417893d106b903b63f481a90fb9033650b82e48043002c01087fb0016009417981ef0f2d02fe2c690eb1a6e4a3a010c0bf1e0e008205fc0bf001620242b8858901a620b40768109106213f40a380250199082638386a7251d04262bc84e121e503b605f80d300162024084800b106603b441640d382d64a2205fc00b017e2024416858d0ae2086441884fd01a6051e16d881481a70094418820909fa036c2bc85b301a6051a10cc809105a16342bc8219102a112c2958571106613d437b4219804a15e4295882d0ae220cc4498167072e3ad2104c5890ae220cc27990fb0dee0cd42258cc3102902fe00588090ae202fc9008814828f44b43be4109801620c4286800b105a13f440484b9062a397a076c00b0212205422580ec8213009427a8469112649ec75a40ed861238da05fc16b0b362f1413b40218016008405f882d03921fea06dcf9d167102fe0058021105a207c05f883109fa036c87d93d1102902fe05f8025001600844168eef06da3ad2062c2f10b8a45e205fc021001620cc40f85710736059c41640378a163bcc17c80bf07d100860b58021018a4a2401b40c5818a002c419881f0ae24ab41cd8bd123aa34441648b84818b05ac9448021018a00de0058025006e03b441885710f8a1e5c824877c81db12cc994814701d90316010800b103e15c4419839b018a0904113900510610316010800b1066207c2b8800b0ba61b3482c90bd0af205ac1cd900109de13cc41885b108de089c79d9205045e0c343e287d91fb23f5c3be81af02110086010800b004a15c437c90590ce61a047f19281103e2fac3fd4021818a10bc25985cb0b3608140b5820907c2086413b802105b2174208cc81f053a2022062c00b0b9203145e887fa818b00940058833085e166c102816b0ae208247ed83e107c6086408c80c48433091481c41198232461477980a305b21a4c8004209a2de36820fdc2f1078d07e609c829e838b16240e2413f827e1ac20f7c571202e1be412c86730d022b6a0f3c3af081a25ea024c2f300910766234821883070e6c0c141d58736137a0e8c39b21090726179913e8363105c1924089812e141c04440378b3605ac01b409585e602520d4c34d0b05069e2238e36834b0cd48f341a1875e237c5f8419989ea3f320c1c57102cf13d4800415f816a447a0aec69d0b05054e20b85870612111c64b413f8d0a0f4a092c66d0bd20dea088d0ad223d04261bf8202820f15c46538259064903d65d982ad158902565c282ad152901261cd90e1261a105c33186a10d9a0e14199845d0a46012404a82c7236903be1ca88b481cb0e6c2238bc2818f15c434c40b985e22ef2054c39b24fd028e7e58bfb18c5013e907829a805b0e6c719400b805a000c02784cd0015021e09c9310801700b415c90e30dca002c2b885d3237a021a03ec5711a69013e0168003009e421c03e802d0572438c372804f0016028c86f899e8147438c3728bd70552437c52940878ec61e041548bd680fb00b400582b903aa449c5eb404f809e021c005807c810f013c1fc84090566015609c887b048e0152027c04f0016021c3b88a390ee5021e01682b9009e028c87180870dc9028e87186e50b4203d4054404f809e002c2d081c9009e102469382ed10f60fe2027c04f21c61b941db802d00160ae405183fd17ad028e0778087a7661e02027c02d0016013c15c83d4809f021c016800b0572013c083908301461de4904877a8147420c87186e5076e03bc3c99209076e03bc52f81b50d7e4f44654404f810e002c02790e30dc63f8c3b9809d853a1dba027d0e30dca1aac2bf83b7199616cc2bc85a1085e48fc08c82ed02ce3814240804f026214ac1e54087805a002c15c90e30dca1bac37686ab0cd6199c3528bd70306021c893823f1339021e87186ed0d4a1bac33386e50cd61aac15982a9013901de09c80558ae240f2016c08700aa009403b802d0472002c3b4874d039604d40518015223a4eda051c00b0f96072c20a8bd6810f01540128077005a08e4005828b0c72021c00a859d047200942bd83b51b4a407c9db80bb05da08a41e3875c810f0a2c0128753082a002c31c8bd680ef015411c80250af6002c953902120a204c49f380ab008636648ae8605024601dc0438c250f921f344fc88cc810f002c2d08f7f04ee438c2cd86e50d5601ee3b4874d1fbe1f4a03bc57f001615c414587510e8a0abc7e6901725da13bc17a875d1a960d3a016c055004a002c03b807b067600b404386e521c62dec3b4874d0396028c1da81350b62283c2338bf88147) (ReplayFast.packedGroup 6 0xab40ea89428317244415282ad121d01d60c5881d03160084019904f08120ae403a8795026e086c15387c283170084019904f081204a415c80750326062c0fb904b047e2a643c9858906c108fe15387ba83ef4bb480b881b250607da0c5c1290ae204c409b818703162a642c4823f1136412c3c9846b2686367435586bf14f62b54874423f82522a642c485d31a224d0c1cb8793250629ea0c9c12905720084019904f081201d40c9821b047e02a48258792847f0a9c054904b0f81086e094857125da405c945880505e24a0c3ee4193826e061c0c984e50f260e6c23584f31fba2d0c19a8cc31ca1064e6d592651f6901d6094857100ea26044b8893d251501d610d8075123624dc15392ed202e25fc178928312a901d6094857100ea245c054928b20960f1203ac57100ea13940c980a9078901d60e582a708a624d48338075088e0174327421b825215c410d891b12d224dc2c49187252a19dc2eb934312fe1394941846f12aa0bc4247421b8252072c12a821783aa245a0e5c57103270b3410691ac82d3085c9788fb482b33a8c4d440f58ae20c9204ed21102fe1a0a00dc239000e006c16b8264800f08e4003407b81ea0af42cb85770042064c11c8169222a410c258840900f6027421487f110320bcc69d86b10d0a450c40585b3077a00546459051017a081a04ec159222a12c42b892a702521f3c3b987ff0e722064108858d068e38ec27e87e106f2206a03dc193004201ec04e41b1800e005204ec239002a08e42cb80079916414405e800680f70af407a819302d20564953812900f618e49098705013a08440d8829d259506c69098659059501ee0b482bd02524454258807a82b3165c8218409222a12c401081b112fa11a469d86a90d621a74342815912ba0bcc8e883d682b34454258897d0472165c09489690b1a0c24245815904ed06c62cb90430812445425880210362072c3a282af047d072e4a0894905e6091c69d41b180424a9c41e824082d3064c07a82bd0396086c0b487cf103a1fc43b9821705e628ec2408e8f0d66045c31b86b9035e13bc30484f310324dc440d41698ae209140b4877b0ff213fc15781b082d3085c1cd8e8f0a460bcc36681690ed909161228b8304920bcc24082478d62490c828424587361da43e4821305e63a3a10dc1cb057a00843ab874d0ea21d1420b82af17a1072e01082bd01ea064c10d92a70ae2072c1bb87cf0e7220743b982171c761f8410b8571172e3fb450782e1103606bc23382728397008410d92a7039618e42b882450422484c32c86cd24364b3c16542458c721dec10b91ac83974a9c2b887d70ed2072c1cd92b884371d5c953883d0e9a15c43af874507362ffa0c9c0f5057a165c010821b20861024123824504ce09442b88285055e064c3c3425184ce1e0c3e482b317a1091e2cb85a9096204a4128824684cf1da4142876284a30084115857100f60a14527928b0f1101ee01087cb00f6093e8c986a8848f008447c822b048304a401082408437008415e80f5043609141238285149e1e1c9a68bd0848f08ac124824725fe1e0a124c4170f91091e2b881930f91091611588f9047e090e20b8750847f15c40c9875084370af407a812900424c8c116822b029e090c122821b047d091610b828525e23ce211fc021264608ac3c1876905660e6c2b887cb047e111c66490910f9a224c3e34243804223e4010822b048315c4117d28b0ea508ae3ab87cf050a1e3210dc4110f95086639782850e5103d60988c8b01e9006e00d81bf82e209da0d0c5870b122fa20c9c2f30649060e3ab87530eb603143a7417d8ebe1d5c054875c81eb008404340f18e8e1d44392875d015a35f2069c0d31bbe4ccc6e540db9da23cfa069c18702fa062c6f14087810e1d1409b8762812b0e3c56b4033a22a12f4010c02500160084019927519aa093c95d818309d2087c06d85b501a616ec83380f1012a0bec6a882c50fb1034e0058025004200cc66a9275049e4aec0c180db034220c41208555103e034c07a8193037d034e01292750306034c06d41bf89fa23a42284193888a06fc40a40338042009400582bd00664aec0c180db034220c4069883301ea13c40e48255043229ca0c1c2a5054e29ca019c2bd004200940c18c1304362cc401281930065086e60980250b2e410c212908d0aee33fc4f48a6d14c6495475b8255253d060e01082bd004a060c59841c989fa0d520c1c021057a060c0e48c1304350866162821884370094019c0330f060b143c88219a0e235aa0e4c0211826064e156825524aa1f4a0c1c183032606861208ce683270af401080251d85060e15e8021004a27a40c180250212277a0c1cc1314d904262c384f507362822076c53f08d6109c2e140d9a5da20c2010c2bd004102e65cd8fc0816b04e41a34021804202d4846927501da304c094822b017207240c187f081731fe4937882e816b03b4010859724ea009405a90431826102421285710212064c2e9905903421b3438286b508d60f1c27992d30a3a176426482ed01721ddc1c9833501b1068640281a91051064e40387f9105e02fc41540b581da008405a9275182614342cb8ea70326193c2d4910f1aa504262b887c90faa1f2c3c1846b0b12068205ac02124ea02d421486e70432042205ac02124ea03b4117823f0ae2304c12180b5223e)) (q (ReplayFast.packedGroup 6 0x42fc1e982cb258e2d82078c2850fa61f2c3d884690b0e10e2068c2f3213e1ac43428135244e08aa04fc5970b52025c03d85b30935025e0088021057a165c82185a900f6003c25e842504160bcc04b904b081208fc0fb83ad1d864a8c2a9409780424c8c0a78267045a04d4109909f1e6a1aac88586cd01a6373c24e8f370642148a03ec1e70f25003e01085970022423482184250b5201f4258840904d21d443ad82f308d2447c35486b10d121a743348753075e0c242c68fc9065e0fd42458e43012e003a03ec07b0b2e00442d49043084a15dc01084bd00fa08e4049c0d120a207bc05e8c8b192a050c41c407d8022165c8218021084a10242bb807d01264c8c3a890df0d9a2f440c58cff20361d3c4f0875c812701f400885972086008403d85b3084a10242bb82b90b76412c74d8951012603c416681f3020a02ac0be4093922a24cc4b082a7078d01f60c3801080f7165c00885a920861094846802100f612c400d81b300fa027c11a840905e60f3c341867d0d5e1a2465a809302b21e24785879082b30a147c587d2813f42340108597208610942d484b10036102411a809f05e60f3c34186af213e173c7c58a14813f0bcc1e786830cfa1abc344909f013e11fc2348776813f04dc0ac8f0b134101f601085970022423482184250b5201ec258801b0366102410587ef057232d40e5809f00fa0ecc3f6409f933e2a1c5478fdf22423c2a03ec7f50f6a08cc0d0807c803708e400d81bf0286322a03dc597002216a482184250812008425e809f00f606c411c90510156272c645904b026209dc24c824104360bcc1eb424180061fdc23587f909e649ec4fa865f21fe2d9a0d8c011211a027c03d81b1046a165c8218409057a412c11fc97b17a246a43c9423587620ebc3fe41b18022165c8218425057a082a03dc59720860084212807b01a308e40d8407b8b2e410c2128409211a15dc01080d1057a099c049813504164bac03d8d8d046901ee03d8cc714ed08d64cd8bd084171e1c14287c881a300840a785972086109484680c901a2099c991822d026a084c757820b045f1e1c115ccc70f11082e142888681a3165c82184250812423415c83fb0ae203420e5c1372519027e008859720860084212908d0366000c0e58c8b0262412c04f820b12c5027e04f92e704371a0c3579164841700844a0896120324bb435582c522f907be2cb90430006109400485a88397165c8218239084a06c20d9c0110b2e410c21284090042061c82582bd01261d441d8897b0eb9061e2cb9043084a102401082bd0ea223e45e8409381261d520b4ca4b06163f72049c78b050a1f3203dc2850f8d01d617a81ee80932324908400f8416003a023c137198d0046049924f012615dc024807b1916050c0a5823902d20d6482880750022165c2d487f101560084023900682d3024c024807b001a414464580750b2e10a471885ad0c6a0a442d3818681270084024807b1916050c11c8168808f10246be881a8023008403a80492732086c00840338fea07243fb401180f6012403a80472732165c01985a90aee322c0a1814b04720d648288021026202ac8038409002206cc6be882e80231fe41cd8010808f00843ab8021009201ec03a81cb008e024c10dd11509620c020becd7d0eb9024e03d8049004201d40e580470b2e15dc0be4047801a41446458143000608e42cb8429152206fc2d686350b4e00244b1809312e2085402388b4839715dc010807b00ea012428c81cb0b2e05f62d48c8b0296050c0988239097a0d640be41cb801a322c0a190510472165c2148a91037e16b431a8291030f085413a412b8b0e13d416886cf0a3e061c11a4107855a1a62024c1070092165c2d484b100f601d409584e903961e443c384e90aee43cc761926f1dde1e4c3c285b10d2d072e2cb85a90962410c20482850f921f4c1798f8b0d621a148a191db0f9904ae01087470b2e410c20480210ea20bcc5e8825704aa140c240410780f632d4024c07500f6073c010810704564c8c024812b269a0a14124412b84360a140d987c880934c8c115874d048604ac024891482570ab45e88750820f01d403d904f08120ae4095878d047e1fc41798106825700848278409057204ac0e58795209e102410dc1b30f0d085e17990e1032507de73185451ff1072e09b81cb0ff21f0c17982a7202d072e0e582a70f6a06ce17990e10736064e3318e93066504ae3ab81cf0256245448f80498e3e01245e8412b8ea21d2c1538bd080eb01d4953800300f600342bb82390256022c1dc859720a202ec1148c8b0262007c01081691abe032c58585cd0be60734094915f0c164bb414a864f058e2cb20b4c597037d01d603d857700ea13a48798169004232d411585970b5212c482184090252064c3c482170f221e2c14e81b31e15064e010822b0ae204dc14287cb1d861f4c3d88eef088e4bb423482330f8e1f5445d934f075a33843e64169804232d411585970b5212c4821840909d204a40b481f7165636ac99b819283ef008465a822b0e8e008409485970b5212c40b4875303ee085e2d9932683ef15c43ad874b0eaa343c23482331665064e4b3853c82d3161c2c4896c80eb165c8d1807b00ea00841159323032604a40109323045607dc0b481d514c907de14281d50f95064e2cb91a3004204a42b8822f042e) (q (ReplayFast.packedGroup 6 0x2f4645823901a9002e017801b004e01ec11c800f0042002c00a905119163c1c943819103ae00cc0118625119e08f2019cc8b02964144565859b02c63072017c01b0b36009c03d8239001e0084005802f00664a9c6459051016e02f40038131028602ac94380cb0322150c418804f01c608541d08022809f013c3fd4033805e006c03d8239001e002c00a928719160644019883100ba16cc1ed864e80bb002c00787fb00f641446458131015601743f589ef174d01762bd8c7709d620cc0e28808806701ec00a8c8b029604c411c801b20a24a1c0c8816d01e2003c005802f004e15ec010808b1fb6357c585802300e220c423580330fd60174178862480bb0bb4201403385ee0e844ab871d01ae187a00ac07b047200840198014809f03343f54033803601ec11c802120a2322c94380c30c0900be00d859b00f608e42bd80210b6211bc13b856b02da00bc6459051016e02f40038215019613940ff81eb020100be03d82390036166c2d8846f04ee05b42bd82390ad6128404890508037006c019807a8037003c03d857b0042002c078804f254e322c828801b026202ac2ab802f010a44b463b877d10621fac3fd8a811de22e9a017c02100f6013c953801b0ab2156c645813120a202f405b80f1001e15ec005852b106612ec02e802f0286025c0398515196501ce27280c113963572017c57b0a5612ec05e8605045a00ba027c0f102fa013c007800b00f602ac11c857b004215c404f8c8b0262050c0df8557010a13a418b8c7720ce150c41887eb20322e5435780730dbd0216419808500ba20c44fa812a813f003c005807b004207f464581310086272c30280eb097e08946ae404f8b6205f403d8239001e15ec010800b009e139464581310296050c0df855902e2061c63b9067062e3c340c78057069223ec26c8d6109de027c25f8d5c813f0d544c7404f82fa03c403d800f0af600840058c8b026214ac419804f00bb49544c7404f8af614ac11684bb00861814017c00d1ab9009e02e807b047200bc02780bb09d2322c0a5857b0286027c1ac90510dfa003c01080a7016e36645ef8b0b039a4bec01340a780ba01ec11c802f0176322c0a5857b0286027c1ac90510b3a04c400780f100163c3441892ed00e216d45668163086244a202ec07b047200bc05d8c8b029615ec0a1809f06b2414437e8131001e03c4010800b254e022c0318b0b00ba01c42f992ed22bd027e03d802f00670084180402f801e002c03d80bb20a2322c0a1802f013e10ac11c928703222f9431a80f10156052c098804f014e366405c82d30fd600cc5d387fa814f322c14880a71e49027e953809e806730346188d2d18c100be03d80bb1916050c0a5813120a202ac02780f10472003c010800b037e156c2ab80d908562f9401780b90fd6034421f8ce700664bac5d38c4e81a3077408c40b99b3215ec07180e90a5a02e2017c00b0042003c03d9051015603ec5f2842b191608e409880d119ce0a8c8988dfd097e00ba068c00b001e01c406840d980f6322c078800f00164a9c06c87d905621d0a06cc131023102ee027800f00f603c411c857b0042002c05d80d91916414409893e7017a36648ae8123184a048463e80e103ca484c507870501d9048609881190242079206cc0f10176003c03d82390042002c0a08135002a04c40fe822701b104d603d823900420054098800f001607f403d823925da283c23384690dae16c463840eb81d6263a08cc1ab141d02ee007807b0042002c05d92a7191641440038131008602ac2cd81510242079406840fb9306259469689728177003c00581fd24261c1408c404f80f608e400780210016013c05d8c8b20a2010c41980fb047215ec82880b71916010c2ce804b077e08a40a18131254e04d45c78b0b0b72073497d8022826b12ec28680851b163f9c3818f9f24aa458a07dc605080902ee027800f00f603c411c857b0042002c0ac9051191604c4021814306020d643b088330fb220c413789f480c702ec031409f991608e494381910b3615ec23993e1279a2e6c3278d5e809f03c403d8239001e0084005804f254e322c82880b708562f9402180fb0096050c04f928701962e6c05c8499040209bc7e140fb81f608b40038f7d0b3612ea027c18700f60564645814b20a203c411c800f0af600840059287009e16d46af808b001210ac5f28ce71e4a1f6416491310269013e64581910b36052c0989051047215ec038804f0b8e357c045940525da11bc418404f80e2166c64581430262414405582390ae20024249849927c24f3410092ed009d04ae0958bb2830f0084007800b0ec220cc095882c82b305040ac859b004201ec11c82770c0a010c0bed05100f505660a0813101e2002c00781fd0ae21b7c50785d708d22ecc62e8c73243628ba0a0cc8b00f504d611c857b1abe166c0b693cd08562f94a0284931ef903c6001807a81a315c450786f90a8a11a43408c0907520f4204fd2a717ca10ac25d80b902823da204bc5b10da205c2049c57120b101ee010800f057a36ca008c2b300ed003e2cb85770042004482185a9084a01ec0078239003612c4049400f80f616cc04b9327001e00442cb9043084a027c10582f30b52025c2588409211a113c2bb8267213e1aa435886b30d0a196c31b80d104324e6c4cd82f301e21e243c183af0422) (ReplayFast.packedGroup 6 0x1d442b986fa81af04c413d811322c216bc70785a901ae102493b8edf0f0d044e02d806300061e5a088c06d06a6044401580811975044603682b706a6016c0158e3b0df60834342810d031a06040888113193a49846ee41139ce206446cf41119aba425c73c410d8ec245847078753258e1d4202dc5a100c6000c0158007011e016a083c22325ed03ee33e8fe309ea170206bc01f004a1e2204ac007012900ae01580630b52155c2bb85bb01ae4e7a015c02b08c501be00385110c1a1e5a015c02b276a2eac90b83a680570b0c073844f02f2071c07f84630202437436d885706e2171c2dd8d651a323264015811280c701bc03140ed8e360402028c0510f59037627380070efe0374031920d0e8e496c2ab895281bb0374076800701e203748208791000e1dfc3a3815b2082001c0ba805f0bfe1a5a078d04124b6164425b94230ab607c402c86db0a11037600380dc81db001c07680dd8f2e03743c740ed8742001c820908d0f1232d43c787630efe1e442c780ed04461d1c184810c81db139c29c853b09de12dc043834681d72f443c740e98586018a071c0250179025691b809481c311b427e931c81bf1dd43c781330eb10366219835081af184c4a940d599a2333c2dd40d188d601e4990839302d1033e1198139203206d435490bd053103368bb8cb50a1a0f0a065c5930b3210b2061cd2b0e12175c1ee836106ea433a060c58b207502f60038148803f001c3d08753003e09fc00187ca8107200440187dd0fda201c17983971c6501be012808280b7001c0ef40518f2a09e43eb401f8ea609ec3c4401d8f1e38cc3ca40199faa13a491d4017802e01ba009c019003e16d42d8805b002605bc00e8e170582073400180f700a100762d985b10032007400f90232222435c84481b68027007c0b7801900b616cc2af85570b6217fc05e865f0182385c00990230db212bc242811b0f51030600c805b0bfe02f432f85b10b6a007c3088181018218b416081cd0006182c02884c7029a26440e7851b014a188a060c65f0bfe16cc2af85570b620cd481186d9095e121406f40bd8b62144a05ccd69000902de00382c08167139475e92ef038501c62378070812f187474c832b063e374a04ac77f1a8e1d1a041c007033d01c6258816480cb078c09e4063800e466a02bc11f02aa00948ae404d8ae20f1c97686df05da04c436184ce809704448d3403d809a3612013c2f1213a42dc2404023875e103496a400f8b6a0b02006c7f9081a201a005c095062500267fe877c800f003c0118c8b000e167411c8263008600f4012800b00ae009c038908d249e04a42d48009001a050c025830d00c60eac071406385f60e8c86b4023800e003c11c857b007a2e3c2ce80250016009c038908d249e025c041806300861fcc2b9800d0286012c05981632252102439d87d123b2205a006c00f004a00f411c8083012e010c06a4007801e00f4003924f004e00940058070800f00f4007800d20a2322c2cd8025000e050c021800b004e01c40329115016e008c9c9802501c606ec86040b78016003c012802700e20194147800c80cb003c0068c8b047200f48289287032202dc2cd8025000e4a9c005802700e215ec71884290b5a18d424e8065042a10a47a1400d8016003c012802700e200f42cd8083001a07bc00489be801b00f40078239250e05b40058025004e01c42bd93cd00ce357c5aa800d0be500f600780270079025e645800e81074144007403d804a002c01e8071841e209a01ec239004a165c17340278006003a011c56302ae09da010c69f015e19f200dd1a1111a0c841938f84801f003c01140158b663a6a007c0710016003c93a92a8801f006c00781c700424234013400f80e2003c00a802780164aa200ac0210016209440b808302521fcc20b8c131042009c22280cf1019003e038800b2552006c01081290016485c40b87f3082e003c5aa8015278e00f44574021812e002c98a8021196a006a04bc097004100de2238090804300dc00582bd104a2004954806718261fcc4108021171a1f8a010c2bd0016006c01b92a90aee406c609800b2552019c4ea800f0042209201bc00b006e0af49544037801600dc40b88250fc60e640058817100210444128447004e304c41040378016006c05c88171002104441284eb00f204942cb80bd104200dc96c87f30d1e1c2a05ec59702d612d42e88276806f02e41028037001620840058801102e111c412801b017201e40138393020a0f7c6d140bb8736009a05cc0710016205c4008b550822002c4008589278a205a038c1c7003701c4005931500e2006c005857f08c20ae420489a720bd029e96382ef068101c60388023857a008a039d2db06260b8c21e4071857a01c4039800b001e49d4609800b104a0c0c010c5d3004209c455d409f89ea0e7a04bd27500e501c600d800b00ce209a02ec4432121006e038801b00ba002c15c89a7150a006a048c58904121142045c1851eb9021618a8fa880f7161c29e401b803601ce005882680e3002c40b405d80164c52027d3d10dd100ce3478b90805f111c013c4591a5e469a011c00b2599006e00582bd259a304c00582bd003620943c780218aea1f4408388208037002c93a92cc802b1bd41cd8824801f15cc2ba8a8c801701ec010801b005e002c007804b077e0c3467b400fa0a2)))) (q (q (ReplayFast.packedGroup 6 0x12d44fd801c805f021c00e812900ce1e5404f878d07361e24936802e813f021c00e80670f2a10943c780710f22027c2ad859507c21e241769360813f021c04cd17f003901c62c984b5021d00763c780210f2e1e1c038878505ea019c3ca839701321e349a6801d21c2064c3a340998f0e01c43c2878f05ea019c3ca83971c661e440108797013210242118d070f12198c3668cc722ee0ccc29181890e8d02663c780210f2e1e1c038878505ea019c3ca83971c6639143c84071810e01c43c4878716f21e3c17980990d621a1434f40998f1e1e1c2bb90eb01f21e4a038c0870f0e1e3c04f80670f2a4c3448384ef09e611143c986270f15019e06e80670f0e1e143c780710f22029c3c4807da42223248bc406781ba1e141a9807d0f1a1e3c03880210f221e5c2c3846922f2109409486a90f121a7418480670b22122c3bf815b0e8d01f61a9807d0f1d00763c387950f1a0d4c1cc82f5003a1e4425a82fb07463e42048c78d0f0a00843cb83950252026203ec78500421e5c0388791018a0242038c78500421e5c2d3807d0f0e10943c6839500e101f63c780210f2e12c42d38785015a108c3c49177222a0b5403e40ad8f1e1e341e480210f2e169c21480ad1a7a1e2a056c39505ea00843cb85930b664c9c056876300421e5c33a86730c1e496c3a340ada7620d72053c78f0f0e0bd48bc86b10d0a029c3c6934d243e450c19a8c930f15029e010908d0f2d027e846878c81331e2493684de80e3102421084df0f1100862d08020804f009c3ca80950b6a01bc15c807101324c9c03940278e8e1e3c178839714961e4c013813100e617d40e0806b22f6080a013c39705e2009c74784ef0426491c3b140998f1e01bc15c877f0e8e1e4c80c86a90d561a7436689cd0f22026404f89e10f29027e3c7879320321ac4352809f0f1a169c20484b10f1e0d4c178908f1e824bc497e82fa813f12c42c9810f22c208ba04cc7470f1e01bc15c877f20321aa434e89cd0f22053c04c84ef09e61e5425891ae813340643548fe3057232ac3bf409182521e22044cfeb1a6e447a043c7970043008403140418e9e1d54020875c8107018c001806e8103114492e8e3c80ff02c448688f5027224aa039c08701bd01b627984eb01a1016e00387ae807713cc061402b800200ac003881f00fe47bc04c402b8002001c01591f1003209ec3ab9095103200ec2d485950ffe15f402d881b00da207465a8773016a205a036c5d924ba228202dc0190056000400391f10b5216543ff9095103216bc18484090ab609ec3ab805b103a176438387090d1a175c1f884a3101633843f0405b8002001c11182ff01e20e9201dc4ef09ea13f440e92af103500ae01580010f1900ae00c8001004a1d5c13f80030f9d008600381e303bd006600c8063000e1ebc0f187a68033006400380010f4a27ec3d0844700421eb41cd8bc3212a1ea2010c00700424cd43d54021800e00644fd87a100021e9422385a90b2602443d44019800e1e9c0008f27000e018c0f187ae8003001c02d80010f5e45842d78e0f0b52164c3d084090f3e15f43d48309075e006481686830cfa199c35d868907ea1e9c2348e4324960cbc044848a80330bcc3d3400180b600ac000874322c216bc70785a90b261cd420487330ab615f439e830900321cec05f82f30e7e325c2258ce10e6d0066015800100b61d0c2d485930e7a458439a8e0f0e661cc496386830d5e45e439d4001800200648b08e0f0b52164c01087e50fba1f6c75b87e2804300642d485571d3600642d485570b5e102470791610056008417e803b046201b434b877b0ff2201c3438139104901b600c802100560bf401d8e0f0b5215f42d784090b264584039806d0fea2e645f840738fda2f44400406d80da1db427a80b50fe501b605683af01f60f4201dc5af0812383c0758786804300642d4855d000e000c9418cdd0581006603180030002016c3f58063005601bc083801909d6008426090610a260f0a010cf1b0192035200cc05b00021fac3cb8231001200643be8579104e49a407c88308033016c3cb82b50aea00ac78d863e8003000400c8020807315c480b86fb1ff204c434290808043016c0318cb510660d4c0158003072e209c17880210982292c41840219e36032417d8eba803300041a980210b52164c65a85570056001c6b88095043e006460040218b5215f42d784090b26383c8b0802106a60e9a010c35301060bec0108039105613fc409830900e63e1a01cc0210ff220ac27f8309230100861a9839700721fcc41082ef004100e68548f908003016c000877d22c2383c2d485930ede1db43bb92c70d061abc8bc877480030d4c02d802b01ae02040008063013e20cc0538827044601b41a982f1021a016401c803b1cd9043601281ad05be3a02053c02500b6002204fc0d7004a016c000800900da016c1cb8fa7104d0006015835301ae0204012806d056e383c2d48593190a03240008b99021a1e1c13c82590f92027c053410d8056009470780c900da00042d7840922c20adc0568edf0f11029e2d4857d0ab616bc20485931c1e458406b802500da0d4c0158007014e1fb43fa87f90612508c04083151c9a39bc13681911ce9029e08687890f220bbc0538309066a325c21e8eaa821b08c41778b9281af0adc02d811101ae1d840868e0f0d0a) (ReplayFast.packedGroup 6 0x17400a82ed00ca1ecc1f083e90ac202ac74d80110ecd0196178801580821eec00a87b9088a017402a87c3009639143df401580ea007402087bb00ba349c176887b0ece005482587b300ca1f0202ac05d0b5e017403a801d096e00e48278068808301b43d8804100aa3b0a036c04100ba15dc2308409084a108c3da80030f6e0ebc00e82b30ece33fc3e0897b0f790156012804980e600e2020c06d0f8201043da926f0f79010603a801d0082017421287bd00aa012402e406d80824a0c02e40418f661ef4178807b00ea0074036805d0dbe21ec3b3804109ca021c3e1407b8f661f040fd87bc80eb009400180390f6201ce003827f0f3101c613d803880db15c43de405d8f8a001c02e879880d309ec3cc406580ca1f1400e80690f8613cc9de86cd0d961aac7f191c50f6e1ef4235847b04b60bb48f287b480d300743de80650f8a49a43b384e923b61ee4222833711322b743da87bf224a12c46c1406580421314012800700ca02f202ec27d0506013e00e8025007101260248041009e00e409b805f211a0934275904b12a6157c2e385f7097a03dc003851320ea3832027c04909d6013c05a8952809f15dc80d80b6809b019c2ec4049809a0124846876e8093113c027876d00920bcc88f8777096a00aa027c0410ef61094038877702ba1aa488f82ed1a4101060208001096e013601c800704f61d92020c577089e0934003802b2082423425b8039012a007c048827b04421ea402f830901a603dc1898629225900e63ac8041009a03543a8874f007201d400e404d809e1d7c026840900821d3c01c875900de3914034875a809f00e40378759009a10242d3875b08d201043a791790d521a7409487530186254c2708d770eb9013606a87590ae201043a786f90ce6013c01c801d04b20132027c0410eb2013c61e875101aa329a027c05d009e1d4a02ec039025201ba027c041007201b40378593208245fc020874f0ebe1d6417880d50ae21d5c02e804f0ea901b601c806f0e9e1d643ad846926a61d4409480d108c2060a026d1750eb1010606b8761008200e400e80d50eb215c402680730b6e1be43218673000e1d24118825d267204a43a98d3b0eb64104722875f081210940e88756809b035c3b080410e4a03543ac8571002a1d54026875d08d61be403680070e9101b601c801d0eb215c445886ad0e960ec42da90610ea1013606b92830ec1010601c8041250601ba020c039003a1d643ae804124d21d12020c7590eba11ac06a804c807301043af80a700721d6403d875d1aae01b40e98744814f2b9c01cc07b01ba00e43ae80a70eae02fc21290ec817f03543ac85710df219cc8758750814f03543ac80dd00f602fc3a99045014d02fe06a875900821d7c01c875d24261c1468240a7823a1d4201cc0dd20961d6406a807b028a00e43a8404181ba1d649cb875d08d6029c2ad85570b26165434b875b0ea613f421f8040814f029c3ac93970eba11ac2bd80d50ae203043a784e71a021d5490080be81831d64821908d081210943a9918b0ea1029e0609041014e1d6a060c7570af603543ac857109ce34043aa903b0182161c3a4924f0eb5029e3ac874f01aa3bba03dc07b0ea203543ac80a7023a1d5a01ccc3d0071029e05380030e99029e3ac807b0ea203542b882c3014e1d8437d8685242202fe846875280f7000c053876100061d34392807b0eb21d7c2b881290ea602fc3ab8e0f084a48c205fc41122d101ee001874d0eb204a482087530eb602fc3ab9337088e104403d40dd8ec2035e3ac8027800e009a06ac75901aa000c3a682a50e960ac43928083250a1d44179823b0b6a0abc3a2857b01ae1c1406e81310902331c35887530d0a037c828874919ce32ac3ae912d1aad037e3ac82f301560f5c84684170ead03763ac80d500061d34152874b05621c94942875105e608ec157874519fa339c05584350eba4c0c1d8875481af1aac56f93850901035600e82a70e9616d415987450eb2020c74d904b264e1d3c3ae875f08d6355c93d40cd80060072034c519019a0d4c24183eb00d20346212818280d31d7c03484f501a21d5469382ed21420ce2068c3b308962f0c8d387050d5619fc21b911e80d30d4c3af875700d203443aa84431785034669382ed1c6503360948752818716c42d9875d09fa010205fc7250562233c777874e816b16c406640b185de03ba056c00723e1009e2d08026814f001c0ca403d800e00f204fc007246d026e00382ce81330aa4070409182e63f5427c40878bae19dc35790e505e2119c247406788d213d438287070e121aac35385d7223e44dc18c851c80c70e5c17890d2805f097400382310f5d009e0f18062803b00bc037801d0252019c3ca8027010e0e6c3c64087804e0e4c8d9801c804f1e3c0178747003a019c3ca80870f26009c3c8817b1c663aac97882ed1c5d021e03387950f12162400e84f308d6347c7ee93d11d55009e01380670f2a1e242c480870f1a4bc4936903309de4d4404d81a50f15021e2c98098804f009c0338795003a1e141788a4b03361e4a013c0670f2a00bc043878505e2009c52587810f2613943b180731dcd021e0338795005e138c275879300e649fa017c01d00ce1e54043809f0f1a0e6c0178791014e1e249788589012225bc819879309de11bc198914f061d029e043802f0f22)) (q (ReplayFast.packedGroup 6 0x36001801d0076410c2ad83e10092007c686800d08c2012400f803b2086156c686843f070e13fc7ca401f809616bc25b803b2086156c686904f08c209ec00f87a500660f843cf404b809616ba01dc5af009a00ec82784b70f4e09ec3ac404d80760124412403b809200ec82787ad2086155c9938d0d1c8a16bc60a904f096e018401d824d2086155c2bb814f00fe14b404b403b8b5e09ec01d804b896e00e201dc231007611a417680490096410c2ac804d08fe1acc321825d1c5a014c1aa81c909de20bc65987c280a70acc024877a809b00ec23482ed04aa3fe2024c03b00920bb40af8d0d1002012402685192086156c223844b102e203422f8053087901360268d0d1001013601d91a70e0e1a9c346806d09ea410c2be83830612013489b406d80920bb401d806d00e242847194071a09e1e9a036c04905da00ec686904f02be2be40728b0c809316bc024806ba21e0b32026c26d0a8a0fda024c51900763914686804d09ea0122026ce450a29012618a80491f5a3e6418e8e22809301247c483231c15012618d83291c2900ee6868e45208615f402580cd08c201ac026859100da15740388049007601cc6114049838e28b201dcd0d1c8a410c2ae857d019a1184035804d0b22012c03680710aea00ec1cd8049100500ee2c88179208603342be85591c8a343416182a700ea00ec1cd8a0909de01cc6158cb3169101ce20881d480e305e42ba82c31836314450e8c5b00e20a9c3dd803b19ce3162038c6fb24021a1461b92111a4e1fc2036c2b300da01dc628406d856615d40088c2318ce111c0a3404d819a012c722904f009a004458b827b1309013623080cd0aea3914686806d12fa25b402682a72515013603690430afa39144828cb50586412c026406d88c203347228d0d209e01b457d8b17161e26f409b904b163a093c80c406d84f60332035c0cd0b5e3914827806b00e212dc03985af00e212dc17680cd0096391482782b300da03348278e45009609ec0088b1680e726f413d890480db24b44c2823100d901c603582ed08c203342ba804b208615f42ad8e451a1a413c038807500e6308c6338411088e0e6c8488d1f19922f546328ce1187d01d623080cd1c8a343415993fd145a28349418411088e0e6c1d18fb680e715d4039912321d228b45068a2b0822111c1cd9091199227cc6708a1480e71aa47f1807302720a7450640738d66190c3548fe304ba08c461c4071961e314450e8231056601b609c864080d7071c2d790430aae15dc9939006809b1d7c4c5803b1309012e821855d0156098c00e8575009a012c82185571c8a15dc230806b25063f9c9fe928b103101ae0258e450fca01cc0258e4508c201343fa80b1103101366868e451006012e2d7804b096e01c2025cd0d00d601b4821855d0156098c2ad804d20c6342c1f282ed0096095c12c90171001018603082cc809b2fb40268be680972a8454d8e51009501ae055806b2086157403a406b80e21644036806b0156410c2ad85750462118403d83e30fe2039401b8c0b18063384234934f17ed01ee23080710b2201b482180ab0ab6391468683a300f6342c1f28c150612045c7538fa480f71fc40728bbf018a300a038c0390156410c035855d04c609ec00e406d88c20f2403590430aba02ac13185af0ab23914686904f0aee01b4038878d00f6245c0ad807d1e2a2a6c179808901021e4c2708f650c624d6a044ca9b1e2a056c932808909de13f43c98b2909c2136c17d8fd51eb101f603680712086157405582630f1a398403dcd0d0b222a840168a9a80e301b468680710b221ffc4008807005b0bcc016407180e201aa036c06d00f601ac1e480710b22207427f815280f7410c2ae80ab00eb098c00e406d9d6e039440b406b88c201b403a8d0d209e1e8403587a480eb391482787a880e7410c2ad80ab07c501b6821855d0156098c2be8e450b5e343482784b700e628fc523890d148a0c24613806d147901ce05590430ab60f8c82185570d2e413c0398aed1c8a2bbc6868ae915c2031423087f080e7410c2ab8d0d209e1a5c3d085af096e410c2be8e45209e01cc572846101621e92039c07315c611840588b0c80e7103418483af0aea11a403e82f3124205fc12986dc80db1034179809c80d7413c07287ac804f009c071802080d34154204810507d201ac441406580ca37ec0c28f4e80cb06049c8405589d212dc69940498822421200ac015007201243d88003003a001c03440498092005600a917700b9010613c8018802b1efc03287b300da01543e184e700ba161c00a840900821eec2bb80730f7211142df87050e161a9422c83930f7a2dcc29587c080e701943d987bf00aa1f0c27391db00b901b603287b309de1efc27e87c100da161c2ed87b309de1efc27e87c100da017400a840900821eec2bb845907260e7459487bf00aa1f0c02e84ef0f66139c29a84b7007213f43e085390aa20054887806d0f7a453c2838505081201043dd87130e221ee403987b502521edc189830901163842039c58705e6450c6b1868302fe06e418382e880db01043dd84450c4e1ee2032c7bf00821eec1ca87bd21b2031419a87b7002a017421087b500821eec69e8c930f71015602081090f7500563de805d00821eec00a84471a1a1eda00ac0150f6a01543e18041120e1eea00ac075003a) (q (ReplayFast.packedGroup 6 0x3e3c18e83151f490056013804d000600ec03f801d006601741668027002a001c00685a524b6083410e8197033a011c86e805700e2006409c87791a8a1dea00ccf331df23cbc00c8ed28067009c011804d0076158400483e70db600ca011c027009a00ec01189530012180c019c07f0c9d008e013800d004644541ef8003212a180c0198083268100ce013800d005e008c1ef800301063002011c027001a1694027802700ba00342d285b907be0f6400184bd000e180c011803301070414018835a8047009c00685b907be16941ec802303ea040a019c0331c51020640c8447100501fe22584450ffd01ee3e587cf0fae069c3e840798cca2b3a03ac4e720d500ee0948026806700ec0d14025804e00cc012804d190a01d4006842322ee01e40e382fd00f6356c3fc92550fe901e6012801d009a321403a800d084645dc0e3825500f201ea03ecec11d720c64762407b904a20840bb819880f304e43bd80c70eed01c64108775104602643d3403381fe009402680c900663ac40384077a152152a03ac4b7000101ce21680cb0b5100262d9800880a3001c028407180ca437200cc01911d501be25b802680db496c01340699a060022033d15b001101960e3802e80c72e6487b80a100c3096492a405f8f4e09e43e8405d896a00ba010c0212069016e010865680af008407c404b8042436a024c0210495011e0109304808300847f3403d804243ca01dc021024d00de01085ba806700842dd8d010202002407f84630db602e2011c0210276081a008c0410039002601d87cd101a00cc0118009002200bc0f8800c806700240068421006e00ba008c03300120044178802f22ee204c719880e8067008c0198010806f1ff40088023101600248bb880f018a2032019c395072e30ea011c02f0012071c0068425084600440018771003a1fbc3fe82b30045004601b87df0022004e66a802e802300240088007004203b400982cd02024e7c01985bb0216385c0cb85a880272eac941800d084a000c74d84eb00f2011c00991fe806f012c01e80092506001c3d18813101600dc408403d809200f4004800d0812000c53c8b3b17720a9c5e88bca8097002402580538b2a013e92d802e8093008402480108097002401e8429001900f60108011007a012686d87de807b002400684210fbe4a0c017917705d6012474d8007101a00f45848b51189a312404c8a18807b15c40018007007a012c0278b05142a311c5a682310a01013e03391a68097002400684211d4d012600885611996143402c864f04be197a01ec0071482268c3c9905b14a900ee02580398032013a004c009000e00e401d81e3160500ee01d8025000e078c096403b803200f400189188073006400380090136009455c4011803e004400e804b0f99004600380390022023c01d40118022002201cc01f00222abc0478aa680230034008842508121fbc024812e8023202c006801108421fbc00c803922ee07c44078813005a2032008c7fd003e00744058011088e0034204801904b200e48bb880f0176204c65a880d00ae1dc2008c447001a102400c803922ee203c05d8813196a20340088770803f009400f404980a600640248025128a0ac442140538006012602482b50039012614688730092014c46d88d300ba23548bb805a80bb32d446c825524a9016e00c884280a7001c444827d10e500862bd857700420022023c23705f6306467d4043a2ee00ba013c027001100be01c8019803200bc00e4037873607a200cc289003100be0bc801f810600dc3388cf90086000c00f8953005e0d7a01bc003016d007e003800e8033016c00c904100ba09ec1268179000e1ea43d380370f3e0bcc00f87650442024402f806512f2034a01bc00704f61e9c02390410f5204a43d08037018a1eac941879c803301740068409008e09ec0bc800700321eb42d2839b00c21e9c09b805301521e7c3d581290f42111c2c4903309de02cc02b876480c3011c003827b0f5a0e6c05287a880bb05e404f404782f2027c13d80070f4a003413d8007211a10943d0879f008e1e9a02dc27b00b5015e1598575210a21ec9098a0f06320582029c39b082e085a026c4250019012e003930880930ab4455403d800e0a2413e8926807709f4581402f83da015a004c00900921f6401e81c700dd002601e877d104e01243ec800910620074017874303f2014a017c2b319ae033c00a4009904e01243ec803d003a017400492130e0a01a42e0400980c21d0c02687eb09c6012c01e801d0aea13bc0469351194611bc40a833509b606bc37c8673005e00240e08caf002900be40a803b0c8600f400e8575005e02ac78d847d202e15141768ff722720f6a030c04d0fd6138c025803d003a00ec31b864300c211bc90b877d001200bc055806900c613bc26d81af03b60782034c58b00b5018e90988f080c320cc90987050bb220b2026c03d003a0134272877d009620cc2ba806100c61d0a030c06100960d4c9c94061807a007402684e50efa0acc00483530096207c051803b0c8600bc05580610ff60bd495680f480c300f400e857500d2456c5b5404d80921f6401e801d009a0176153805385760172026c04b106600f400e8575010e1b7a025c0490fb2335401e806e809303a401ec003007900c61b98030807715c42db403386d2118a00fc2b303b1) (ReplayFast.packedGroup 6 0xe000c0098409003e0074004800104f2010a000c02f000a0134036800b000200340198035007e00b401c400d803e00740098409000609e4004c0230f4e1e7c1568bd0800b004c00084290007007c00e803b001600bc0008055000601bc0108011008e111c18483151f5d000e00f800100a20eac00240018002009401740018002004c00c844f003e00bc0158003003a01bc0314003889e00bc015806f00290006009800f0032000c00082fb003e013c018803d00920112001c02f004a003418a8001005e01bc012800d0026003c00c801f005200740018041006e041403b81f5002e0022001c01f003a006c009801f003a00bc03784630726006400180270eca1e7c01182f322b1009e00f801d005e0094013801f003a00bc012806f00c20052014c02f004a01bc0558015802600640068409003e002400e801500360ebc179813f0f52009e13c8032804b004c00c800d004a01ca009c02f004e004c00284610755004e0298012804300440194003803e000a009c0070726015c013801f08ca004c014804b003a008427a805b0bb21c1c353848708d2205a025c029073601641848411088e0212014c01d005209e4587839b163d00a6014839b0095016e18c830900b9002602e805b05e60022010cb1304f2008202ec80300b2057c02dc04715f209e454d4059808e2bfc13c8aa080a3000c00e839b00a9000e0018050801f000c00740278b22009a02bc6e7004d015600180ac80a73434013404f8b4a009a026c595004d012e0018b9e808f000c3e5404380061f2201fc0030fa100e600187d6806b000c3e7403380061f4a014c0031761009625a80268047000c3cd402180062e8a00cc425004d00160018027003e00bc00e8575003212dc02a8591000a00ac008876908121f2c15990848033000c013801f003a00bc00380510036008425a802304f21ea4012803b0f420c2400c8003004e007c0178021000e12d400e802304f21ea4028801b004a00ec3d08309084a069c0564025800e00943cf4023804e000c00f802f004212d4028801d00361f4c01187c9004b0bcc7194023804e000c00f802f004212d43e9805100761f2c1848023003300647d18ee507da2f0a011c003004e00bc01084b50fa600ec3e58309084a01ea010c0270006007c00e801b00a20044010825524aa42543e94021804e000c015801f002200742ba802f012602bc3e986e7081242143e5803b023a1f2200dc003000e017a00cc03b182a2d1200ac0030f92005413c8a93151e06a4546401595e62bbc0d48aec801b423401340098006009c3e48007003e42345fa400580a6009a001c027000a00bc0128003001a07c44128027000600bc006802503e200143fc8027003e000c004802f001a00940f88005014200e420482f307ae1a0c3579123038e1dea002c027005e00940048039001a102400a801905e600140fb82b50e710066005801b0032208200dc02f004a0e6c40b401980121cec01c8575056a059a00ac02f004a000c3f8839b0016002401c8015056a02944624015805e009400187f10736002c01c857502ce1fd2009c5870b12200a004c013059a002401f810080270b34009821d005d004e0048013006a0062009c02f0026002401283a301ce000c17d811700ee005470180291e79005600182fb004a0e8c0bc82c3022e01dc701850f1e2500260139283059a007c001801501da3c9c01781970036002470b80ff15e2036200dc027005e45dc001800d002a10a42ca80272506007c00180ff00424b8a00bc3ef04b2036a00ac025005d0016013839b001a10241798d072305000e0018015000a451c0138003002e254c0f982cc800701940014017804e02d40174003804e00140268003005e180c00380170755002e0218026800700bc0058003000e00143bd8603002d000e013800b22ee009c00282ed002a0034001804d007610243bb87750ede1dcc17e8309073601e4196400b804e002c00d84b700e9006e0138005002a000c17e801d22ee0bb400d8027009a005400282ed0006007417e8575007616f440b88011a7e208200dc575104a40548914017804e45dc25b94228017009c0068003003a15d400a82fd007600148bb8c1507be0bb4026840919aa045c005801700360c2440387ff27761f7200dc0811056206484887e4802f3afc74180f31e39002e39e87350e8234fc39c4005802e01ac00b800500d200bc0058007004e013401d84b7001a0e8c00a81c70726000c20480228017009c00b800500d2017400a8003009a00ec005801a80474a0c00e82fd00fe15d482a8817103a1dcc40d813913e21e92002c027002e000c00a838f000a16e401d805d06260134011804a800b009c4a98009037a001200bc2cd004e00bc2d4855b22ee0054001804d0076088c00b871b00b20c5408a86db0a1201a41d1811700fe01f47908e8725c23d2a00bc0270b52156c1f38027005e44540e39177002a000c00b831104c1008e0238026802b009c01180150b52156c1f386db00664254026803b062a012e033801b80fe006a019c0270066011e02680470d2e0e92023c027009a0eaa00ac02f01da005200cc6db01f900560338027001a169492d803300ba008c026803b00fe00542b4805b0756006a00ac027009a003401d807f0b4a496c02e8023002a012c1d181171c3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35724 : (runProg 6 (evenMask 217) (s35724,get4 s35724 0) p35724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h79 h94 h95 h100 h110 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u95 (R u79 (R u71 Z739 71) 79) 95)
  have u77 := (R u95 (R u79 (R u71 Z745 71) 79) 95)
  have u75 := (R u95 (R u79 (R u71 Z748 71) 79) 95)
  have u111 := (R u95 (R u79 (R u71 Z751 71) 79) 95)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35724 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1132 7),Z5272,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z5775 u114 114),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3424,Z6857,Z3424,Z3424⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4952,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u28 Z1401 28),Z5369,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z5968 u77 77),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3710,(R Z7014 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),Z5066,(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5479,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2839 63),(R (R Z6284 u77 77) u111 111),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3880,(R (R Z7375 u52 52) u77 77),Z3880,Z3880⟩⟩,⟨⟨(R u28 Z975 28),Z5175,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1984 7),Z5613,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z6696 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4785 u12 12) u76 76),Z7798,(R (R Z4785 u12 12) u76 76),(R (R Z4785 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4889 u12 12) u76 76) u114 114),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1223,Z5295,Z1223,Z1223⟩,⟨Z2271,Z5800,Z2271,Z2271⟩,⟨Z3498,(R Z6879 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z392 1),Z4976,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1484 95),Z5387,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2658,Z6032,Z2658,Z2658⟩,⟨Z3759,(R Z7074 u80 80),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z845 65),Z5091,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1825 36),Z5503,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6356,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4201,(R (R Z7480 u80 80) u111 111),Z4201,Z4201⟩⟩,⟨⟨Z1015,Z5199,Z1015,Z1015⟩,⟨Z2070,Z5634,Z2070,Z2070⟩,⟨Z3071,(R Z6732 u77 77),Z3071,Z3071⟩,⟨(R (R Z4804 u12 12) u76 76),(R Z7821 u52 52),(R (R Z4804 u12 12) u76 76),(R (R Z4804 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4911,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1274 121),Z5319,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),(R Z5824 u114 114),(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,⟨Z3568,(R Z6898 u111 111),Z3568,Z3568⟩⟩,⟨⟨Z485,Z5014,Z485,Z485⟩,⟨(R (R u95 (R Z1601 u87 87) 95) u127 127),(R Z5406 u114 114),(R (R u95 (R Z1601 u87 87) 95) u127 127),(R (R u95 (R Z1601 u87 87) 95) u127 127)⟩,⟨(R Z2717 u100 100),(R Z6110 u80 80),(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3805,(R Z7155 u111 111),Z3805,Z3805⟩⟩,⟨⟨Z892,Z5117,Z892,Z892⟩,⟨Z1902,Z5540,Z1902,Z1902⟩,⟨(R u57 Z2940 57),Z6452,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4748 u12 12) u76 76),(R Z7544 u52 52),(R (R Z4748 u12 12) u76 76),(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨Z1058,Z5220,Z1058,Z1058⟩,⟨(R u121 Z2125 121),Z5715,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z6777 u52 52) u77 77),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨(R (R Z4822 u12 12) u76 76),(R (R Z7849 u52 52) u111 111),(R (R Z4822 u12 12) u76 76),(R (R Z4822 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4933,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5341,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R (R Z2503 u80 80) u110 110) u111 111) u128 128),Z5848,(R (R (R (R Z2503 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2503 u80 80) u110 110) u111 111) u128 128)⟩,⟨Z3651,(R Z6941 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z620 u15 15),Z5039,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1698 65),Z5454,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2800 126),(R Z6204 u75 75),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3854,(R Z7267 u75 75),Z3854,Z3854⟩⟩,⟨⟨Z941,Z5153,Z941,Z941⟩,⟨(R (R Z1949 u46 46) u54 54),Z5581,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6612,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4766 u12 12) u76 76),Z7623,(R (R Z4766 u12 12) u76 76),(R (R Z4766 u12 12) u76 76)⟩⟩,⟨⟨(R Z1101 u54 54),Z5240,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2183 u110 110),Z5748,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3355,Z6806,Z3355,Z3355⟩,(R (R Z4852 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4874 u12 12) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z1145 7),Z5277,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z5781,Z2242,Z2242⟩,⟨Z3430,(R Z6861 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4958,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u28 Z1409 28),Z5374,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2635 u52 52),Z5984,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3716,(R Z7029 u52 52),Z3716,Z3716⟩⟩,⟨⟨Z774,Z5070,Z774,Z774⟩,⟨(R u36 Z1773 36),Z5485,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2848,(R Z6300 u80 80),Z2848,Z2848⟩,⟨Z3884,(R (R Z7393 u52 52) u77 77),Z3884,Z3884⟩⟩,⟨⟨Z982,(R Z5181 u114 114),Z982,Z982⟩,⟨(R u7 Z1992 7),Z5618,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6709 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R (R Z4790 u12 12) u76 76),Z7802,(R (R Z4790 u12 12) u76 76),(R (R Z4790 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4894 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5301 u114 114),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5805 u114 114),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3505,(R Z6884 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z422 65),Z4982,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1509 62),Z5392,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2662,(R Z6044 u80 80),Z2662,Z2662⟩,⟨Z3775,(R Z7078 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),Z5095,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1833 36),Z5511,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2911,Z6380,Z2911,Z2911⟩,⟨(R (R Z4735 u12 12) u76 76),Z7490,(R (R Z4735 u12 12) u76 76),(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨(R Z1020 u92 92),Z5203,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5639 u114 114),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6746 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,⟨(R (R Z4808 u12 12) u76 76),(R Z7827 u111 111),(R (R Z4808 u12 12) u76 76),(R (R Z4808 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4917,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1280 121),Z5323,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2409 63),Z5829,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3585,(R Z6903 u75 75),Z3585,Z3585⟩⟩,⟨⟨(R Z489 u76 76),Z5018,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1623 28),Z5413,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6124,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3824,(R Z7168 u52 52),Z3824,Z3824⟩⟩,⟨⟨Z904,Z5122,Z904,Z904⟩,⟨(R (R Z1919 u69 69) u103 103),Z5554,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),(R Z6484 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4753 u12 12) u76 76),Z7557,(R (R Z4753 u12 12) u76 76),(R (R Z4753 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5226,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2136,Z5725,Z2136,Z2136⟩,⟨Z3319,(R (R Z6791 u52 52) u80 80),Z3319,Z3319⟩,(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4938,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,Z5345,Z1341,Z1341⟩,⟨(R u57 Z2509 57),(R Z5855 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,Z6946,Z3658,Z3658⟩⟩,⟨⟨Z653,(R Z5045 u114 114),Z653,Z653⟩,⟨(R u65 Z1704 65),Z5464,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),(R (R Z6224 u75 75) u111 111),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3861,(R (R Z7284 u75 75) u111 111),Z3861,Z3861⟩⟩,⟨⟨Z947,Z5158,Z947,Z947⟩,⟨Z1954,Z5599,Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z6628,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4771 u12 12) u76 76),(R Z7632 u52 52),(R (R Z4771 u12 12) u76 76),(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨Z1106,Z5244,Z1106,Z1106⟩,⟨(R Z2188 u110 110),Z5756,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3375,Z6812,Z3375,Z3375⟩,(R (R Z4856 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4879 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1193,Z5283,Z1193,Z1193⟩,⟨(R u36 Z2247 36),(R Z5790 u114 114),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3446,(R Z6866 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z338 7),Z4964,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5378,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2642,Z6008,Z2642,Z2642⟩,⟨Z3733,(R Z7045 u75 75),Z3733,Z3733⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z5075,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5490,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z6328 u80 80),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨(R (R Z3993 u12 12) u76 76),(R Z7418 u80 80),(R (R Z3993 u12 12) u76 76),(R (R Z3993 u12 12) u76 76)⟩⟩,⟨⟨Z999,Z5187,Z999,Z999⟩,⟨(R u7 Z1997 7),Z5622,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),(R Z6715 u77 77),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4794 u12 12) u76 76),(R Z7810 u52 52),(R (R Z4794 u12 12) u76 76),(R (R Z4794 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4899 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1239 57),Z5307,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5812,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3524,Z6888,Z3524,Z3524⟩⟩,⟨⟨(R Z462 u12 12),Z4986,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 Z1516 62),(R Z5397 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2697,Z6057,Z2697,Z2697⟩,⟨Z3782,Z7145,Z3782,Z3782⟩⟩,⟨⟨Z864,Z5102,Z864,Z864⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5515 u114 114),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2920,Z6404,Z2920,Z2920⟩,⟨(R (R Z4740 u12 12) u76 76),(R Z7499 u52 52),(R (R Z4740 u12 12) u76 76),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨Z1025,Z5208,Z1025,Z1025⟩,⟨(R u57 Z2089 57),Z5644,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6751 u75 75),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨(R (R Z4813 u12 12) u76 76),(R Z7832 u52 52),(R (R Z4813 u12 12) u76 76),(R (R Z4813 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4922,Z141,Z141⟩,⟨(R u28 Z1290 28),Z5329,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2459,(R Z5838 u114 114),Z2459,Z2459⟩,⟨Z3593,(R Z6912 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z5029,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u1 Z1666 1),Z5432,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2748,(R Z6164 u52 52),Z2748,Z2748⟩,⟨Z3829,(R Z7207 u75 75),Z3829,Z3829⟩⟩,⟨⟨(R Z913 u114 114),Z5138,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5563,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2951 121),Z6502,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4758 u12 12) u76 76),(R Z7586 u52 52),(R (R Z4758 u12 12) u76 76),(R (R Z4758 u12 12) u76 76)⟩⟩,⟨⟨Z1077,Z5230,Z1077,Z1077⟩,⟨(R Z2159 u46 46),(R Z5732 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3326,Z6798,Z3326,Z3326⟩,(R (R (R Z4832 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨Z269,Z4943,Z269,Z269⟩,⟨(R u28 Z1351 28),Z5349,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u121 Z2547 121),Z5864,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z6957 u52 52),Z3670,Z3670⟩⟩,⟨⟨Z658,Z5054,Z658,Z658⟩,⟨(R u36 Z1724 36),Z5469,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2826,(R Z6240 u77 77),Z2826,Z2826⟩,⟨Z3868,(R (R Z7294 u77 77) u80 80),Z3868,Z3868⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5162,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1966,Z5604,Z1966,Z1966⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6652,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4776 u12 12) u76 76),(R Z7671 u52 52),(R (R Z4776 u12 12) u76 76),(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨Z1115,(R Z5262 u114 114),Z1115,Z1115⟩,⟨Z2210,Z5761,Z2210,Z2210⟩,⟨Z3384,(R Z6816 u52 52),Z3384,Z3384⟩,(R (R Z4861 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4884 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1203,Z5289,Z1203,Z1203⟩,⟨Z2254,Z5794,Z2254,Z2254⟩,⟨Z3470,(R Z6872 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z342 7),Z4971,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5383,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2646,(R Z6022 u52 52),Z2646,Z2646⟩,⟨Z3739,(R Z7061 u77 77),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z817 1),Z5080,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1819 36),(R Z5495 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2878,(R (R Z6342 u52 52) u80 80),Z2878,Z2878⟩,⟨(R (R Z4035 u12 12) u76 76),(R (R Z7466 u52 52) u80 80),(R (R Z4035 u12 12) u76 76),(R (R Z4035 u12 12) u76 76)⟩⟩,⟨⟨Z1006,Z5194,Z1006,Z1006⟩,⟨Z2044,Z5628,Z2044,Z2044⟩,⟨(R u121 Z3058 121),Z6723,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R (R Z4799 u12 12) u76 76),Z7814,(R (R Z4799 u12 12) u76 76),(R (R Z4799 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4906,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1265 121),Z5314,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5819,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z6894,Z3545,Z3545⟩⟩,⟨⟨Z473,(R Z5006 u114 114),Z473,Z473⟩,⟨(R u95 Z1580 95),Z5401,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6092 u111 111),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3787,(R Z7149 u111 111),Z3787,Z3787⟩⟩,⟨⟨Z882,(R Z5109 u114 114),Z882,Z882⟩,⟨Z1893,Z5519,Z1893,Z1893⟩,⟨(R Z2928 u128 128),Z6432,(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R (R Z4744 u12 12) u76 76),(R Z7519 u111 111),(R (R Z4744 u12 12) u76 76),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨Z1044,Z5215,Z1044,Z1044⟩,⟨(R u121 Z2117 121),Z5709,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R (R Z6762 u52 52) u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4818 u12 12) u76 76),(R Z7844 u52 52),(R (R Z4818 u12 12) u76 76),(R (R Z4818 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z4929,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u28 Z1302 28),(R Z5334 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5843,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3615,(R Z6932 u80 80),Z3615,Z3615⟩⟩,⟨⟨Z605,Z5033,Z605,Z605⟩,⟨(R u65 Z1689 65),(R Z5437 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2766,(R Z6180 u75 75),Z2766,Z2766⟩,⟨Z3835,(R Z7222 u75 75),Z3835,Z3835⟩⟩,⟨⟨Z917,Z5144,Z917,Z917⟩,⟨Z1931,(R Z5575 u114 114),Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R Z6524 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4762 u12 12) u76 76) u114 114),Z7608,(R (R (R Z4762 u12 12) u76 76) u114 114),(R (R (R Z4762 u12 12) u76 76) u114 114)⟩⟩,⟨⟨Z1082,Z5236,Z1082,Z1082⟩,⟨Z2164,(R Z5741 u114 114),Z2164,Z2164⟩,⟨Z3337,Z6802,Z3337,Z3337⟩,(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,Z4947,Z293,Z293⟩,⟨(R u28 Z1395 28),Z5365,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2556 u114 114),(R Z5890 u77 77),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3677,(R Z6969 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R Z677 u46 46),Z5060,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1756,(R Z5475 u114 114),Z1756,Z1756⟩,⟨(R u63 Z2833 63),(R Z6264 u77 77),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3876,(R (R Z7317 u77 77) u111 111),Z3876,Z3876⟩⟩,⟨⟨Z970,Z5169,Z970,Z970⟩,⟨(R Z1974 u110 110),Z5609,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6684 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4780 u12 12) u76 76),(R Z7687 u52 52),(R (R Z4780 u12 12) u76 76),(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨(R Z1124 u94 94),Z5268,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2217,Z5766,Z2217,Z2217⟩,⟨Z3390,Z6828,Z3390,Z3390⟩,(R (R Z4865 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4871 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1135 7),Z5273,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2239 u75 75),(R Z5776 u114 114),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3425,Z6858,Z3425,Z3425⟩⟩,⟨⟨(R Z298 u69 69),Z4953,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1403 28),Z5370,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2613,(R Z5972 u80 80),Z2613,Z2613⟩,⟨Z3712,Z7017,Z3712,Z3712⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5067 u114 114),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5482 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u63 Z2840 63),(R (R Z6288 u52 52) u77 77),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3881,(R (R Z7381 u52 52) u77 77),Z3881,Z3881⟩⟩,⟨⟨Z976,Z5176,Z976,Z976⟩,⟨(R u7 Z1986 7),Z5614,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),(R (R Z6704 u52 52) u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4786 u12 12) u76 76),Z7799,(R (R Z4786 u12 12) u76 76),(R (R Z4786 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4890 u12 12) u76 76) u114 114),Z35,Z35⟩,⟨Z1226,Z5296,Z1226,Z1226⟩,⟨Z2274,(R Z5802 u114 114),Z2274,Z2274⟩,⟨Z3500,Z6880,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z398 1),Z4977,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1498 u77 77) u94 94),Z5388,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2659,(R Z6036 u75 75),Z2659,Z2659⟩,⟨Z3760,(R Z7075 u80 80),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z847 65),Z5092,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1827 36),Z5504,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6360,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4221,(R (R Z7483 u80 80) u111 111),Z4221,Z4221⟩⟩,⟨⟨(R Z1017 u92 92),Z5200,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5635,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6733 u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R (R Z4805 u12 12) u76 76),Z7823,(R (R Z4805 u12 12) u76 76),(R (R Z4805 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4913,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1276 121),Z5320,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,(R Z5825 u114 114),Z2402,Z2402⟩,⟨Z3570,(R Z6899 u52 52),Z3570,Z3570⟩⟩,⟨⟨Z486,(R Z5015 u114 114),Z486,Z486⟩,⟨Z1606,Z5409,Z1606,Z1606⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6112 u80 80),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3806,Z7158,Z3806,Z3806⟩⟩,⟨⟨Z895,Z5118,Z895,Z895⟩,⟨Z1903,Z5544,Z1903,Z1903⟩,⟨(R u57 Z2941 57),Z6464,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4749 u12 12) u76 76),Z7547,(R (R Z4749 u12 12) u76 76),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨Z1067,Z5222,Z1067,Z1067⟩,⟨(R u121 Z2126 121),(R Z5719 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6779 u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨(R (R Z4823 u12 12) u76 76),(R Z7850 u111 111),(R (R Z4823 u12 12) u76 76),(R (R Z4823 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4934,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5342,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128),Z5850,(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128)⟩,⟨Z3653,(R Z6942 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R Z621 u15 15),Z5040,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1700 65),(R Z5458 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2806 126),(R Z6208 u75 75),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3858,(R (R Z7270 u52 52) u75 75),Z3858,Z3858⟩⟩,⟨⟨Z942,Z5154,Z942,Z942⟩,⟨(R (R Z1950 u46 46) u54 54),Z5582,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6614,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4768 u12 12) u76 76),(R Z7625 u52 52),(R (R Z4768 u12 12) u76 76),(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨(R Z1102 u54 54),(R Z5241 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2185 u110 110),Z5750,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3357,Z6807,Z3357,Z3357⟩,(R (R (R Z4853 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4876 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1148 7),Z5278,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z5783,Z2243,Z2243⟩,⟨Z3441,Z6862,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z335 7),(R Z4960 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1412 28),Z5375,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2637 u52 52),Z5988,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3718,(R Z7031 u111 111),Z3718,Z3718⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z5071,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1791,Z5486,Z1791,Z1791⟩,⟨Z2852,(R Z6304 u80 80),Z2852,Z2852⟩,⟨Z3885,(R (R Z7396 u77 77) u111 111),Z3885,Z3885⟩⟩,⟨⟨(R u28 Z984 28),Z5183,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1993 7),(R Z5619 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6712 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R (R Z4791 u12 12) u76 76),(R Z7806 u52 52),(R (R Z4791 u12 12) u76 76),(R (R Z4791 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4895 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1233 u72 72) u87 87),Z5303,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R Z2291 u76 76),Z5807,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3517,(R Z6885 u77 77),Z3517,Z3517⟩⟩,⟨⟨Z440,Z4983,Z440,Z440⟩,⟨(R u62 Z1510 62),Z5393,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2663,Z6048,Z2663,Z2663⟩,⟨Z3776,(R (R Z7079 u80 80) u111 111),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),(R Z5096 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1836 36),Z5512,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2914,(R Z6392 u111 111),Z2914,Z2914⟩,⟨(R (R Z4736 u12 12) u76 76),Z7493,(R (R Z4736 u12 12) u76 76),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨(R Z1021 u92 92),Z5204,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5640 u114 114),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z6748 u75 75) u77 77),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,⟨(R (R Z4809 u12 12) u76 76),(R Z7828 u52 52),(R (R Z4809 u12 12) u76 76),(R (R Z4809 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4918,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1282,Z5324,Z1282,Z1282⟩,⟨(R u63 Z2413 63),Z5830,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3586,(R Z6909 u75 75),Z3586,Z3586⟩⟩,⟨⟨(R Z490 u76 76),Z5019,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5415,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6148,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3826,(R (R Z7174 u75 75) u77 77),Z3826,Z3826⟩⟩,⟨⟨Z907,Z5123,Z907,Z907⟩,⟨(R (R Z1920 u69 69) u103 103),Z5557,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6488 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z4754 u12 12) u76 76),(R Z7558 u111 111),(R (R Z4754 u12 12) u76 76),(R (R Z4754 u12 12) u76 76)⟩⟩,⟨⟨(R Z1074 u69 69),Z5227,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2145,(R Z5726 u114 114),Z2145,Z2145⟩,⟨Z3320,Z6793,Z3320,Z3320⟩,(R (R Z4829 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z4939,Z247,Z247⟩,⟨(R u28 Z1344 28),(R Z5346 u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u57 Z2512 57),(R Z5857 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,Z6947,Z3661,Z3661⟩⟩,⟨⟨Z654,Z5047,Z654,Z654⟩,⟨Z1706,Z5466,Z1706,Z1706⟩,⟨(R u126 Z2818 126),(R (R Z6228 u52 52) u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3862,(R (R Z7285 u52 52) u75 75),Z3862,Z3862⟩⟩,⟨⟨Z952,(R Z5159 u114 114),Z952,Z952⟩,⟨Z1957,Z5600,Z1957,Z1957⟩,⟨(R u121 Z2964 121),Z6636,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4773 u12 12) u76 76),Z7662,(R (R Z4773 u12 12) u76 76),(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨Z1108,Z5245,Z1108,Z1108⟩,⟨Z2189,Z5757,Z2189,Z2189⟩,⟨Z3376,Z6813,Z3376,Z3376⟩,(R (R Z4857 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4880 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1195,(R Z5286 u114 114),Z1195,Z1195⟩,⟨Z2248,Z5791,Z2248,Z2248⟩,⟨Z3449,(R Z6867 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z339 7),Z4966,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,Z5379,Z1447,Z1447⟩,⟨Z2643,Z6012,Z2643,Z2643⟩,⟨Z3735,(R Z7047 u75 75),Z3735,Z3735⟩⟩,⟨⟨(R Z784 u12 12),Z5077,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5491,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z6332 u80 80),(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨(R (R Z3995 u12 12) u76 76),(R Z7463 u80 80),(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨Z1000,Z5188,Z1000,Z1000⟩,⟨Z2030,Z5623,Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R Z6716 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4795 u12 12) u76 76),Z7811,(R (R Z4795 u12 12) u76 76),(R (R Z4795 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4901 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1242 57),Z5308,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z5814,Z2295,Z2295⟩,⟨Z3527,Z6889,Z3527,Z3527⟩⟩,⟨⟨(R Z464 u12 12),Z4987,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u62 Z1518 62),Z5398,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2699,Z6060,Z2699,Z2699⟩,⟨Z3783,Z7146,Z3783,Z3783⟩⟩,⟨⟨Z875,Z5105,Z875,Z875⟩,⟨(R (R u36 Z1844 36) u52 52),Z5516,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2923,Z6408,Z2923,Z2923⟩,⟨(R (R Z4741 u12 12) u76 76),(R Z7509 u111 111),(R (R Z4741 u12 12) u76 76),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨Z1027,Z5209,Z1027,Z1027⟩,⟨(R u57 Z2095 57),Z5645,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6756 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R (R Z4815 u12 12) u76 76),Z7833,(R (R Z4815 u12 12) u76 76),(R (R Z4815 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4923,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u28 Z1291 28),Z5330,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2461,(R Z5839 u114 114),Z2461,Z2461⟩,⟨Z3594,(R (R Z6915 u52 52) u75 75),Z3594,Z3594⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5030 u114 114),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u1 Z1672 1),Z5433,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2752,Z6168,Z2752,Z2752⟩,⟨Z3830,(R (R Z7212 u75 75) u111 111),Z3830,Z3830⟩⟩,⟨⟨(R Z914 u114 114),Z5140,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1924,Z5568,Z1924,Z1924⟩,⟨(R u121 Z2952 121),Z6508,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4759 u12 12) u76 76),Z7605,(R (R Z4759 u12 12) u76 76),(R (R Z4759 u12 12) u76 76)⟩⟩,⟨⟨Z1078,Z5231,Z1078,Z1078⟩,⟨Z2160,Z5736,Z2160,Z2160⟩,⟨Z3331,Z6799,Z3331,Z3331⟩,(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,Z4944,Z270,Z270⟩,⟨(R u95 Z1378 95),Z5350,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u121 Z2548 121),Z5866,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,Z6963,Z3672,Z3672⟩⟩,⟨⟨Z663,Z5057,Z663,Z663⟩,⟨(R u36 Z1726 36),Z5470,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2827 63),(R Z6244 u77 77),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3873,(R (R Z7303 u77 77) u80 80),Z3873,Z3873⟩⟩,⟨⟨(R Z967 u67 67),Z5163,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1969,Z5605,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6661 u111 111),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4777 u12 12) u76 76),Z7678,(R (R Z4777 u12 12) u76 76),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨Z1118,Z5263,Z1118,Z1118⟩,⟨Z2212,(R Z5762 u114 114),Z2212,Z2212⟩,⟨Z3385,Z6817,Z3385,Z3385⟩,(R (R (R Z4862 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4885 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1205,Z5290,Z1205,Z1205⟩,⟨(R u36 Z2256 36),Z5797,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3471,Z6874,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z343 7),Z4972,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5384 u114 114),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2647,(R Z6024 u52 52),Z2647,Z2647⟩,⟨Z3756,(R Z7064 u77 77),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z823 1),Z5081,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1820 36),(R Z5496 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2888,(R (R Z6344 u52 52) u80 80),Z2888,Z2888⟩,⟨Z4121,(R Z7467 u80 80),Z4121,Z4121⟩⟩,⟨⟨Z1008,Z5195,Z1008,Z1008⟩,⟨(R u36 Z2047 36),Z5630,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3059 121),Z6725,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4800 u12 12) u76 76),(R (R Z7815 u52 52) u111 111),(R (R Z4800 u12 12) u76 76),(R (R Z4800 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4907,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1268 121),Z5316,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5820,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,Z6895,Z3546,Z3546⟩⟩,⟨⟨Z476,Z5008,Z476,Z476⟩,⟨(R u95 (R u79 Z1582 79) 95),(R Z5403 u114 114),(R u95 (R u79 Z1582 79) 95),(R u95 (R u79 Z1582 79) 95)⟩,⟨(R Z2714 u114 114),(R Z6093 u52 52),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3789,(R Z7150 u52 52),Z3789,Z3789⟩⟩,⟨⟨Z884,Z5111,Z884,Z884⟩,⟨Z1894,Z5534,Z1894,Z1894⟩,⟨(R Z2930 u128 128),(R Z6440 u111 111),(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨(R (R (R Z4745 u12 12) u76 76) u114 114),Z7539,(R (R (R Z4745 u12 12) u76 76) u114 114),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩⟩,⟨⟨Z1046,(R Z5216 u114 114),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z5710,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z6764 u77 77) u80 80),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨(R (R Z4819 u12 12) u76 76),Z7845,(R (R Z4819 u12 12) u76 76),(R (R Z4819 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4930,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1305,Z5335,Z1305,Z1305⟩,⟨(R (R Z2477 u46 46) u64 64),Z5844,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3619,(R Z6933 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z606,Z5034,Z606,Z606⟩,⟨(R u65 Z1692 65),Z5438,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2767,(R Z6184 u75 75),Z2767,Z2767⟩,⟨Z3837,(R Z7226 u75 75),Z3837,Z3837⟩⟩,⟨⟨Z926,Z5145,Z926,Z926⟩,⟨Z1937,Z5577,Z1937,Z1937⟩,⟨(R u121 Z2956 121),(R Z6528 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4763 u12 12) u76 76),Z7613,(R (R Z4763 u12 12) u76 76),(R (R Z4763 u12 12) u76 76)⟩⟩,⟨⟨Z1087,Z5237,Z1087,Z1087⟩,⟨Z2166,Z5743,Z2166,Z2166⟩,⟨Z3341,(R Z6803 u111 111),Z3341,Z3341⟩,(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4948,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1396 28),Z5366,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2581 u52 52) u54 54),Z5956,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3696,Z6974,Z3696,Z3696⟩⟩,⟨⟨(R Z678 u46 46),Z5063,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5476,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u63 Z2834 63),(R Z6268 u77 77),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3877,(R Z7324 u77 77),Z3877,Z3877⟩⟩,⟨⟨Z971,Z5170,Z971,Z971⟩,⟨(R Z1975 u110 110),Z5610,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6688,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R (R Z4781 u12 12) u76 76),(R Z7724 u111 111),(R (R Z4781 u12 12) u76 76),(R (R Z4781 u12 12) u76 76)⟩⟩,⟨⟨(R Z1126 u94 94),Z5269,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2223,(R Z5768 u114 114),Z2223,Z2223⟩,⟨Z3413,Z6831,Z3413,Z3413⟩,(R (R Z4866 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4872 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),Z5274,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2240 u75 75) u111 111),(R Z5777 u114 114),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨Z3427,Z6859,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z303 7),Z4955,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u28 Z1405 28),Z5371,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2632,Z5976,Z2632,Z2632⟩,⟨Z3713,(R Z7020 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5068,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1765,Z5483,Z1765,Z1765⟩,⟨(R u63 Z2842 63),(R Z6292 u77 77),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3882,(R Z7387 u77 77),Z3882,Z3882⟩⟩,⟨⟨(R u28 Z978 28),(R Z5178 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1987 7),Z5615,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),(R Z6706 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4788 u12 12) u76 76),(R Z7800 u111 111),(R (R Z4788 u12 12) u76 76),(R (R Z4788 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1229 u72 72) u87 87),(R Z5299 u114 114),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2280,(R Z5803 u114 114),Z2280,Z2280⟩,⟨Z3501,(R (R Z6881 u52 52) u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z404 1),Z4980,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 Z1504 62),Z5390,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2660,(R Z6040 u77 77),Z2660,Z2660⟩,⟨Z3762,(R Z7076 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),Z5093,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1829 36),Z5506,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2905,Z6372,Z2905,Z2905⟩,⟨(R (R Z4733 u12 12) u76 76),(R (R Z7484 u52 52) u80 80),(R (R Z4733 u12 12) u76 76),(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨(R Z1018 u92 92),Z5201,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5636,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z3105,Z6742,Z3105,Z3105⟩,⟨(R (R Z4806 u12 12) u76 76),(R Z7824 u111 111),(R (R Z4806 u12 12) u76 76),(R (R Z4806 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4914,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1277 121),(R Z5321 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2404 63),(R Z5826 u114 114),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3581,Z6900,Z3581,Z3581⟩⟩,⟨⟨(R Z487 u76 76),Z5016,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1617 28),Z5410,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2719,Z6116,Z2719,Z2719⟩,⟨Z3808,(R Z7164 u111 111),Z3808,Z3808⟩⟩,⟨⟨Z901,Z5119,Z901,Z901⟩,⟨Z1905,Z5548,Z1905,Z1905⟩,⟨(R u57 Z2945 57),Z6468,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4751 u12 12) u76 76),Z7548,(R (R Z4751 u12 12) u76 76),(R (R Z4751 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5224,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2128 121),Z5721,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6780 u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨(R (R Z4824 u12 12) u76 76),(R Z7851 u52 52),(R (R Z4824 u12 12) u76 76),(R (R Z4824 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4935,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1339 u94 94),Z5343,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z5853 u114 114),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3654,(R (R Z6943 u80 80) u111 111),Z3654,Z3654⟩⟩,⟨⟨(R Z623 u15 15),(R Z5043 u114 114),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u65 Z1701 65),Z5459,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2807 126),(R Z6212 u75 75),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3859,(R Z7273 u75 75),Z3859,Z3859⟩⟩,⟨⟨Z943,Z5155,Z943,Z943⟩,⟨Z1951,Z5584,Z1951,Z1951⟩,⟨(R u121 Z2961 121),(R Z6622 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4769 u12 12) u76 76),(R Z7627 u111 111),(R (R Z4769 u12 12) u76 76),(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨Z1103,Z5242,Z1103,Z1103⟩,⟨Z2186,Z5754,Z2186,Z2186⟩,⟨Z3372,Z6810,Z3372,Z3372⟩,(R (R Z4854 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,Z5280,Z1182,Z1182⟩,⟨(R u36 Z2244 36),Z5784,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3443,Z6864,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z336 7),Z4962,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5376 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2638 u52 52),Z6000,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3719,(R Z7032 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5073,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1805,(R Z5488 u114 114),Z1805,Z1805⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z6308 u80 80),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨(R (R Z3989 u12 12) u76 76),(R Z7398 u80 80),(R (R Z3989 u12 12) u76 76),(R (R Z3989 u12 12) u76 76)⟩⟩,⟨⟨(R u28 Z987 28),Z5184,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1995 7),Z5620,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z6713,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4792 u12 12) u76 76),Z7808,(R (R Z4792 u12 12) u76 76),(R (R Z4792 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4896 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1234 u72 72),Z5304,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5809,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3519,(R Z6886 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z459,Z4984,Z459,Z459⟩,⟨(R u62 Z1513 62),Z5394,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2664,Z6052,Z2664,Z2664⟩,⟨Z3778,(R (R Z7080 u52 52) u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z856 65),Z5097,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5513,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2916,(R Z6396 u52 52),Z2916,Z2916⟩,⟨(R (R Z4737 u12 12) u76 76),Z7496,(R (R Z4737 u12 12) u76 76),(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨(R Z1022 u92 92),Z5205,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2083,(R Z5641 u114 114),Z2083,Z2083⟩,⟨(R Z3121 u92 92),(R (R Z6749 u75 75) u80 80),(R Z3121 u92 92),(R Z3121 u92 92)⟩,⟨(R (R Z4810 u12 12) u76 76),Z7829,(R (R Z4810 u12 12) u76 76),(R (R Z4810 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1288,Z5325,Z1288,Z1288⟩,⟨(R Z2423 u15 15),Z5832,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3589,(R Z6910 u75 75),Z3589,Z3589⟩⟩,⟨⟨Z491,Z5025,Z491,Z491⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5418,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6160 u111 111),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3827,(R (R Z7176 u75 75) u77 77),Z3827,Z3827⟩⟩,⟨⟨Z911,Z5124,Z911,Z911⟩,⟨(R (R Z1921 u69 69) u103 103),Z5561,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2949 121),Z6489,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4755 u12 12) u76 76),(R Z7576 u52 52),(R (R Z4755 u12 12) u76 76),(R (R Z4755 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5228,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2151,Z5728,Z2151,Z2151⟩,⟨Z3322,Z6794,Z3322,Z3322⟩,(R (R Z4830 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,Z4941,Z267,Z267⟩,⟨(R u28 Z1349 28),Z5347,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u57 Z2518 57),(R Z5858 u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z6951,Z3663,Z3663⟩⟩,⟨⟨Z655,Z5051,Z655,Z655⟩,⟨Z1712,(R Z5467 u114 114),Z1712,Z1712⟩,⟨(R Z2821 u114 114),(R Z6232 u75 75),(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨Z3863,(R (R Z7288 u52 52) u75 75),Z3863,Z3863⟩⟩,⟨⟨Z958,Z5160,Z958,Z958⟩,⟨Z1962,Z5601,Z1962,Z1962⟩,⟨Z2965,(R Z6644 u111 111),Z2965,Z2965⟩,⟨(R (R Z4774 u12 12) u76 76),Z7663,(R (R Z4774 u12 12) u76 76),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨Z1109,Z5259,Z1109,Z1109⟩,⟨Z2196,Z5758,Z2196,Z2196⟩,⟨Z3378,Z6814,Z3378,Z3378⟩,(R (R Z4859 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4881 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1197,Z5287,Z1197,Z1197⟩,⟨(R u36 Z2250 36),Z5792,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3458,Z6868,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z340 7),Z4968,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1455,Z5380,Z1455,Z1455⟩,⟨Z2644,Z6016,Z2644,Z2644⟩,⟨Z3737,(R (R Z7050 u75 75) u111 111),Z3737,Z3737⟩⟩,⟨⟨Z811,Z5078,Z811,Z811⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5492,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z6340 u80 80) u111 111),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨(R (R Z3997 u12 12) u76 76),(R Z7464 u80 80),(R (R Z3997 u12 12) u76 76),(R (R Z3997 u12 12) u76 76)⟩⟩,⟨⟨Z1002,Z5190,Z1002,Z1002⟩,⟨(R u36 Z2041 36),Z5625,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3047 121),Z6717,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4796 u12 12) u76 76),(R Z7812 u111 111),(R (R Z4796 u12 12) u76 76),(R (R Z4796 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4904,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1248 57),Z5310,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z5817 u114 114),Z2310,Z2310⟩,⟨Z3531,Z6890,Z3531,Z3531⟩⟩,⟨⟨(R Z466 u12 12),Z4988,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u62 Z1519 62),Z5399,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2701,Z6076,Z2701,Z2701⟩,⟨Z3784,Z7147,Z3784,Z3784⟩⟩,⟨⟨Z877,Z5106,Z877,Z877⟩,⟨Z1871,Z5517,Z1871,Z1871⟩,⟨(R Z2925 u128 128),Z6424,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R (R Z4742 u12 12) u76 76),Z7514,(R (R Z4742 u12 12) u76 76),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨Z1032,Z5212,Z1032,Z1032⟩,⟨(R u121 Z2112 121),Z5648,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6757 u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R (R Z4816 u12 12) u76 76),(R (R Z7840 u52 52) u111 111),(R (R Z4816 u12 12) u76 76),(R (R Z4816 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4924,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z1299 28),Z5332,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2463,(R Z5840 u114 114),Z2463,Z2463⟩,⟨Z3596,(R Z6919 u77 77),Z3596,Z3596⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5031,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u1 Z1677 1),Z5434,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2755,(R (R Z6172 u75 75) u77 77),Z2755,Z2755⟩,⟨Z3831,(R Z7215 u75 75),Z3831,Z3831⟩⟩,⟨⟨(R Z915 u114 114),Z5141,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1925,Z5569,Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z6512,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4760 u12 12) u76 76),Z7606,(R (R Z4760 u12 12) u76 76),(R (R Z4760 u12 12) u76 76)⟩⟩,⟨⟨Z1079,Z5232,Z1079,Z1079⟩,⟨(R Z2161 u46 46),(R Z5738 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3333,Z6800,Z3333,Z3333⟩,(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z4945,Z290,Z290⟩,⟨(R u95 Z1385 95),Z5363,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u121 Z2550 121),Z5869,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3674,Z6964,Z3674,Z3674⟩⟩,⟨⟨Z664,Z5058,Z664,Z664⟩,⟨Z1729,Z5471,Z1729,Z1729⟩,⟨(R u63 Z2830 63),(R Z6248 u77 77),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3874,(R (R (R Z7304 u77 77) u80 80) u111 111),Z3874,Z3874⟩⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5165,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R Z1971 u110 110),Z5606,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6664 u111 111),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R (R Z4778 u12 12) u76 76) u114 114),(R Z7683 u52 52),(R (R (R Z4778 u12 12) u76 76) u114 114),(R (R (R Z4778 u12 12) u76 76) u114 114)⟩⟩,⟨⟨Z1121,Z5264,Z1121,Z1121⟩,⟨Z2213,Z5764,Z2213,Z2213⟩,⟨Z3386,Z6821,Z3386,Z3386⟩,(R (R Z4863 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4886 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1219,Z5293,Z1219,Z1219⟩,⟨(R u36 Z2259 36),Z5798,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3475,(R Z6875 u111 111),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z344 7),(R Z4973 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5385,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2649,Z6028,Z2649,Z2649⟩,⟨Z3757,(R (R Z7065 u77 77) u111 111),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z840 65),Z5084,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1822 36),Z5499,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6348 u80 80),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z4123,(R Z7469 u80 80),Z4123,Z4123⟩⟩,⟨⟨Z1009,Z5197,Z1009,Z1009⟩,⟨(R u36 Z2048 36),(R Z5632 u114 114),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z3060 121),Z6726,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R (R Z4802 u12 12) u76 76),(R Z7816 u111 111),(R (R Z4802 u12 12) u76 76),(R (R Z4802 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4908,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1270 121),Z5317,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2342 u110 110) u111 111),Z5821,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3564,Z6896,Z3564,Z3564⟩⟩,⟨⟨Z483,Z5010,Z483,Z483⟩,⟨(R u95 (R u79 Z1585 79) 95),(R Z5404 u114 114),(R u95 (R u79 Z1585 79) 95),(R u95 (R u79 Z1585 79) 95)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6100,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3801,Z7152,Z3801,Z3801⟩⟩,⟨⟨Z885,Z5112,Z885,Z885⟩,⟨Z1895,Z5535,Z1895,Z1895⟩,⟨(R u57 Z2936 57),(R Z6444 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z4746 u12 12) u76 76),Z7541,(R (R Z4746 u12 12) u76 76),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨Z1047,Z5217,Z1047,Z1047⟩,⟨(R u121 Z2121 121),Z5712,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 Z3228 63),(R Z6765 u77 77),(R u63 Z3228 63),(R u63 Z3228 63)⟩,⟨(R (R (R Z4820 u12 12) u76 76) u114 114),(R (R Z7846 u52 52) u111 111),(R (R (R Z4820 u12 12) u76 76) u114 114),(R (R (R Z4820 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R Z4931 u114 114),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨Z1313,Z5336,Z1313,Z1313⟩,⟨(R (R Z2480 u46 46) u64 64),Z5845,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3620,(R Z6939 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z609,(R Z5036 u114 114),Z609,Z609⟩,⟨(R u65 Z1694 65),Z5439,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2770,(R Z6188 u75 75),Z2770,Z2770⟩,⟨Z3839,(R Z7265 u75 75),Z3839,Z3839⟩⟩,⟨⟨Z938,Z5150,Z938,Z938⟩,⟨(R (R Z1945 u46 46) u54 54),Z5578,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6532,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4764 u12 12) u76 76),(R Z7615 u111 111),(R (R Z4764 u12 12) u76 76),(R (R Z4764 u12 12) u76 76)⟩⟩,⟨⟨(R Z1098 u54 54),Z5238,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2171,Z5745,Z2171,Z2171⟩,⟨Z3351,(R Z6804 u52 52),Z3351,Z3351⟩,(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4949,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1398 28),(R Z5367 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2582 u52 52) u54 54),Z5957,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3707,Z6977,Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z699 u77 77) u80 80) u94 94),Z5064,(R (R (R Z699 u77 77) u80 80) u94 94),(R (R (R Z699 u77 77) u80 80) u94 94)⟩,⟨(R Z1760 u100 100),Z5477,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2836 63),(R Z6272 u77 77),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3878,(R Z7326 u77 77),Z3878,Z3878⟩⟩,⟨⟨(R u28 Z972 28),Z5173,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1976 u110 110),(R Z5611 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3018,(R Z6690 u111 111),Z3018,Z3018⟩,⟨(R (R Z4782 u12 12) u76 76),(R Z7728 u52 52),(R (R Z4782 u12 12) u76 76),(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨(R Z1127 u94 94),Z5270,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2236 u111 111),Z5770,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3415,(R Z6837 u52 52),Z3415,Z3415⟩,(R (R Z4868 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4873 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1141 7),Z5275,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2241 u75 75) u111 111),Z5779,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3428,(R Z6860 u111 111),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z305 7),Z4956,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1407 28),Z5373,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2634 u52 52),Z5980,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3715,(R Z7028 u111 111),Z3715,Z3715⟩⟩,⟨⟨Z773,Z5069,Z773,Z773⟩,⟨(R u36 Z1768 36),Z5484,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u63 Z2843 63),(R Z6296 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3883,(R (R Z7392 u77 77) u111 111),Z3883,Z3883⟩⟩,⟨⟨(R u28 Z981 28),(R Z5179 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1990 7),Z5617,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6708 u111 111),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R (R Z4789 u12 12) u76 76),(R Z7801 u52 52),(R (R Z4789 u12 12) u76 76),(R (R Z4789 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5300 u114 114),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R Z2289 u100 100),(R Z5804 u114 114),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3503,(R Z6883 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z421 65),Z4981,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1507 62),(R Z5391 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2661,(R Z6041 u80 80),Z2661,Z2661⟩,⟨Z3763,(R Z7077 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),Z5094,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1831 36),Z5510,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2908,Z6376,Z2908,Z2908⟩,⟨(R (R Z4734 u12 12) u76 76),(R (R Z7487 u80 80) u111 111),(R (R Z4734 u12 12) u76 76),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨Z1019,(R Z5202 u114 114),Z1019,Z1019⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5638 u114 114),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R Z3118 u128 128),(R Z6745 u111 111),(R Z3118 u128 128),(R Z3118 u128 128)⟩,⟨(R (R (R Z4807 u12 12) u76 76) u114 114),(R Z7825 u52 52),(R (R (R Z4807 u12 12) u76 76) u114 114),(R (R (R Z4807 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4915 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1279 121),Z5322,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2407 63),Z5828,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3583,(R (R Z6902 u75 75) u80 80),Z3583,Z3583⟩⟩,⟨⟨(R Z488 u76 76),Z5017,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1618 28),Z5412,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2735,Z6120,Z2735,Z2735⟩,⟨Z3823,(R Z7165 u52 52),Z3823,Z3823⟩⟩,⟨⟨Z902,Z5120,Z902,Z902⟩,⟨Z1914,Z5549,Z1914,Z1914⟩,⟨(R u57 Z2946 57),Z6472,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4752 u12 12) u76 76),(R Z7549 u111 111),(R (R Z4752 u12 12) u76 76),(R (R Z4752 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5225,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2131,Z5723,Z2131,Z2131⟩,⟨Z3318,(R Z6789 u80 80),Z3318,Z3318⟩,⟨(R (R Z4827 u12 12) u76 76),(R (R Z7852 u52 52) u111 111),(R (R Z4827 u12 12) u76 76),(R (R Z4827 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4937,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5344,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2507,(R Z5854 u114 114),Z2507,Z2507⟩,⟨Z3656,(R (R Z6944 u52 52) u80 80),Z3656,Z3656⟩⟩,⟨⟨Z652,(R Z5044 u114 114),Z652,Z652⟩,⟨(R u65 Z1703 65),Z5460,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2812 126),(R Z6216 u75 75),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3860,(R Z7278 u75 75),Z3860,Z3860⟩⟩,⟨⟨Z945,Z5157,Z945,Z945⟩,⟨Z1953,Z5598,Z1953,Z1953⟩,⟨(R u121 Z2962 121),(R Z6624 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4770 u12 12) u76 76),(R Z7628 u52 52),(R (R Z4770 u12 12) u76 76),(R (R Z4770 u12 12) u76 76)⟩⟩,⟨⟨Z1105,Z5243,Z1105,Z1105⟩,⟨(R Z2187 u110 110),(R Z5755 u114 114),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3373,Z6811,Z3373,Z3373⟩,(R (R Z4855 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4878 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1187,Z5281,Z1187,Z1187⟩,⟨Z2245,Z5786,Z2245,Z2245⟩,⟨Z3445,Z6865,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z337 7),Z4963,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1416 28),Z5377,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2640,Z6004,Z2640,Z2640⟩,⟨Z3722,(R (R Z7037 u75 75) u77 77),Z3722,Z3722⟩⟩,⟨⟨(R Z782 u15 15),Z5074,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5489,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z6324 u80 80),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨(R (R Z3991 u12 12) u76 76),(R Z7415 u80 80),(R (R Z3991 u12 12) u76 76),(R (R Z3991 u12 12) u76 76)⟩⟩,⟨⟨Z997,Z5185,Z997,Z997⟩,⟨(R u7 Z1996 7),Z5621,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R Z6714 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R (R Z4793 u12 12) u76 76) u114 114),(R Z7809 u111 111),(R (R (R Z4793 u12 12) u76 76) u114 114),(R (R (R Z4793 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4898 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,Z5305,Z1235,Z1235⟩,⟨(R (R Z2293 u76 76) u100 100),Z5811,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3522,Z6887,Z3522,Z3522⟩⟩,⟨⟨(R Z461 u12 12),(R Z4985 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 Z1515 62),Z5395,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2665,Z6056,Z2665,Z2665⟩,⟨Z3780,Z7084,Z3780,Z3780⟩⟩,⟨⟨Z859,Z5098,Z859,Z859⟩,⟨(R (R u36 Z1842 36) u52 52),Z5514,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2917,Z6400,Z2917,Z2917⟩,⟨(R (R Z4738 u12 12) u76 76),(R Z7498 u111 111),(R (R Z4738 u12 12) u76 76),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨Z1023,Z5206,Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z5643,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z6750 u75 75),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,⟨(R (R Z4811 u12 12) u76 76),(R (R Z7830 u52 52) u111 111),(R (R Z4811 u12 12) u76 76),(R (R Z4811 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4921,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z1289 28),Z5327,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2454,Z5833,Z2454,Z2454⟩,⟨Z3591,(R Z6911 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R Z492 u76 76),Z5027,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1659,Z5422,Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6162 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3828,(R (R Z7188 u75 75) u80 80),Z3828,Z3828⟩⟩,⟨⟨(R Z912 u114 114),Z5125,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1922 u69 69),Z5562,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2950 121),Z6492,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4757 u12 12) u76 76),Z7580,(R (R Z4757 u12 12) u76 76),(R (R Z4757 u12 12) u76 76)⟩⟩,⟨⟨Z1076,(R Z5229 u114 114),Z1076,Z1076⟩,⟨(R Z2157 u46 46),Z5730,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3324,Z6795,Z3324,Z3324⟩,(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,Z4942,Z268,Z268⟩,⟨(R u28 Z1350 28),Z5348,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u121 Z2544 121),(R Z5860 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3666,Z6952,Z3666,Z3666⟩⟩,⟨⟨Z657,Z5052,Z657,Z657⟩,⟨(R u36 Z1723 36),Z5468,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2825,(R (R Z6236 u77 77) u80 80),Z2825,Z2825⟩,⟨Z3866,(R (R Z7291 u75 75) u111 111),Z3866,Z3866⟩⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5161,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1963,(R Z5602 u114 114),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6648 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4775 u12 12) u76 76),(R Z7665 u52 52),(R (R Z4775 u12 12) u76 76),(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨Z1114,Z5260,Z1114,Z1114⟩,⟨Z2207,Z5759,Z2207,Z2207⟩,⟨Z3382,(R Z6815 u111 111),Z3382,Z3382⟩,(R (R Z4860 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1200,Z5288,Z1200,Z1200⟩,⟨(R u36 Z2253 36),Z5793,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3469,Z6869,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z341 7),Z4969,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1464,Z5382,Z1464,Z1464⟩,⟨Z2645,(R Z6020 u111 111),Z2645,Z2645⟩,⟨Z3738,(R Z7055 u77 77),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z814 1),Z5079,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5494 u114 114),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z6341 u52 52) u80 80),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨(R (R Z3999 u12 12) u76 76),(R (R Z7465 u80 80) u111 111),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨Z1003,Z5193,Z1003,Z1003⟩,⟨(R u36 Z2042 36),(R Z5626 u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3048 121),Z6718,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4797 u12 12) u76 76),(R Z7813 u52 52),(R (R Z4797 u12 12) u76 76),(R (R Z4797 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4905,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1254 57),Z5313,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5818,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3534,Z6893,Z3534,Z3534⟩⟩,⟨⟨Z472,Z4989,Z472,Z472⟩,⟨(R u62 Z1520 62),Z5400,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2710,Z6080,Z2710,Z2710⟩,⟨Z3786,Z7148,Z3786,Z3786⟩⟩,⟨⟨Z879,Z5108,Z879,Z879⟩,⟨Z1879,Z5518,Z1879,Z1879⟩,⟨(R Z2926 u128 128),Z6428,(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R (R Z4743 u12 12) u76 76),Z7515,(R (R Z4743 u12 12) u76 76),(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨Z1038,Z5214,Z1038,Z1038⟩,⟨(R u121 Z2115 121),Z5650,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z6759 u75 75),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨(R (R Z4817 u12 12) u76 76),(R Z7843 u111 111),(R (R Z4817 u12 12) u76 76),(R (R Z4817 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z4928,(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u28 Z1300 28),Z5333,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2472,(R Z5841 u114 114),Z2472,Z2472⟩,⟨Z3613,(R Z6928 u77 77),Z3613,Z3613⟩⟩,⟨⟨(R Z519 u15 15),Z5032,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u1 Z1678 1),Z5435,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2764,(R (R Z6176 u75 75) u80 80),Z2764,Z2764⟩,⟨Z3833,(R Z7221 u75 75),Z3833,Z3833⟩⟩,⟨⟨(R Z916 u114 114),(R Z5142 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1928,(R Z5574 u114 114),Z1928,Z1928⟩,⟨(R u121 Z2954 121),Z6516,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4761 u12 12) u76 76),Z7607,(R (R Z4761 u12 12) u76 76),(R (R Z4761 u12 12) u76 76)⟩⟩,⟨⟨Z1081,Z5233,Z1081,Z1081⟩,⟨(R Z2162 u46 46),(R Z5739 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3335,Z6801,Z3335,Z3335⟩,(R (R Z4835 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,(R Z4946 u114 114),Z292,Z292⟩,⟨(R (R Z1391 u75 75) u92 92),Z5364,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u121 Z2551 121),(R Z5886 u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,Z6966,Z3675,Z3675⟩⟩,⟨⟨(R Z675 u46 46),Z5059,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1743,Z5473,Z1743,Z1743⟩,⟨Z2832,(R Z6252 u77 77),Z2832,Z2832⟩,⟨Z3875,(R Z7307 u77 77),Z3875,Z3875⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5168,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1972 u110 110),Z5608,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6672,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4779 u12 12) u76 76),(R (R Z7685 u52 52) u111 111),(R (R Z4779 u12 12) u76 76),(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨(R Z1123 u94 94),Z5266,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2215,Z5765,Z2215,Z2215⟩,⟨Z3388,(R Z6827 u52 52),Z3388,Z3388⟩,(R (R Z4864 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4887 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1221,Z5294,Z1221,Z1221⟩,⟨Z2269,Z5799,Z2269,Z2269⟩,⟨Z3488,(R Z6876 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z389 1),Z4975,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u61 61),Z5386,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2655,Z6030,Z2655,Z2655⟩,⟨Z3758,(R Z7069 u80 80),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z843 65),Z5085,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1823 36),Z5500,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6352,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4127,(R (R Z7472 u52 52) u80 80),Z4127,Z4127⟩⟩,⟨⟨Z1012,Z5198,Z1012,Z1012⟩,⟨Z2054,Z5633,Z2054,Z2054⟩,⟨(R Z3069 u127 127),(R Z6729 u52 52),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R (R Z4803 u12 12) u76 76),(R Z7817 u52 52),(R (R Z4803 u12 12) u76 76),(R (R Z4803 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4910,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1271 121),Z5318,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),(R Z5823 u114 114),(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,⟨Z3566,Z6897,Z3566,Z3566⟩⟩,⟨⟨Z484,Z5013,Z484,Z484⟩,⟨(R u95 (R u79 Z1591 79) 95),(R Z5405 u114 114),(R u95 (R u79 Z1591 79) 95),(R u95 (R u79 Z1591 79) 95)⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z6108 u77 77),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3803,Z7153,Z3803,Z3803⟩⟩,⟨⟨Z891,Z5116,Z891,Z891⟩,⟨Z1897,Z5539,Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z6448,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4747 u12 12) u76 76),(R Z7543 u111 111),(R (R Z4747 u12 12) u76 76),(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨Z1054,Z5218,Z1054,Z1054⟩,⟨(R u121 Z2123 121),Z5714,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6766 u77 77),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨(R (R Z4821 u12 12) u76 76),(R Z7847 u111 111),(R (R Z4821 u12 12) u76 76),(R (R Z4821 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z4932,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1322,Z5337,Z1322,Z1322⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z5847,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3644,(R Z6940 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z618,Z5038,Z618,Z618⟩,⟨(R u65 Z1695 65),Z5440,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2771,(R Z6192 u75 75),Z2771,Z2771⟩,⟨Z3840,(R Z7266 u75 75),Z3840,Z3840⟩⟩,⟨⟨Z940,(R Z5151 u114 114),Z940,Z940⟩,⟨(R (R Z1948 u46 46) u54 54),Z5579,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z6604,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4765 u12 12) u76 76),(R Z7621 u52 52),(R (R Z4765 u12 12) u76 76),(R (R Z4765 u12 12) u76 76)⟩⟩,⟨⟨(R Z1100 u54 54),Z5239,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2177,Z5747,Z2177,Z2177⟩,⟨Z3353,Z6805,Z3353,Z3353⟩,(R (R Z4851 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4950,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1399 28),Z5368,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2585 u54 54),(R Z5964 u75 75),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3708,Z7011,Z3708,Z3708⟩⟩,⟨⟨(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110),Z5065,(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110),(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5478,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2837,(R Z6276 u77 77),Z2837,Z2837⟩,⟨Z3879,(R Z7327 u77 77),Z3879,Z3879⟩⟩,⟨⟨Z973,Z5174,Z973,Z973⟩,⟨(R u7 Z1981 7),Z5612,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6694 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R (R Z4784 u12 12) u76 76),(R Z7731 u111 111),(R (R Z4784 u12 12) u76 76),(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨(R Z1128 u94 94),(R Z5271 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2237 u75 75) u111 111),Z5772,(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨Z3422,Z6856,Z3422,Z3422⟩,(R (R Z4869 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35724 ok35724)
