import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s34986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 972885277557784644) (lf 57349)) (node (lf 30239724216359) (lf 15033253984) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939107644646129676) (lf 8265096213702441074752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407076245678) (lf 792708306576998408) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42334217805837) (lf 125351036780555) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 7896161312436369653788) (lf 11745452199) (lf 11745452199)) (node (lf 972894631594852500) (lf 116555346821204) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1711431637323710524) (lf 882806691430170636) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14161207443) (lf 117654858416139) (lf 14161207443) (lf 14161207443)) (node (lf 1414163272303001626) (lf 864785690750566444) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 105180088500219139439820828) (lf 1130514566540247052) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3244315) (lf 6272613645666841002010) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489084564) (lf 117659958689846) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840311491) (lf 954863183674900534) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789637) (lf 16845881528) (lf 15369789637) (lf 15369789637)) (node (lf 3342673) (lf 8781559997477323096102) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 11543863340) (lf 1204363) (lf 1204363)) (node (lf 162730942472230) (lf 6715389547731715719196) (lf 162730942472230) (lf 162730942472230)) (node (lf 7449731147) (lf 8265060189303468556360) (lf 7449731147) (lf 7449731147)) (node (lf 13651122103079349665842) (lf 8781532959386884407304) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046286980775231620) (lf 1116987274916986924) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 1008892085552283676) (lf 11879702701) (lf 11879702701)) (node (lf 14967038103) (lf 1008923971389489238) (lf 14967038103) (lf 14967038103)) (node (lf 2105569) (lf 855768601528057876) (lf 2105569) (lf 2105569))) (node (node (lf 1237015) (lf 136348770959466) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 7822320301741961707564) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087583) (lf 138001461198870) (lf 6376087583) (lf 6376087583)) (node (lf 3522857) (lf 909828290133966874) (lf 3522857) (lf 3522857))) (node (node (lf 12819095707) (lf 868410) (lf 12819095707) (lf 12819095707)) (node (lf 15503909065) (lf 954873077803057210) (lf 15503909065) (lf 15503909065)) (node (lf 1892519) (lf 138002265931850) (lf 1892519) (lf 1892519)) (node (lf 3178845) (lf 8781559999676346351658) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1122437) (lf 16643981323) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 819740900128636956) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 8412724213885960978504) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 900825483422728203) (lf 1433759) (lf 1433759)) (node (lf 12416606357) (lf 900825483422728232) (lf 12416606357) (lf 12416606357)) (node (lf 136903762043093) (lf 137998776573974) (lf 136903762043093) (lf 136903762043093)) (node (lf 3547567) (lf 909828289731313684) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 11543085096) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695649) (lf 9150539918246993887276) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332555800609) (lf 1130494776672829472) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359031) (lf 792721500716531744) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454623) (lf 125357748158536) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490495625) (lf 1026937269984591930) (lf 13490495625) (lf 13490495625)) (node (lf 136354878750920) (lf 5903624711100845686792) (lf 136354878750920) (lf 136354878750920)) (node (lf 3359079) (lf 972874282441506864) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9664798852) (lf 85767946993675) (lf 9664798852) (lf 9664798852)) (node (lf 11879686285) (lf 8412580074508629049372) (lf 11879686285) (lf 11879686285)) (node (lf 48933972369477) (lf 1117004865827717196) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 6272613637970259607564) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 1117002668079775816) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 1026937269984591912) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287955625001034) (lf 137997836746760) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244303) (lf 7453205264187376533526) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477275) (lf 105564659515436) (lf 33537319477275) (lf 33537319477275)) (node (lf 1859779) (lf 900819985864540214) (lf 1859779) (lf 1859779)) (node (lf 1153045214430691488) (lf 137999850012710) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3506497) (lf 828759099599880230) (lf 3506497) (lf 3506497))) (node (node (lf 1466531) (lf 126458065109076) (lf 1466531) (lf 1466531)) (node (lf 113813212455107) (lf 7527172407557188288576) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315497005) (lf 7969714090555602108424) (lf 7315497005) (lf 7315497005)) (node (lf 3391859) (lf 122058139484240) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 136354743648356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 1026926274868363328) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941681) (lf 909828288926007304) (lf 1941681) (lf 1941681))) (node (node (lf 81000834017453136398098442) (lf 94561892663307) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 8486457122796149047324) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587159) (lf 1008922871877861460) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105581) (lf 999900281742016524) (lf 2105581) (lf 2105581))) (node (node (lf 1220629) (lf 125351037190155) (lf 1220629) (lf 1220629)) (node (lf 4362575931) (lf 1026915279751823404) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 1130491477332590612) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 7969714100451206758426) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 126456051843126) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1116992771199811638) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941733) (lf 16845832272) (lf 1941733) (lf 1941733)) (node (lf 3473749) (lf 7453277332776530870314) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 12885426187) (lf 1597587) (lf 1597587)) (node (lf 58826892337187) (lf 7527046286976412385308) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714443) (lf 7896161336625625464904) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 8781559980984648679432) (lf 2023603) (lf 2023603))) (node (node (lf 253963) (lf 100061598367755) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 900814488306286632) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 123152416637018) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 6272613642368306118676) (lf 3187075) (lf 3187075))) (node (node (lf 10256777031044682629126) (lf 10469457948) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223011888) (lf 9150485875051465343020) (lf 175926223011888) (lf 175926223011888)) (node (lf 123160269340878) (lf 1130534358420930582) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260715) (lf 7453367395972985421850) (lf 3260715) (lf 3260715))) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (node (lf 126457663258818) (lf 109958276907066) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040911015) (lf 138004682096720) (lf 16040911015) (lf 16040911015)) (node (lf 3342687) (lf 101166881570864) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221601413) (lf 774704900767711243) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 900805692213379100) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839167571) (lf 954875277229064268) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 8191020978444014092300) (lf 974935) (lf 974935))) (node (node (lf 1187857) (lf 1008911876090232843) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1008916274136809512) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 1130480481410842632) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 7453367392674450538516) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 13422362664) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620231053472) (lf 1035922479141044268) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12986944727638820388896) (lf 138001058627616) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522871) (lf 101165807829024) (lf 3522871) (lf 3522871))) (node (node (lf 123708011454609) (lf 116561923440716) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564270277) (lf 123151745499194) (lf 14564270277) (lf 14564270277)) (node (lf 58830516477995) (lf 7453160220494521352200) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539303) (lf 12752191568) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13422952585) (lf 1026906483658555403) (lf 13422952585) (lf 13422952585)) (node (lf 1062946280693907596) (lf 7527172387765978988572) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632852) (lf 9150593979034708475980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 206716307144792) (lf 7969714092754625363980) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 11879587985) (lf 1008918476045942860) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 7114276904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 666609718516678668) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178773) (lf 7453277321781414592534) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521677) (lf 117659287601196) (lf 51129505521677) (lf 51129505521677)) (node (lf 46734143692867) (lf 7822320307239519846454) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913024067) (lf 138001058709546) (lf 6913024067) (lf 6913024067)) (node (lf 3227973) (lf 909828290939273254) (lf 3227973) (lf 3227973))) (node (node (lf 15235080355) (lf 123159664394326) (lf 15235080355) (lf 15235080355)) (node (lf 113263322349706) (lf 8412616123096857378880) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906676941) (lf 7453232278088559411208) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 1071978769453793374) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 774704900767809564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097464460) (lf 8412724209487914467392) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 958547) (lf 1071957875511640072) (lf 958547) (lf 958547))) (node (node (lf 95118293049477) (lf 900814492802809900) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 8412679153700431380508) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967054551) (lf 1035944469642133588) (lf 14967054551) (lf 14967054551)) (node (lf 7986864223) (lf 7969876222341210996748) (lf 7986864223) (lf 7986864223))) (node (node (lf 10537312403) (lf 9329000538) (lf 10537312403) (lf 10537312403)) (node (lf 4362575901) (lf 7527136367765052981292) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1130525562193559572) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 855777398023864346) (lf 3326241) (lf 3326241))) (node (node (lf 2080595991) (lf 13422362682) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 1035927976967716918) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 138001864179780) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178841) (lf 999900283755282474) (lf 3178841) (lf 3178841)))) (node (node (node (lf 872488965) (lf 1138778) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 8412490002516081475612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523156041) (lf 954873079279550536) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 100064887128118) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 1116987273641295912) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 1117018059967332442) (lf 66526426882121) (lf 66526426882121)) (node (lf 3252619) (lf 7969714097152671875092) (lf 3252619) (lf 3252619))) (node (node (lf 118209782145171) (lf 116558702215196) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691389105) (lf 8412634126500250615852) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926440472734) (lf 1130496975293464602) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391789) (lf 8191264180520473935898) (lf 3391789) (lf 3391789))) (node (node (lf 35736342732817) (lf 126456722931776) (lf 35736342732817) (lf 35736342732817)) (node (lf 1646665) (lf 1008918473160097850) (lf 1646665) (lf 1646665)) (node (lf 15504023753) (lf 5903588682303826657288) (lf 15504023753) (lf 15504023753)) (node (lf 3490145) (lf 909831590145245232) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 864776894657298443) (lf 73735) (lf 73735)) (node (lf 11068532865974057410602) (lf 1026906483658801180) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6107586579) (lf 954875278302806092) (lf 6107586579) (lf 6107586579)) (node (lf 7986667575) (lf 675616915288408076) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957261) (lf 954873077803057163) (lf 5435957261) (lf 5435957261)) (node (lf 1396180759362191382) (lf 112156226453544) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 9150593986187843240136) (lf 1130491476527284232) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3178765) (lf 7969903248337021779988) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 737320) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570650179) (lf 1008900881645305900) (lf 5570650179) (lf 5570650179)) (node (lf 141302345490593) (lf 1130525562998865952) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473723) (lf 972881983854805024) (lf 3473723) (lf 3473723))) (node (node (lf 8265006124671624773776) (lf 125358016593996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 136347495645242) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 6272586614173472079880) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457387) (lf 107764488208452) (lf 3457387) (lf 3457387)))) (node (node (node (lf 221195) (lf 94560953106443) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 8412616103305648078876) (lf 7449485359) (lf 7449485359)) (node (lf 121510330785941) (lf 1035940071595622476) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018073) (lf 6494019602851450667020) (lf 17249018073) (lf 17249018073))) (node (node (lf 1812111379) (lf 1117004867103031372) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 1117019159478976552) (lf 12953526455) (lf 12953526455)) (node (lf 6241869901) (lf 1130491476795719692) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 7453367393773962166294) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682651) (lf 126455380754476) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042054213) (lf 8486403093894271664182) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 138000118448170) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 1071957877524906022) (lf 3195211) (lf 3195211))) (node (node (lf 15369347235) (lf 136353804124246) (lf 15369347235) (lf 15369347235)) (node (lf 59928820162635) (lf 7896125303430559924288) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960551) (lf 6494019600652427411464) (lf 7449960551) (lf 7449960551)) (node (lf 3473785) (lf 999906882167226436) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 327687) (lf 1138821) (lf 1138821)) (node (lf 126456052375714) (lf 918820090991149084) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465227) (lf 1116998268758081600) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 972881982244192264) (lf 974899) (lf 974899))) (node (node (lf 6346382602072256233604) (lf 94564040146951) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 1035913683048022044) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564384919) (lf 117654858448982) (lf 14564384919) (lf 14564384919)) (node (lf 25636487262) (lf 7453160227091591118868) (lf 25636487262) (lf 25636487262))) (node (node (lf 117108525670533) (lf 1117015862219309152) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144030826654) (lf 8486367059599694495788) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338079) (lf 1130494776001740822) (lf 6510338079) (lf 6510338079)) (node (lf 3260711) (lf 7969759136447480545306) (lf 3260711) (lf 3260711))) (node (node (lf 10805829783) (lf 737338) (lf 10805829783) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 1026926274868150330) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007335) (lf 118760007442520) (lf 15504007335) (lf 15504007335)) (node (lf 3440987) (lf 1071961176328224810) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 868359) (lf 4630618117) (lf 4630618117)) (node (lf 783720904639398026) (lf 819740897981153308) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395921) (lf 9150548940839411433544) (lf 53331750395921) (lf 53331750395921)) (node (lf 991349) (lf 6272559594774731063308) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 6040272907) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 1008906378532012072) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 8486529217773582450784) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 828755799856988180) (lf 3318163) (lf 3318163))) (node (node (lf 117659959222418) (lf 125354795368476) (lf 117659959222418) (lf 117659959222418)) (node (lf 141300197744817) (lf 954857685043019820) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690051105) (lf 1130514567479771162) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211569) (lf 747685504442744864) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919820304) (lf 116561655005256) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933703852041) (lf 1117004865827602490) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040037) (lf 7231754255613330292744) (lf 2040037) (lf 2040037)) (node (lf 3424613) (lf 909823887121399856) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740061023700435124228) (lf 954848888546885643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879686315) (lf 7527136358968959959068) (lf 11879686315) (lf 11879686315)) (node (lf 14430134467) (lf 1008918473160212556) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 855768600991186956) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288604689) (lf 1008916274136809479) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 112157300195368) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454570696) (lf 138001058430984) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3293453) (lf 855768601662275606) (lf 3293453) (lf 3293453))) (node (node (lf 86871821664394) (lf 868392) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161584323) (lf 9150611975841031946284) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764448) (lf 138001058676774) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375425) (lf 972865486348484640) (lf 3375425) (lf 3375425))) (node (node (lf 2886000675) (lf 117661971955796) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1035953265466703930) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742797) (lf 828750301493461000) (lf 7315742797) (lf 7315742797)) (node (lf 3309935) (lf 972888582535184458) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1269899) (lf 9328607272) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 8412634117704157593628) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 9150548947436481200212) (lf 119311307415701) (lf 119311307415701)) (node (lf 958573) (lf 7453250294686092181516) (lf 958573) (lf 958573))) (node (node (lf 12013707411) (lf 116555346771979) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 7527091331768779194412) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321693) (lf 1130500272888872972) (lf 6510321693) (lf 6510321693)) (node (lf 3293463) (lf 8191264178321450680342) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682645) (lf 105565330604086) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 8412634131997808754742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426180) (lf 1130514568956166192) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211601) (lf 7969876236634862157862) (lf 3211601) (lf 3211601))) (node (node (lf 1876101) (lf 868442) (lf 1876101) (lf 1876101)) (node (lf 59928820162629) (lf 8486421113790339317824) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927727) (lf 765686708812726280) (lf 7449927727) (lf 7449927727)) (node (lf 3219847) (lf 999910180702109770) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 8781623067663315697738) (lf 90117)) (node (lf 56628003282983) (lf 136354475212896) (lf 56628003282983) (lf 56628003282983)) (node (lf 130305886871749) (lf 954868681233039424) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958125) (lf 7969786148149640167432) (lf 1958125) (lf 1958125))) (node (node (lf 80999653353768227677749252) (lf 7113867275) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 954848888949997596) (lf 12819226795) (lf 12819226795)) (node (lf 990909030104334484) (lf 1117009263874228308) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105595) (lf 909828289194442764) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 117657073172566) (lf 12013756563) (lf 12013756563)) (node (lf 1414163272302936090) (lf 900814488306401324) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15101305045) (lf 1130525561656688652) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 828750302701420570) (lf 3277083) (lf 3277083))) (node (node (lf 990879889489084556) (lf 12214550582) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182403) (lf 9150548930943806783542) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876195) (lf 111063023394890) (lf 1876195) (lf 1876195)) (node (lf 3375445) (lf 972868784883367974) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 12214951990) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 774704901707366428) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 8486421118188385828936) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 909801896888844296) (lf 2056439) (lf 2056439))) (node (node (lf 139275) (lf 100059450884107) (lf 139275) (lf 139275)) (node (lf 12953460911) (lf 9150593952646429409308) (lf 12953460911) (lf 12953460911)) (node (lf 9076798002144061571222) (lf 9150593984532266614870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105537) (lf 7453178241490100633620) (lf 2105537) (lf 2105537))) (node (node (lf 30238650327059) (lf 10469310492) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015575691422) (lf 900814489514475564) (lf 105015575691422) (lf 105015575691422)) (node (lf 105784551419033653416149022) (lf 1130514567211335702) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 101165405175834) (lf 3162411) (lf 3162411))) (node (node (lf 14966579355) (lf 16643981370) (lf 14966579355) (lf 14966579355)) (node (lf 15503909059) (lf 109957203165242) (lf 15503909059) (lf 15503909059)) (node (lf 16040911075) (lf 1130525565817438282) (lf 16040911075) (lf 16040911075)) (node (lf 3211615) (lf 104465954111536) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221568645) (lf 16644137080) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350187) (lf 8264961085922410414108) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396644407632502259728) (lf 1008916274808094792) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 7453151215494289850380) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 954868679756480523) (lf 1695903) (lf 1695903)) (node (lf 1466517) (lf 105559156588584) (lf 1466517) (lf 1466517)) (node (lf 123709622509769) (lf 137999045009434) (lf 123709622509769) (lf 123709622509769)) (node (lf 3383707) (lf 101165002522644) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 12214255656) (lf 50031738740763) (lf 50031738740763)) (node (lf 869299194036617376) (lf 963864885371519020) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332287299617) (lf 1130496975696117792) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408183) (lf 104465953980448) (lf 3408183) (lf 3408183))) (node (node (lf 106113677893777) (lf 126457259802696) (lf 106113677893777) (lf 106113677893777)) (node (lf 1777865) (lf 1035944469373550650) (lf 1777865) (lf 1777865)) (node (lf 61030211084331) (lf 828743704423596040) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408231) (lf 999895880608383024) (lf 3408231) (lf 3408231)))) (node (node (node (lf 109960827576452) (lf 85771235835932) (lf 109960827576452) (lf 109960827576452)) (node (lf 15906250925) (lf 8486367050803601473564) (lf 15906250925) (lf 15906250925)) (node (lf 51133264076869) (lf 8412724216084984234060) (lf 51133264076869) (lf 51133264076869)) (node (lf 1693419988264583256) (lf 828750301761896460) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456909) (lf 954875280517398604) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 1117009263874179112) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625000986) (lf 1130522262853320712) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260687) (lf 828753600967917590) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521691) (lf 109962706092076) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161633475) (lf 100061598400566) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1130525563401519142) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 7453277330577507614758) (lf 3522881) (lf 3522881))) (node (node (lf 1859747) (lf 14227947604) (lf 1859747) (lf 1859747)) (node (lf 927853687049044106) (lf 7822320312737077985344) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941733) (lf 6272640657369000624136) (lf 1941733) (lf 1941733)) (node (lf 3424627) (lf 130854232637520) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 88859811084653856798556166) (lf 15435907174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464516) (lf 1035933474257322048) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2105521) (lf 101164197216264) (lf 2105521) (lf 2105521))) (node (node (lf 95118293082253) (lf 94567328596012) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 954848890023739420) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 9150593983432754987092) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105565) (lf 909831587729326092) (lf 2105565) (lf 2105565))) (node (node (lf 1243008891726479364) (lf 125353654517850) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4094124077) (lf 1035922479140782124) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1130494775867523092) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 828753601236353050) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 12214681654) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 8412724203990356328502) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876165) (lf 138003206307928) (lf 1876165) (lf 1876165)) (node (lf 3490133) (lf 909828291207708714) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 13691347020) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 7822194192156302082076) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 954873078205808712) (lf 1827023) (lf 1827023)) (node (lf 2056419) (lf 972852292208951304) (lf 2056419) (lf 2056419))) (node (node (lf 385035) (lf 100064886997046) (lf 385035) (lf 385035)) (node (lf 12953460881) (lf 918828887084204072) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882133) (lf 1117015860944044122) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 828750302298767380) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044238822162438) (lf 105563585773596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223011872) (lf 7822338316140471222316) (lf 175926223011872) (lf 175926223011872)) (node (lf 1008928926440472734) (lf 1130491477735243802) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309867) (lf 7969876230037792391194) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627843104918) (lf 12885639232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 126458200129730) (lf 1117002666804314170) (lf 126458200129730) (lf 126458200129730)) (node (lf 16577781927) (lf 1130534363252768862) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 972878686393663536) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1220741) (lf 774704907143184412) (lf 1220741) (lf 1220741)) (node (lf 59926403964941) (lf 954848888547131420) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107603027) (lf 8265096220299510841420) (lf 6107603027) (lf 6107603027)) (node (lf 974903) (lf 8781316788803793485836) (lf 974903) (lf 974903))) (node (node (lf 1140957193) (lf 105560230330379) (lf 1140957193) (lf 1140957193)) (node (lf 1396146124410372118) (lf 1026930672914726952) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 136904298930389) (lf 1130484879457419272) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260681) (lf 882786896194338836) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897477251082) (lf 13690830888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027619828400288) (lf 94565114265644) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025212065) (lf 138001461280800) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359035) (lf 972878685319921696) (lf 3359035) (lf 3359035))) (node (node (lf 864779649745649808) (lf 117661435084876) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119310502109321) (lf 125351037190202) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355938164705535475786) (lf 7969669054559328321544) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3359083) (lf 118760007991384) (lf 3359083) (lf 3359083)))) (node (node (node (lf 109960827576452) (lf 85771235967004) (lf 109960827576452) (lf 109960827576452)) (node (lf 1433647) (lf 7822320292945868685340) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 8486529206778466173004) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249018103) (lf 6272640659568023879692) (lf 17249018103) (lf 17249018103))) (node (node (lf 792721505079361672) (lf 1026932871938015243) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076626847213796245654) (lf 136347495645224) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 1130484879725854732) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 909828289865531414) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736280076) (lf 11543461932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55530505150531) (lf 900819987072614454) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504023779) (lf 138001461362730) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 101166210482214) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 125358687682646) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 8486403099391829803072) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 747672310303211528) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 909834889619652676) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 85765799608348) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 9150593972437638709312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 882809989696618504) (lf 958515) (lf 958515))) (node (node (lf 112710479093893) (lf 918828891312324652) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622121) (lf 8486466129995403804700) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804653084887) (lf 1008923970718351446) (lf 135804653084887) (lf 135804653084887)) (node (lf 210014640652382) (lf 909804095912099852) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 117108525670547) (lf 136348770959450) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009373) (lf 864785692495446060) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034775) (lf 1130534358286712852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 7231889373497756303386) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 13690830906) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 900825483422728250) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1612353544697692198) (lf 111063426048074) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3277145) (lf 909831589742592042) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409359877) (lf 15033171979) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 8486276978811053899804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750412365) (lf 9150539933640156676168) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 105557411708939) (lf 1187979) (lf 1187979)) (node (lf 3691405331) (lf 918834384642424872) (lf 3691405331) (lf 3691405331)) (node (lf 53332287332425) (lf 126450951569498) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260675) (lf 828753600833699860) (lf 3260675) (lf 3260675))) (node (node (lf 118209782210711) (lf 117658213859356) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691389089) (lf 8486421102795223040044) (lf 106115691389089) (lf 106115691389089)) (node (lf 122609909481630) (lf 1130500273828397082) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457325) (lf 8781559990880253329434) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293661) (lf 12885770304) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852101) (lf 1026932871938015290) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040039) (lf 6124949611188743929864) (lf 2040039) (lf 2040039)) (node (lf 3514795) (lf 7453367408067613327408) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 900805696709787676) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 1035913683047759900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 9150539935839179931724) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 6125012663782550487052) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 954873081494143048) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 1008918473160097832) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008925627905638600) (lf 1130494775062216712) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195149) (lf 8191264177221939052564) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 15033172008) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6644392003) (lf 9150593961442522431532) (lf 6644392003) (lf 6644392003)) (node (lf 123709890961569) (lf 1130534359092019232) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506491) (lf 882793493264105504) (lf 3506491) (lf 3506491))) (node (node (lf 1008911880453079184) (lf 126457528238156) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 50033081294923) (lf 1035951066443415610) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355938164155175485482) (lf 828747002958528520) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506539) (lf 972885284000301124) (lf 3506539) (lf 3506539)))) (node (node (node (lf 352267) (lf 94567328481320) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8486403079600620503068) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1117004865827848268) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956054201) (lf 828755799320117260) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812127763) (lf 116554273030155) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 136347495776296) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 1130494775330652172) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 882787995705966614) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 11543593004) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 9150485880549023481910) (lf 55531042086981) (lf 55531042086981)) (node (lf 1035953273856082082) (lf 1130525563669954602) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457357) (lf 909831589474156582) (lf 3457357) (lf 3457357))) (node (node (lf 1876131) (lf 15033172058) (lf 1876131) (lf 1876131)) (node (lf 44535388921869) (lf 918839883140268096) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 828755799051681800) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 1071964476205285444) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 327691) (lf 1204357) (lf 1204357)) (node (lf 126456052433063) (lf 954848888546983964) (lf 126456052433063) (lf 126456052433063)) (node (lf 6376005711) (lf 7822338331533634011208) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 7453367386077380771848) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 94567328858156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215841098488869093392) (lf 85769021243420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967038163) (lf 1117010363385856086) (lf 14967038163) (lf 14967038163)) (node (lf 2105593) (lf 6125012668180596998164) (lf 2105593) (lf 2105593))) (node (node (lf 14295474325) (lf 125351439925259) (lf 14295474325) (lf 14295474325)) (node (lf 105565935550638) (lf 864785693569187884) (lf 105565935550638) (lf 105565935550638)) (node (lf 52232909938767) (lf 1130496975025029142) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309863) (lf 8191120065332397817882) (lf 3309863) (lf 3309863))) (node (node (lf 12819112095) (lf 15033172026) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167501956) (lf 1035933474257109050) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1958119) (lf 138003206357080) (lf 1958119) (lf 1958119)) (node (lf 3473755) (lf 7453367404769078444074) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 868363) (lf 4630683653) (lf 4630683653)) (node (lf 95669055742090) (lf 7379517370382741323804) (lf 95669055742090) (lf 95669055742090)) (node (lf 53331750363153) (lf 1008916274136957000) (lf 53331750363153) (lf 53331750363153)) (node (lf 958565) (lf 6493920523659648335884) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 125351036928011) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 6040272936) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210438565960) (lf 1026943867457142880) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3350935) (lf 7453250299084138692628) (lf 3350935) (lf 3350935))) (node (node (lf 117659959279767) (lf 126454307012636) (lf 117659959279767) (lf 117659959279767)) (node (lf 141300197744801) (lf 8265096202707324796972) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690018385) (lf 137999044706330) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 855777398426517536) (lf 3244337) (lf 3244337))) (node (node (lf 10625756967207516225552) (lf 117661166649416) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1477229061658452036) (lf 963886874261880890) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1876169) (lf 7453115184498247565320) (lf 1876169) (lf 1876169)) (node (lf 3457381) (lf 7969903263730184568880) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205138888510980100) (lf 954848892238331932) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 7822284264148849655836) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 1026932871938129996) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436088337) (lf 1008916274136809483) (lf 5436088337) (lf 5436088337)) (node (lf 135802505339063) (lf 1117004865827602472) (lf 135802505339063) (lf 135802505339063)) (node (lf 1117015867454554312) (lf 138001461084168) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 7453178242589612261398) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 16643981352) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 1035922479409578028) (lf 15235326147) (lf 15235326147)) (node (lf 9445746397716005191840) (lf 138001461329958) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408193) (lf 999887084515360800) (lf 3408193) (lf 3408193))) (node (node (lf 6644129827) (lf 14227816532) (lf 6644129827) (lf 6644129827)) (node (lf 99740291179273090748661770) (lf 125351439925306) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742765) (lf 7231844327605877866504) (lf 7315742765) (lf 7315742765)) (node (lf 3342703) (lf 999910180299456586) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1400971) (lf 112155286634507) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 8486421093999130017820) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 1008922871206723668) (lf 121510330671253) (lf 121510330671253)) (node (lf 893021) (lf 7969759128750899150860) (lf 893021) (lf 893021))) (node (node (lf 14161191059) (lf 116557561544788) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 7822239236948668891180) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820749) (lf 138001058463756) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 972859988790345750) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682637) (lf 109963377180726) (lf 121506840682637) (lf 121506840682637)) (node (lf 112713432342723) (lf 918834386655871030) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603345246266892386) (lf 138000521101360) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3244369) (lf 909818389563260966) (lf 3244369) (lf 3244369))) (node (node (lf 125355869618308) (lf 16643981402) (lf 125355869618308) (lf 125355869618308)) (node (lf 44535388872717) (lf 918839884214009920) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 828759097586614280) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375485) (lf 1071967774740168778) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 1071975465952673872) (lf 155653)) (node (lf 56628540153895) (lf 126459138850916) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 9150539929242110165056) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105583) (lf 104465953783816) (lf 2105583) (lf 2105583))) (node (node (lf 81000833945388945089052676) (lf 9329000488) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 8265096193911231774748) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573102740) (lf 8412724220483030745172) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056429) (lf 101164465651724) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 123151745499147) (lf 14161240211) (lf 14161240211)) (node (lf 11584825526706189451290) (lf 918828887084318764) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 855771900465643546) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 123157516910646) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747322053) (lf 1008906378532306998) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789637) (lf 138002266783818) (lf 15369789637) (lf 15369789637)) (node (lf 3391829) (lf 999890383050244134) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 475147) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 7084324429206577840156) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695947) (lf 918844282260521032) (lf 1695947) (lf 1695947)) (node (lf 2023651) (lf 7969903241739952013320) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 100064886734902) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 9150611967044938924060) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 1026943867054456922) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 7969687075554907602964) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447049751) (lf 94568469331996) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 123710025162959) (lf 137998776270870) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195179) (lf 999900282681540634) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 109964048269376) (lf 12819095703) (lf 12819095703)) (node (lf 15503909071) (lf 1008916274136809530) (lf 15503909071) (lf 15503909071)) (node (lf 15504007335) (lf 1130534361910591562) (lf 15504007335) (lf 15504007335)) (node (lf 3277151) (lf 882806693846089776) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 85764591550475) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 8486322014807327686684) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632368042000) (lf 9150593976835685220424) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147447) (lf 666609716033650700) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 963875879145439243) (lf 1695919) (lf 1695919)) (node (lf 1515669) (lf 918844280247222312) (lf 1515669) (lf 1515669)) (node (lf 136904298930391) (lf 16845881461) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178761) (lf 909831588266197012) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707987) (lf 475176) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027620231119024) (lf 1008900880974168108) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600517712) (lf 1130500274231050272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 882806692772347936) (lf 3424567) (lf 3424567))) (node (node (lf 123705863938193) (lf 13422641224) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564270217) (lf 1117009263874179130) (lf 14564270217) (lf 14564270217)) (node (lf 59930564976683) (lf 7453151213295266594824) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424615) (lf 107764891713604) (lf 3424615) (lf 3424615)))) (node (node (node (lf 109960827576452) (lf 1008892084880637963) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577741) (lf 864776897476165660) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 8486511192379956658252) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161204) (lf 855771899526119436) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805715081) (lf 112156226453515) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 123151745499176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955624935450) (lf 1130525561388253192) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293455) (lf 7453232285785140805654) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 112161729380396) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 7379562420672666271798) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 1130534359494672422) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 104465954029606) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 136353669906516) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 900825484630753344) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941709) (lf 828753600028393480) (lf 1941709) (lf 1941709)) (node (lf 3539315) (lf 999917876880851032) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 136354877866086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990904631520952460) (lf 105560230543424) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753462198448) (lf 972878683709308936) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 112710479126669) (lf 864785690750451723) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651750) (lf 963856088204754972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856315822162) (lf 8486529211176512684116) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1941725) (lf 104463000535052) (lf 1941725) (lf 1941725))) (node (node (lf 10182981046450943836164) (lf 126453166162010) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4094124061) (lf 94565114003500) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 1130496974890811412) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 7453232287984164061210) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 136351656640566) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 8486511180285328752694) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 138003608961118) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 101166478917674) (lf 3359063) (lf 3359063)))) (node (node (node (lf 873787397950750852) (lf 14228217940) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827831894059) (lf 774704903854850076) (lf 58827831894059) (lf 58827831894059)) (node (lf 1958095) (lf 8265096218100487585864) (lf 1958095) (lf 1958095)) (node (lf 2056403) (lf 999873890375827464) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 1008906378532012043) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 94564040146984) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348809) (lf 1035953265466703962) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 855771900062990356) (lf 3219847) (lf 3219847))) (node (node (lf 10256777044239291965446) (lf 109961632350236) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 175926222913568) (lf 918828888023990316) (lf 175926222913568) (lf 175926222913568)) (node (lf 123160269340830) (lf 1130494776270176282) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326251) (lf 909811792493494298) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (node (lf 126458200178888) (lf 954875276826345530) (lf 126458200178888) (lf 126458200178888)) (node (lf 1892581) (lf 5460866824533992112136) (lf 1892581) (lf 1892581)) (node (lf 3408225) (lf 999900284157935664) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 819740903416971292) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 85767947239452) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 8412670172889455689804) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 7231799293808627335180) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731789) (lf 918844280247222279) (lf 2214731789) (lf 2214731789)) (node (lf 1396180759362289702) (lf 1117002666804314152) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 136903762026697) (lf 1130485978969063432) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293449) (lf 7969876226739257507860) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 14227767336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1116987273641672748) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 1130514567882424352) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391803) (lf 999900283084193824) (lf 3391803) (lf 3391803))) (node (node (lf 1008894837821505680) (lf 13690945612) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13490495625) (lf 126450683035706) (lf 13490495625) (lf 13490495625)) (node (lf 13355938164705535475754) (lf 5903651732698609958920) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391851) (lf 122058542874718) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1138699) (lf 1116978478823964700) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 900805693421453340) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 1026932872340865100) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130777) (lf 828753600296828940) (lf 16712130777) (lf 16712130777))) (node (node (lf 1204243) (lf 112157300195339) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1035951066443415592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 1130485979237498892) (lf 6510321755) (lf 6510321755)) (node (lf 3227925) (lf 101165136740374) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 123156845821996) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 8265042165009354391606) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 909820591069544490) (lf 15369789635) (lf 15369789635)) (node (lf 3490121) (lf 972878685722574886) (lf 3490121) (lf 3490121))) (node (node (lf 15235113123) (lf 126458199326806) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 900825485704495168) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 7969741112153366380552) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 107764890861636) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 100067236438178) (lf 864776894657396764) (lf 100067236438178) (lf 100067236438178)) (node (lf 1062970472097415308) (lf 8486529200181396406336) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974947) (lf 909831587460890632) (lf 974947) (lf 974947))) (node (node (lf 112711552835717) (lf 954857688331354156) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 1008892084881145884) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 1026938369496268886) (lf 122610110881943) (lf 122610110881943)) (node (lf 25636552814) (lf 8191264172823892541452) (lf 25636552814) (lf 25636552814))) (node (node (lf 14295408787) (lf 123152416636939) (lf 14295408787) (lf 14295408787)) (node (lf 106115691372719) (lf 8265006130714777223212) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338139) (lf 1130488178931875862) (lf 6510338139) (lf 6510338139)) (node (lf 3211559) (lf 7453250302382673575962) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 14227767354) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 918839882200645690) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911075) (lf 138002266832970) (lf 16040911075) (lf 16040911075)) (node (lf 3359067) (lf 104465013801002) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 15033524320) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 774704904928591900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412361) (lf 8265105225299742343240) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 112155286781963) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 954863182198259752) (lf 1499315) (lf 1499315)) (node (lf 66526963769429) (lf 1117019159478976602) (lf 66526963769429) (lf 66526963769429)) (node (lf 3285391) (lf 7453232284685629177876) (lf 3285391) (lf 3285391))) (node (node (lf 100066162565266) (lf 10469720092) (lf 100066162565266) (lf 100066162565266)) (node (lf 141300197744825) (lf 918828889097732140) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 138001058578458) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 828753601639006240) (lf 3522861) (lf 3522861))) (node (node (lf 10625612834976808796176) (lf 136352327729216) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120437257) (lf 1035940071326974010) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892553) (lf 6272523563778688778248) (lf 1892553) (lf 1892553)) (node (lf 3375461) (lf 882802289357127728) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 918820090991050759) (lf 319495) (lf 319495)) (node (lf 11068532865973856059404) (lf 85769020981276) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14295916739) (lf 963882476483821644) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 6272586616372495335436) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473609) (lf 963880277192015879) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957911) (lf 1026932871938015272) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454570708) (lf 1130496974085505032) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244301) (lf 8781559987581718446100) (lf 3244301) (lf 3244301))) (node (node (lf 86871888846986) (lf 15301640232) (lf 86871888846986) (lf 86871888846986)) (node (lf 1614019) (lf 8486529189186280128556) (lf 1614019) (lf 1614019)) (node (lf 141302345441441) (lf 1130496976098770982) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522875) (lf 7969876233336327274528) (lf 3522875) (lf 3522875))) (node (node (lf 1008911880453062800) (lf 13691076684) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979623499) (lf 123152416636986) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941613) (lf 7453178234893030866952) (lf 1941613) (lf 1941613)) (node (lf 3539307) (lf 999906881764573252) (lf 3539307) (lf 3539307)))) (node (node (node (lf 614411) (lf 100064886702120) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 9150485866255372320796) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 963886874530332756) (lf 121510599237829) (lf 121510599237829)) (node (lf 16711884985) (lf 855777397084340236) (lf 16711884985) (lf 16711884985))) (node (node (lf 10134659219) (lf 116557561413716) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 819749694074175532) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 1130496974353940492) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 7969876227838769135638) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230797) (lf 136350985551916) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505150469) (lf 7822338321638029361206) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7453367402570055188518) (lf 3490125) (lf 3490125))) (node (node (lf 1417349) (lf 15301640282) (lf 1417349) (lf 1417349)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960527) (lf 7231889363602151653384) (lf 7449960527) (lf 7449960527)) (node (lf 3539321) (lf 111063425744970) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 1138728) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 85767947091996) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449747535) (lf 7896125307828606435400) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 882780299124572168) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 1008900880973791243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 1116978477548650524) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134423) (lf 8412724221582542372950) (lf 14430134423) (lf 14430134423)) (node (lf 17249018081) (lf 6272586620770541846548) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295408773) (lf 125353654567012) (lf 14295408773) (lf 14295408773)) (node (lf 105565935550622) (lf 9150449846254446313516) (lf 105565935550622) (lf 105565935550622)) (node (lf 6376087639) (lf 1130500273559961622) (lf 6376087639) (lf 6376087639)) (node (lf 3326247) (lf 8781415875692177211418) (lf 3326247) (lf 3326247))) (node (node (lf 14966595743) (lf 15301640250) (lf 14966595743) (lf 14966595743)) (node (lf 14430052547) (lf 105560230330426) (lf 14430052547) (lf 14430052547)) (node (lf 16040911015) (lf 138003609010270) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 909820588586516522) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 1138794) (lf 9463472261) (lf 9463472261)) (node (lf 94569476931722) (lf 7527091322972686172188) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553310987325458780586000) (lf 1026930672914874440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958549) (lf 828743704692031500) (lf 958549) (lf 958549))) (node (node (lf 1433739) (lf 126453166161978) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 123151745237032) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 1117018059967381604) (lf 123709622509781) (lf 123709622509781)) (node (lf 3449251) (lf 7453277320681902964756) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 10469851164) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 8412670155297269645356) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018337) (lf 1130525562596212762) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260721) (lf 7453250305681208459296) (lf 3260721) (lf 3260721))) (node (node (lf 106113677910173) (lf 13422510152) (lf 106113677910173) (lf 106113677910173)) (node (lf 14564270277) (lf 116554273030202) (lf 14564270277) (lf 14564270277)) (node (lf 16711983305) (lf 630578719991365640) (lf 16711983305) (lf 16711983305)) (node (lf 3506533) (lf 8191264192615101841456) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79791760605864921497911300) (lf 963856087935844363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234445) (lf 864776896402423836) (lf 11611234445) (lf 11611234445)) (node (lf 963886882651390098) (lf 1035940071327088716) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16577650871) (lf 7969687071156861091852) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436219409) (lf 1008916277022687304) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 116554273030184) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 1130511267736879112) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 828750302432985110) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 100067101294636) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663171) (lf 9150620983040286703660) (lf 1663171) (lf 1663171)) (node (lf 1153045214564941984) (lf 909818392046288934) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440961) (lf 828755801064947750) (lf 3440961) (lf 3440961))) (node (node (lf 1368227) (lf 123159530176596) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855918090) (lf 1117018059967332410) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693645) (lf 7453205256490795139080) (lf 7315693645) (lf 7315693645)) (node (lf 3482023) (lf 1071967774337515594) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1663115) (lf 112159514787880) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 918820093004709916) (lf 12819243183) (lf 12819243183)) (node (lf 990910679573217476) (lf 1026937269984641108) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 892989) (lf 8191120057635816423436) (lf 892989) (lf 892989))) (node (node (lf 10403111059) (lf 1117009265149542484) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 8412535047308448284716) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 138001461116940) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 999881586957221910) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 112162400469046) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853827) (lf 9150503894947532996662) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603345245797105732) (lf 1130525564072607792) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3260753) (lf 7969903258232626429990) (lf 3260753) (lf 3260753))) (node (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 9150503900445091135552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 7231916385199915925512) (lf 16040911055) (lf 16040911055)) (node (lf 3391869) (lf 118760007204944) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 15301689444) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886871693) (lf 1008911876090445888) (lf 130305886871693) (lf 130305886871693)) (node (lf 1958065) (lf 882806691161735176) (lf 1958065) (lf 1958065))) (node (node (lf 81000834017446539126980612) (lf 819749693805658123) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 8412670146501176623132) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 8486511196778003169364) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 972878683977744396) (lf 2056413) (lf 2056413))) (node (node (lf 7748434236364146507923) (lf 123154631229530) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414162721943142426) (lf 94564040261676) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304989) (lf 1130488178797658132) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 7453205266386399789082) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489035404) (lf 125356540198966) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840344261) (lf 1026920777310224438) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 12348989520) (lf 15906676933) (lf 15906676933)) (node (lf 3424597) (lf 828759099868315690) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 1138746) (lf 1335443) (lf 1335443)) (node (lf 32438613270563) (lf 7379472334386467536924) (lf 32438613270563) (lf 32438613270563)) (node (lf 14966972619) (lf 9150503904843137646664) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 8191264170624869285896) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 864791188308672523) (lf 647185) (lf 647185)) (node (lf 12953460909) (lf 94561892663336) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348821) (lf 1035951066443415642) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 6125039689778361270292) (lf 3162371) (lf 3162371))) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738221944865) (lf 900814490588217388) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025162911) (lf 1130525562327777302) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244331) (lf 909831588668850202) (lf 3244331) (lf 3244331))) (node (node (lf 14966579351) (lf 112163071557696) (lf 14966579351) (lf 14966579351)) (node (lf 117661570236610) (lf 1026930672914726970) (lf 117661570236610) (lf 117661570236610)) (node (lf 16577847527) (lf 138003608223824) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 909828291610361904) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 85771235426332) (lf 1155205) (lf 1155205)) (node (lf 59926672416811) (lf 864776894657544220) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 9150611991234194735176) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 7969660049559096819724) (lf 974951) (lf 974951))) (node (node (lf 927837191354318986) (lf 105559156588555) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12349489300) (lf 954873077803057192) (lf 12349489300) (lf 12349489300)) (node (lf 136903762043081) (lf 138004682154094) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211529) (lf 972881983049498644) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 12885426216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231119008) (lf 1026915279752085548) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600517664) (lf 101165808132128) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473719) (lf 909828290536620064) (lf 3473719) (lf 3473719))) (node (node (lf 123708011454621) (lf 136352864600136) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646729) (lf 1008923970718318650) (lf 1646729) (lf 1646729)) (node (lf 61030076604459) (lf 828744803935240200) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 111063426596938) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13422895236) (lf 1008892087766876188) (lf 13422895236) (lf 13422895236)) (node (lf 15906218125) (lf 9150449837458353291292) (lf 15906218125) (lf 15906218125)) (node (lf 102762974726248130400632900) (lf 1008918473831350348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583256) (lf 7453205258689818394636) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456905) (lf 112159514902604) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 125351037190184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 1130534357481406472) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326223) (lf 7453250300183650320406) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 116559775957036) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 7527172402059630149686) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1130500274902138922) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 882806693175001126) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 14362034262) (lf 12013854883) (lf 12013854883)) (node (lf 113263389532298) (lf 8265042170506912530496) (lf 113263389532298) (lf 113263389532298)) (node (lf 1941677) (lf 7231871349203642138632) (lf 1941677) (lf 1941677)) (node (lf 3252619) (lf 1071975470918910040) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 16643981418) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062962225558880396) (lf 1116998268757950528) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958563) (lf 999900281473581064) (lf 958563) (lf 958563))) (node (node (lf 112711552868493) (lf 900814488306286603) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 8265105201110486532124) (lf 1450033) (lf 1450033)) (node (lf 14564384979) (lf 1026937270387376212) (lf 14564384979) (lf 14564384979)) (node (lf 140754267504860) (lf 7453367388276404027404) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1243039678052057092) (lf 7114276875) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362575917) (lf 7379562415175108132908) (lf 4362575917) (lf 4362575917)) (node (lf 1008927826794610844) (lf 138001461182484) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277089) (lf 828755800259641370) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 12885426234) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 1026920777712959542) (lf 117111747289221) (lf 117111747289221)) (node (lf 1612353545167495266) (lf 138004682702958) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3490135) (lf 972878685991010346) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 14362435670) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 8264916049926136627228) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 8486457146985404858440) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 8781623031379431981064) (lf 2056371) (lf 2056371))) (node (node (lf 647199) (lf 1026920777309929483) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 94565113888808) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 125351439925338) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 7453205263087864905748) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 112160655638556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187618913386528) (lf 8265060173910305767468) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123160269275294) (lf 765696606900404250) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375405) (lf 7969903251635556663322) (lf 3375405) (lf 3375405))) (node (node (lf 35736342749213) (lf 125357211287616) (lf 35736342749213) (lf 35736342749213)) (node (lf 126458200178882) (lf 112156226453562) (lf 126458200178882) (lf 126458200178882)) (node (lf 16711999717) (lf 5682227753418909384712) (lf 16711999717) (lf 16711999717)) (node (lf 3440993) (lf 1071957878195994672) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1613957) (lf 85765799510027) (lf 1613957) (lf 1613957)) (node (lf 11068316686594672508940) (lf 1008892084880883740) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6107586627) (lf 8486457149184428113996) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 7453160222693544607756) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473613) (lf 918844280247222283) (lf 3288473613) (lf 3288473613)) (node (lf 1396180759362289686) (lf 954875276826345512) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136904298930377) (lf 1130488177992351752) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 909808493958610964) (lf 3326217) (lf 3326217))) (node (node (lf 87421711769747) (lf 14362001448) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 8412724198492798189612) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 137999447359520) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440955) (lf 909831589071503392) (lf 3440955) (lf 3440955))) (node (node (lf 1008911880453079196) (lf 123158993305676) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564270217) (lf 7114276922) (lf 14564270217) (lf 14564270217)) (node (lf 13355938164705535279146) (lf 6125012661583527231496) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3441003) (lf 909834889216999492) (lf 3441003) (lf 3441003)))) (node (node (node (lf 106507) (lf 94560953106439) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 8265042150715703230492) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785989) (lf 9150611993433217990732) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130745) (lf 7453232280287582666764) (lf 16712130745) (lf 16712130745))) (node (node (lf 1543675923) (lf 112159515033676) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1035953265466703912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 1130488178260787212) (lf 6241869909) (lf 6241869909)) (node (lf 3277077) (lf 909831588400414742) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397517) (lf 125355869110316) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 8412616117599299239990) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 1130514568553513002) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 999900283486847014) (lf 3162443) (lf 3162443))) (node (node (lf 1417379) (lf 14362165334) (lf 1417379) (lf 1417379)) (node (lf 51132727140427) (lf 9150485886046581620800) (lf 51132727140427) (lf 51132727140427)) (node (lf 1957999) (lf 8781397851398063046664) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 972885284402954308) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470121500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455515504802) (lf 900805692213231644) (lf 126455515504802) (lf 126455515504802)) (node (lf 1695823) (lf 1026926275271098432) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 104462732099592) (lf 974931) (lf 974931))) (node (node (lf 112711552966797) (lf 963864887586111532) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416572945) (lf 1026906483659063324) (lf 35737416572945) (lf 35737416572945)) (node (lf 16577667287) (lf 1035945568885227606) (lf 16577667287) (lf 16577667287)) (node (lf 25636552798) (lf 8781559983183671934988) (lf 25636552798) (lf 25636552798))) (node (node (lf 10537312389) (lf 123154631311456) (lf 10537312389) (lf 10537312389)) (node (lf 106115691372703) (lf 8412580083304722071596) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338135) (lf 1130491477466808342) (lf 6510338135) (lf 6510338135)) (node (lf 3227943) (lf 765696604417376282) (lf 3227943) (lf 3227943))) (node (node (lf 10805829787) (lf 14362001466) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 105559156588602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 16845881424) (lf 1892579) (lf 1892579)) (node (lf 3391835) (lf 999903582290165802) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 15435874315) (lf 1409392645) (lf 1409392645)) (node (lf 783720904639398026) (lf 9150359765465805717532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 8412679177889687191624) (lf 53331750395977) (lf 53331750395977)) (node (lf 1126035161941164210) (lf 6124985642184786214924) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433745) (lf 112159514787898) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 100061598367784) (lf 1466531) (lf 1466531)) (node (lf 66526426865737) (lf 136347495776346) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 6494019607249497178132) (lf 3293443) (lf 3293443))) (node (node (lf 117658348609682) (lf 123155772080156) (lf 117658348609682) (lf 117658348609682)) (node (lf 106115691323553) (lf 9150503889449974857772) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051161) (lf 138001461231642) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178801) (lf 7453232291282698944544) (lf 3178801) (lf 3178801))) (node (node (lf 10625756950164884652048) (lf 112163608428616) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166948361) (lf 112157300195386) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999689) (lf 828739306377019400) (lf 16711999689) (lf 16711999689)) (node (lf 3391845) (lf 7969876242132420296752) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 918820095219302428) (lf 1122313) (lf 1122313)) (node (lf 11068532865974057410572) (lf 7379562406379015110684) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14295916691) (lf 963882477557563468) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 828747003226963980) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957257) (lf 109960491647048) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 1035940071326973992) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117012018962530504) (lf 1130500272620437512) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260685) (lf 828747003898052630) (lf 3260685) (lf 3260685))) (node (node (lf 85772310036618) (lf 15435874344) (lf 85772310036618) (lf 85772310036618)) (node (lf 13624713411) (lf 1026915280154820652) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942040) (lf 1130500274633703462) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 909815091028377632) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 136353133035596) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 1117015860944044090) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742821) (lf 6125039683181291503624) (lf 7315742821) (lf 7315742821)) (node (lf 3285391) (lf 111063023091786) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155211) (lf 3892641803) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 7896125283639350624284) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 8265105231896812109908) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153058410315055288) (lf 7231889365801174908940) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10403094675) (lf 1008922874092453972) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 7379517379178834346028) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 792710508083281932) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 909809593470238742) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 12214288438) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 8265060179407863906358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162520133) (lf 138001461411888) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178833) (lf 882796791798988838) (lf 3178833) (lf 3178833))) (node (node (lf 1876141) (lf 15435874394) (lf 1876141) (lf 1876141)) (node (lf 51132727140421) (lf 8412634137495366893632) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927759) (lf 7453250292487068925960) (lf 7449927759) (lf 7449927759)) (node (lf 3187075) (lf 972888582937837642) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1008892084880736284) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 918844281186779208) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 7969876220142187741192) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 94567328989228) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215908654132681310224) (lf 8486511165991677591580) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577716439) (lf 8486511197877514797142) (lf 16577716439) (lf 16577716439)) (node (lf 17249018049) (lf 828747003763834900) (lf 17249018049) (lf 17249018049))) (node (node (lf 954848892909928580) (lf 126453166194790) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935485086) (lf 7527172396562072010796) (lf 105565935485086) (lf 105565935485086)) (node (lf 6376087631) (lf 138001058545686) (lf 6376087631) (lf 6376087631)) (node (lf 3424553) (lf 7453277323980437848090) (lf 3424553) (lf 3424553))) (node (node (lf 10671579287) (lf 15435874362) (lf 10671579287) (lf 10671579287)) (node (lf 14430101705) (lf 918844280247222330) (lf 14430101705) (lf 14430101705)) (node (lf 2023655) (lf 138004682752110) (lf 2023655) (lf 2023655)) (node (lf 3539291) (lf 8191264189316566958122) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 16643981319) (lf 10000343173) (lf 10000343173)) (node (lf 95668988559498) (lf 7822239228152575868956) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396576851988690042896) (lf 109958277054536) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991351) (lf 855765302456254476) (lf 991351) (lf 991351))) (node (node (lf 1695883) (lf 7114014731) (lf 1695883) (lf 1695883)) (node (lf 1515699) (lf 7114014760) (lf 1515699) (lf 1515699)) (node (lf 119311441764553) (lf 1117019159479009382) (lf 119311441764553) (lf 119311441764553)) (node (lf 3514795) (lf 882806691967041556) (lf 3514795) (lf 3514795))) (node (node (lf 50029859676187) (lf 136349911810076) (lf 50029859676187) (lf 50029859676187)) (node (lf 141300197695665) (lf 954857686116761644) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332689952801) (lf 1130534358689366042) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 7453277327278972731424) (lf 3309873) (lf 3309873))) (node (node (lf 123705863954589) (lf 123158724870216) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646789) (lf 1008922871206674490) (lf 1646789) (lf 1646789)) (node (lf 2040009) (lf 5682263782215928414216) (lf 2040009) (lf 2040009)) (node (lf 3539301) (lf 8781560002974881234992) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9740205152083120300038) (lf 963856091493089308) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130303739125901) (lf 8265006121918684200988) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 112157300310092) (lf 1744981) (lf 1744981)) (node (lf 1117028512710705334) (lf 6125039685380314759180) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 9731940489) (lf 109960491778120) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 1008922871206674472) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 1130514566271811592) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 855771900197208086) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 11543199788) (lf 18143888236557) (lf 18143888236557)) (node (lf 1728707) (lf 1116987273641803820) (lf 1728707) (lf 1728707)) (node (lf 1153045214564909216) (lf 1130514568285077542) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473729) (lf 7453250308979743342630) (lf 3473729) (lf 3473729))) (node (node (lf 1400995) (lf 125358553464916) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 126450951569466) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693613) (lf 720650712538939400) (lf 7315693613) (lf 7315693613)) (node (lf 3359091) (lf 118759604551760) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155085) (lf 9328869416) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 9150503880653881835548) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573217428) (lf 1035944469373599828) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 761917) (lf 7453277316283856453644) (lf 761917) (lf 761917))) (node (node (lf 12013723795) (lf 117657073041494) (lf 12013723795) (lf 12013723795)) (node (lf 1414163272303001642) (lf 819749697295401004) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6241755165) (lf 909804098395127820) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 6125039693076896153626) (lf 3195163) (lf 3195163))) (node (node (lf 720662262378037388) (lf 116560447045686) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 8412670160794827784246) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603345246266892356) (lf 1130534360165761072) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3293521) (lf 8191264187117543702566) (lf 3293521) (lf 3293521))) (node (node (lf 30239321546787) (lf 126458870415456) (lf 30239321546787) (lf 30239321546787)) (node (lf 100344827939109294114947084) (lf 954868680159297600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 7453277314084833198088) (lf 16040911023) (lf 16040911023)) (node (lf 3416479) (lf 7969903274725300846660) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p34986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cc05a80b7063e0a948748269225b077c11f50e9815202d405b831f054a35fc19290df017202cc1208683011e038406f83e71b52354c1a58ce71b4a43dc16b805100ea3594137821f21d144ae0a480b10dfe44a63fc86dea24f066c13e8337063d02a60548d8ea24b1c240db511581e6014c88a4b5d8d062d72891c31f018e0c9420b9121836a02c488fd0eb0e11447603c8154a23702d4156511983360ccc18f511380a2036487b826d00e6444c0d481a5034236ac6948d3f2166445e07980b1222b1b7436f86e10d521ab435887090dfe1bd40db81490a2604a2889c26d06460c7c16b83250d6a3592888c1a121a1443e07a81348d6b087c06c90f7036a1c3c35a873d053d443602a82090e261aa436280d521ee44340028058a21b015410f81270412442e37b87d70e314426093805921cf1bc43fb86c48153442487382f101522abc6ba8687063e02d405d81a103360ab46bf82451a0a0b1402381810131442687382d71aca02a45578d75016e09f46bf82451a0a011c0308ce7043e25141158958a1cf02a45578d750d0e0c6c86f832506660cc46a98d7f21ee03641228d05058a01dc02380991a2601840ad818119ce0684868803301da43960da810b07af1c2c117c7f90dd502a605483d71b1e0bc4117832287af02a4117831e81530f5c054422f845e02dc143827d1aca43946bf40a9913622640548aaf1aea02d40d481a50342066c6d58d291a7e03cc8738cc6a20f354c87fc3331b1d415e1988d8e955f01ec87f487180fa415a35ec6b90e3508be556822f07af06a40d08dab1a7e137c663422f955e2a9c43990ff1aea08b411786bd12de175c2b2886f10e22ab4054910706360c7c16480b7050e09f46b28d7f04121c5c35886e107ae02c406780d51a0a339c01e806087af42cc1eb86990b9620343e6c7ff0f99441e6c78325155e2a9c43990ff1aea08b4437887101520cc46bf9105a1d236a2881c2d90269440638d80b10d721b9287fc283047502a687b8d53015234fc0c88d291b1e43f616c90fb86660c6a054d0f71aa6062405480a500f205540ac816d02b605bc0768d131a0a00dc04190f98daa1ac4376810a87970f2c03350f78312062c0c68d3f1a5243d603c90f0a1e70764104431d863a34a2878c0fd02b143be14c90ed81621cdc875c7f70db943a606e82990e6e1aa436e80b10832331a873cd3f1aa6439c859807109be2d2c583822d02921bfc35686df0162036c6d450e782b605740af8d131a0a438e0228098a167107c663d0771b491af685986bd21be331c871828704fa35946bf90e5202e2ac2872c21f21c2339a871c6bd21be0c6c8708ce71282363c1988d7f043e43646b250e18082018286fc0b521bb02dc19150db850e43660ee8214a1671af418d82f71b1d1af685986bd0cea363a86bc28721ab077410b50b392ea1af425286c296bb02dc073834b063d1b0e31f8695202a198a35ec6c316ba1af45af4b5d8d06188c85946bd8d8616b45ae86470ace1a5440786bd0f8a163a869c6870c5a0e2423e50d180f20562867c42b0a65405e31f9016a19b405433250cb8c5a188c1d483ab0856128a361c63f0d85432616b8d8e863b0b646c7431b863a030418d46c38d2a202436187e9198e1992863c28b0c024316061831ea1870e143a4c50908f91b063608748a183130433b50bf83ce07a431b408d8a1a023235fc6bf0fe542f63f486c3101242ee31f8696a127424c3a550b9856a0b1a85bc657216542d632b869b21670bcc33b50b1a0b600b2857c759215b1b0c40490a6a157077c02381faa153114c26090a2a14f192c34b50a588a6142c851c11b08fd428619582cf213f1d643a0c80b0e8142762a287850ffe1eb284dc50d2133179434747e38fc618823c3c7ef0f0d425e3ce87b30ea51e564058794a12b1e54849c80b0fd142460e38560a11f138c31087990fde1f8a3c6c48d0f06202c3c6508d85560a8c063508b804e00a42b9408d838602340c14237850608da844c5090bd20e3420550878a8a42163f687ef0f5d420e32582cca103006c0148394a0ff039c030507d879e019a83dc68b0a0a073c0e6819b068941e61ae83e2a0ef01f4212835d07d141d62cb8636a0e70a6c838c7130fee1cda837c42b034e1284295506d8172030c0e6506b875219641d3406381ca018a834c7d70ded419e21290658752418e2cb859f0c6d418605f802ca0bf18ec2bf905d8d021ee43f78800a0b707840f18636a0b310941d35057884e0fa282ac42f018d414e2828410a0a3189431884a2a09f0674295504d88321102825c0e500c1412607283cb00c5411e07a811e83ab141420a41cf83aa02d40e750458bda1a3a821c0e700c941061e68064a07f1fdc3bb43e380fa10941f1452d8d061a1c2b045298a5a030c294503d88b2116c81c503b8d020ca43fe87ff0eb540e60fc81f3005940de31690358a1a1a3a819c4f107aa176427090318d021e54817c80b0ff540b6142823aa05717641ea85cea05318e4332857b204f1fac3dbc7ff0f6d409612890238d021ccc3ee8802a04318b480fc5ed203b1414347501b89e20f54273501989da138a80bc6650d2a40563f49013901620220a9c10502a5404631c84b90cd1403e31c86450ccd403622a84570059402e158830905fd40262768513089a1382803c4ad086e0eea331c6390cc5) (ReplayFast.packedGroup 6 0x44fa8e4c23f1ad5471e1988d34a38b071c1a451c38c92145c34b51c19b2a10846cf51bd80f246f28dfc1a1064546f611e823b004e030486851bb832e43fa8dcd103069543d60cf90f4a2af01e48ab516180f200c40198cfd1a1e455e07b817302ad441e1588300a20703848834b5d8dd61fe43634873a36e0b1a437cd310b8e34e2152c2a52359147e05a80e516b90a96152828b2372147c6ac821f2206336228fcaaf22ae188c317828b06460a948dc82eb21ea44346858683051e0c7c1a58325154e2ab4439886f23761804063858d0192070c0e49161142214bc28f81411a7946ee20b8429085e050c87780dd1b4e368426f8d3a8287050c2908d3ca3730a2c8ab8323054a2abc171859d0c02085c20b842f004e4444886913306460b8c18f83251a3e014c6b48d8904da037414e515785160a9414780c3034a066c30085a922ad342e136826f1aa90a9614782a5228646e41628d0aa233107c8ca4d0b8516446434381811a160b5c86f8323042a02ec00e809919de2492685c687030235046968d0b02ba24928dcc28f22860a2c0d091a6a36f03dc88850e3816a02ec8714cefa36e46e4675815d19dd46e60b3815f1a0d46de6848d2b02ca33c2152c2a5235a0a2c881c04100c2019c05c85b50c0141ce0d29102854b2abc8dc9111221a46b41459119231646dc83982a5043e333c343896b12be050449282c5030141ce66a821f12810a96145826f00aa076415284170c021634839915aa37318bc31691b9034a06841628106a37346b414591a6a36f46b41458189234d46d66a6818d1a4546ce19980e50395469e8d38322a313462468a818b1a2d46c60c48d430316063469890f51a3546be02a86e30e3202c42fb8210a35b0a3c8a151ab846202c48948724a3531fdc39151a785e20c7a83ec04120f94666192831a8d6341dc6b746a980aa09c405886e10d621c5c36e86a90e6e46628d2c07b050608ec11f824103ae0a928ccd19921e5468e3f38716a3431c348cfc7e70d91467683b8cdea30f015410f9186a337037c030519985920c6c8cbc325053d465683b8d5ea327014c0589139025d4646405874aa31f0d5c20a518d81860c8a8c5c0d901aa33428c4c18d032234aa8a0c72522820a6a031c03f00c5461e0198058a30b18bc311819b22320bac19151838ff21b4a8c0d0ed053540be16490f28fbf1884340902f0fbd45fe36e87230162050c11a517d8d2e45ee340902f101145e680987b4a2ef45ac6d35175808e02628b9c07300aa07648ad82310e2a45c63fc8724a2df071c1a5516d80aa456a8b5c42b229d45a60c5815f016202148b3c6dd0fee1b42373c687007a00fc0c246bb81621aec37351658dc202c28b0c1a521ea0c7c191832505920a7c39b86a90dba1c4c058820f22c1458e389915aa2c3050c696515f884e14ca8aec1d7047d456e0ec820aa2b305dc0e551578d0618bc31182eb06960c6a8aac027047d454e141823ea2a343fc6a250f18316063469990f11a39453e2508532a29b10848a5d0771af1002e0398245019e002a8a4d0771a71451e0799136a28b01640028126a2871a14341860ca2831fe439c513f807e018289ed139016144de89b80b0a2771f9c37a51398dea1f9c37051378dc641a4093429d81621b9414e86b98d721cfa899d1331a7a065468a51338322064c693400b84e20a6487787370016014c3548d1b0e4641dc11891178b8e348a886c07100e634c2883c07702ee438a882c7f70de143de0299116a1d70164864c0b121d61b1282bc28705ae0852381c7d70e05341619886ad85ae0c6a18ec2c9064a44aa152c26f00aa02c487786e1064a1ac418d871705920822054c6ad054a02a4120825d04c2011c6ba8d7f00e609b418e8189035206940cd8dab1a52354c859805301b202c437086b10e2e415c6b28d0521de43cc6c7c3250d6b0b2418d431d8d5a02a41308d7f04ba35d4136807304821ad40ad911d1a7e432418e828706460c7c17183251a52014c0c89104863b1ad40ad82a51b1e0c746a9833303950c7635680a904c235fc8998ce704ba35d46b28055219209b4039824121ee0c7418d83252209432635680a904c235fc02382a520ae3594682c21f1a09415e14381dd21920852689c191024d1ad682b82c90d5a02a41308d7f2266339c06a80510d6a354c12e8d7504da0a94883831f03960a1c0bb8d651a26087c87980330e261aa43628058a20f1ad488350ff82de447282bc6b51aa643fc18d46b58d6a44cc67346b58d5a02a412e8d7520ae0a1c6b282611afe09b418e831b064a1ad218ec6ad015209846bf821f04ba35d40ec826d0592443418e51338d5a011c1528060a2570a648388208a2271fdc3895057835a1ab405482611afe09746ba8047054a1a0c18f834b222634160308ce68d5b1ab405d90568d5b34140549131224e354c066827d00de44cc6ba912b20ae06a40d281a11b5634a469f815f01e6014c85990f7222a02c41398d65042a0b2409386f10de61aa435687090dfe06dc28a8148a0af02a4898827d20ad44ae054913104fa44ac82bd057063d44ae68280a92262449c6a98027222234fc0af91331aea07746b2827300aa00ac06690f700de030c0d481a507d236ac6948da5216603cc26f912aa26b1fe437f513381520964898c685225f09a4874c07b050644b2152c0a90d0a)) (q (ReplayFast.packedGroup 6 0x144696807101e61c7c37a87e70e0205248ca84df0157358c0d48d5a80af06840558d5b23fe48e40aa90b300ad055603980750d61015e8ff81a11ad606848b0923f1aca475c0d08189018202ec028805702ae009c07681270dee1f5c37180b104ea085c2d48d9e80af065c02b8155243e06840aa924502b648e46b291d7032e062402880b10dba1b8468487f70fce48ec38486f5048a04b49208d44a48b09b46bb415582b648e40d08189018603040288155247e3424058924384ea48b46cf4d099aca475c0cb818900a21b7437087f70fce1c2437a8127025a03bc68492418a2e06da684ccf122ae342291fc197244905560ad819703421a1c341807f030e48ec1208155247b0b141a3523b819635948eb81a10312030c02880830fda1b5436983b10fce1fe437a86df025a02c424382751b3e16a41d65239834606846ce5233a46648de83b8da2a467030c0608421245a36aa6b2c0ab018202ec9198d65225a35526b2c0ab027a07f406180c120ee357c2e38d65246b166c30050b3884648bc85952338592030486c52318a7e110a917c0c3018248b62ce86008157068487a80ab1a41487e069918b1a8902ae90f81a10156087c6bb515d818202ec8798209228b45746a1510980a245143d3871b041200440039108a28b014436686f9228948a621190b2815702ac0d081970346062405d805122c2352c6ce80d300b21b1436487f70fce1bc43868127025a03b428b9228a43f04f40fe81a1243e4882915d0771a9948a60ab815b036d487e192921ea44f415c6a1522581a6035c6a752238c0e354a90fc0ab027a07f40cb81a30342062406180c1017601446a580d320ae35ac90d87d70dee1c3c09381b501da487a055c13d03fa065c0d181a1031201440558d4b1b3a087c10080d31aee415c6b5807324420c943038d9f1b2e108c88fc53f0162447c0dd5221a0ae35ac06180c101761a1c34291f30c0e367c2e38d95231f0f9c8c783e8a3af06848eb521d883e41dc69140ab832e068406080bb00a245846a580d300b21b1436387f70ff21b74369921d015609bc1398d771ad646f4903823f048233f40138083243f056c0ab521d8342065c6a580d3034636740c4805120ee365403a841f0161486e13981d900e61b8c38c80b1042216342f98601216636aa90cc27d237d44a600b80b122521aaa90bc0f5058d48563d3872aa427359c908c07b2259483e16c90cca0af077c82b503f8a7e40fa906c1a7092a04da905c3e91af11da63f38768a41303d4839520780ee096c11d5167a2ce02c2902c6df016140fe20d80b1088640fc36e520380660144069815d00b648065ae810aa3ff01ec8f451fd82b6057c67dd1ef19f5415e03d82590479330e8d081b49833077482b47ed80a2032c041805b0e43467c36a471f81e6049a309c4ed089a144c271432d8342088613e831e83fb25643a58cc30fda47f430990f500f218bc3118685035a065c87f91d505d20bbc0fe91e904d20a3c19e827b042e16cc11087210e3e1d943f787f50eba33bc1968c1899df18e4677415580f21a1c13d82ad016a038c0aa90d101ee061a3f6ccc300f21d2c31787ed0c26065c0aa816d058e0bcc50751fda1ea18bc311802703ba4444177432f861e0a5419747ed8c72330c03c874b0c2606b40cb815502da479c67787ed0fde1d748fe89a113660c2c19551fd961a2c6c8fdc3090655199e18483288c271d2c30982f10ccd477e406874d8ffe1d32439c05101a606340da812722761c32333ccc321ea1d2c317862310e60ba2309ccc321ea1d2c31786230c260ba417581a1050e0c7a309c74b134226cc184861306520a3c1798a0f0c72405c2f791428c2727e44d08cc321ea1a1c341875b0eba1d8c3ff87ef0eca1d343f688150602184c30c86970a22477c28a8a0f1402199c252855aa3f300fc82551f18f021d5c36d4cc3998647c468351f78462020c8fac72b0f4e1b628f9c0e304c20ab28f8c2c51a6947be03b80e304c245d28f5d1271a65330e69a91eb1986333c0208061016e02d418f8d36998747ac661874b12b20bcc4d089b3141e0c2469b82d71a5a087c1948cef23db47743ae46bb8d761e028f5c10923ce1d2a8f4c1e5050208fa8f3c62f05e20b1a8f2c66523c31a043f587ff0ff9473600d803d030e055a890c0b5227d1afe35f878aa1e309ec86c50cd86620c6a3a5c9a10e96262a677c63f0cc91d2e8f089b30e964732650c62f10e51d2e3258683058a0bdc6778cc51a6e01e450789f90e960d240cb8155038e280428a90cd21751d2e8ec812105621a1c31186830c5a0cf46a590f106021d2c3aa880b0eca1fa440a900f2176129429e848b0a22128c2ad8ca0a1e31a1c185830d12e624f4130818699df192c8f0833321be0cc46778079034244440aa8323003620e441d815b04d60a2c03080a9235a35148788cd7229a034c8904cef858a0ac44ac8687030234cc49e830d19de0c04023919b0e9e333c3f7821f0e8a0b328f1c80d0f2f1ffc3cb51cd8c5e47346c051e18612262c15883010eaa1d9440a8325063636048ec812105f2429c8efc5110c4618b44fc85150a3a28044f784c5094547763f787eca3b71b9405851d99a6e475e87a8d20a3ab449c89851d39a3e474687a8d34a39f18e431f8667089613bc3f584690f0b1ffc3c251cd858e46dc69a51cb81ce) (ReplayFast.packedGroup 6 0x108c8d286a91a85341e02b8d2b00e20624028821f1a9235149138d0721992b46055812100ae03046848ad11a6e46146954d09833a06a46a54ad180e20c9410680ab0242062406080510dee2b4410f8cf1230a0c6c6a292271a0f0b2491282732446108c8a34cf1831202d40608051223235dc156905723e6181c91082411ad633f46cf82730196108c8d54ad18182048405586f7064a083406180bb0d0e1a1438c8cf104de09cc6bb8d6b047e481c0158cfd07d2365c2088d9507e6137c5684cf1a23203cc0388189018601446cb80d7083602c436e86df0dc21fdc3fc87e70d8a1aac37f87710e2e082c2c690771b2a137c0a4815b19e20d3400483a907620172678c0b50176014400b83d9005e00c41f5809b19f91cfe08d84828e7b1ffc3f086208e330834055812101821a1c342918506360b2483b8d4d09be1c6413782731a8a350c9038cf11a9e10441f98ad08e3301440c4915d0e361e9c37c871e8def36748c28d50852714d4221420d815604840608d41230a356a055c0ab0526083437b8719059243346ac471981560a4c10681a91ac6015c69680d30312014438f86f10fee1c240dd853f1ac11bde06180c1246a450a106c1a901a6015c0c480c30176014410686f70e321c3438787e70fae1abc36486f50e2e1b8c39e873f00b2087c10081ff1a6635f403880f30162005c20f834d24151cfe069818900a2000c00281290e7e087c1008d7d0162107c8a5473f890e034c06180c100a2017c1d8873f242609cc8ad8cfb8b1a0eb239fc0d31a0d1c6637b81a901a606240dd87190de21fdc39b8cfb0e7e341e137829e99f706a410f873f9afa14fc6bd47198312034c0dd86f70352015c0288719043e34cc6be80f30a2e04a238cc18901a606d40dd8683041a0b2418d81ad0dee0d2c0d4805700a233ec03880f30e3204a439d873f0a2e1f9c3d38d7d0d921b94137805f016210d46d34cfb9a7a145c09480ef058a341a38cc15b03520624079815d02be04a428b8d7d1a06344413782990482438a37bc20d059206a48668d8d00ae34d403880d30312014482b91fd1ad2445413980b1083e41dc6c2420d80ae06246b286f71a6634d4198820c8def06246b280d300a201c4079871f10e61bdc0ad815f0fae083437187191a120cc467d42938156015c0c482931ab6359469b8d7701e621cc0ad815f23de33f2149c0ab0526356a679d19f0e750a4e0d6812100ae06ac06981890186014434386831a6e446403880f30526056c0c0818319e606d402283490e1a1c3c3f387d70d5e1b2437a877d0252121c2948535232a016c00b83b1069a0e9a8cac0b5017600d46c88261013a0fac2028d97209a3652149c0571a6e01c488c80d3031202d405d80512166365c8ca802f006200d467e8d910132026c8f78241080a35dc6ca821f04de106487740ab81a6015c0c480b50176014419280ab05920c6c1498d3700e233cc85991191b2e46540178031006a33f46c8809b23de10146bb8d95043e09bc20c91afa192017a8cac0571a6e03cc03881ad024206ac0698189018602ec02886870d06016c36287f70d4e1bc400b8129069a121c1f485291b2a15841a78d91231f0ef41d35119818202ec0eb81d9239142ce0d6812100ae06ac6cb83b92232463a679c05705920c6c69b80f301a60624028815b216606dc38687e70d921bd46798129090e365c8c7c3b101860ed46c8914d86aa0e9a859c1ad00ae0b2418d8121035614d429490b3223312446cd50b38a86365a679c687035a015c0c182c90636034c028805f043e42cc6bb45a9836e121c29a852885270c9405582c90636356a055c32501a6015c0c480510b52083469680710e3e1bc437b87f70fae1b4436286e3015602c406980b5017601441498059005e00c467991ef0132355c12e8d0a8527015c6968071064a034c05a80c10526355c8f782ad19e609042f9c031232902ae88c80aa841b015c0c480c301761a1c342820d1aca17cc69981fd20ae181c69f918f10dd17ce0c48d6501a60144038871f0dee1f5c37187190be634226b2c0d3043e09bc88445f380a2062438f86f70fae1bc43fb86d1041a17cc06980b5018201441568241235e453413b86071ac946be03880c10176075c003823f19ea46560af8082a29b01c40c4871901860304108858d0c0246bc6b2d0571ae917ce02881890e3e1bdc3eb87290e321b8c03880d3018602d406081d904e602c4108858d055a18041208231243617cc0d48d9e841b034c0c480c100a23594038871f0de21bdc3fb87d70d8a1b8c38c820d043e47cc684c1890186030490981d904e602c4108914d0b1a18046bf45a9864a06b402b8687030616a46b280710d0e06b402b818300a206246b2871f0de21fdc36286f70fae1c64106821f0dea1f9c38080f302b634240a484df216635f40d48d76a16703048f9420d81a6062406180c100a2442402c826f04e609dc0039213041a481c2c686011ae935960698057031203046b2910904de09cc69992071a61359602b80c1043e42ca684c0570312014468487d70dee1c7c8a44d09835a034c3658d091ac942ce8f98d329a131c6434381ad00ae060c83b8007018242cc10f8d08a167034c0c480c301820144884820d04ee16346ca8601015135963438057030603040288059043e41dc684d1f31af116a602b815b0312))) (q (q (ReplayFast.packedGroup 6 0x9f42d48d149a0f06ac26f8d088b53034c06a85a91a9906ae0a684df1b4a48446b782752452064c0388051035602c406980d51a9a35e48938d948357053426f8da5242235bc13a81930016014437087e70dea1c5c6ca8323063e0b2468381ab1abd34566af8d791a23087c3544d0985063652683c05121e6087c6c283311af1340e8cf872699f3087c68390f299db0cc46c641ab85c61c7c0d546f781aa032c67c414d829a0a2c8384015802a02c2358c7f70eee10fa2d4d1271af105362169234815701ec142912c802b1b848cf805c801700540cd800b00af035c6cb4015a44a002e00580c30182005483b922d1a29005602b800b23fe44340c480c30182014405585a90332066c0ce81451a2202c436f87f90dfe1c943b8922d0d6241dc6b58d9f1a4203cc0a6830d05fa33146ce8d950b8e0f7c1ee801506a20d4c27f86911a3a08c2358c14901e634822d4c6f70b5206a43588719a0ee4702358c6b10dee0304061800b0b5206a40a281a70156015c8ff910d0312014405886dd0dbe1fdc3fc86c50ee2367c83b8d211a96365485983df0012016a358c6f70182030c00585a9035205140d391ff0d62340a2d4c00b23fe16a437b80c10186051405482750e3234146b445a98dee002c38c8d110156015c8ff910d0312014405885a91a0a06940548057001647fc886818900a202c436f87f90ee202ac67690771a12004c07983df1a453426676907700ae002c8ff910d0312014405886e10fce1bd436f87f90ee21b743fb86c50156347c69f84871a120f7c6c24d09818601441a68009074e0ec402d4ced801647fc6b445a98dbe1fe43b886ff221a06242d48149002635ac6cf907707be36522d4c0b50176056c6b58d9f1a9641dc0ae815f1b2a343c67e85c7008a0f741f5809a815702ac0cd819d20e106ae69384df1a4502ae00580c3018206ac0d48145015641dc91691c0828b490c67640ab815606ac0d38057001647fc88681890186030402880b10dbe1fe437f872520ee48b46848145028e00440798235222e34a20a2c1ab01561b843f386f50dba1fdc38481a90a2206240a285a91a9534260d4800b19db47fc6b540ab99da1bdc68480ab1aa534260ad871902be3424210907721dd351624383a69a13331c20c8da88d631ac42108d7499db06ac0d4800b23fe1bdc56181ab034e1bdc02b800b23fe44340c4805101621b7436f87f70ff21b143928d0320ee34240a0815b034e06a438c815f19da367c6a285c71b29351602b800b23fe44340288235000e42cc02d4ceda3de33b2681c057001647fc886818900a202c437087e70dea030468d871f059243620d5c057001647fc886818900a2363c68890e303561bdc054827501621b7437087f70fce1c2437a8d032202349c6a28d50a203340c00591ff1b1e015c87181ab0dee02a413a8d11221a062426f90771a9a43dc6914d0380ae002c8ff910d1a2206240288d8f21c606ac37b80a904ea02c436f87f90e4a056c0a08d0302b61c6426f90771a9a057c877d1ef1a01438e0d290709a23030c060922d245248ca681cd5120ee05740af8da31a22340c2e390e3048208ca838cd9d20ee137c6ca4d8f8d62137c6b94ac39ad609d46cf45a9958616a469f4d45836a363c38f4d3f80a204a268ec5e10fbd345600591ff00ae21be0fe886f1a7d0f7e2e383de99e30b2410a4cc19a0a3632568d19f0ef502ae21080ab0846067491b4ac39b3a069c690471b8dba02c238cd1430def48bc005420da48a35aa005c0c3018248d400581a5041a17ce6cf82771ab5083600581a51b3e002c0d286f71b3a083400581a50be61c6438d8d5b01822b0c10f92129587108c0c4805100e202c436e87f70e6e069406080bb1ad635dc11d824105351c6e00581a500ae34da38cc00b034a015c38c8d368be7015c2f981fd20ae41dc43745f3801606640d28d4b084608340c4805100e202c438c86dd0fee1b4400581a500e2030405d8d6b0476481c12085f319f91c66106800b034a0664211818900a201c405886df0ff21bfc392877120ee01c421181891a96356c88c8cc51b2a137c2e38bcf04620f741ef82fb05fa1a4438c420d80160664912400b8016030405d820d225a346a372d1010415083600586f71a4e487468c820d00ae34540388189018603040288273158634a4300858d15a2082c38d87a70dca02c406b8d2495a3087c3038d1c9587002c68c82730dee349c90e820d00ae34540388cc10312030402890771a46137c2e38bcf0d220bec17e8d21230a345c06980b10dbe1fe437f87250ee208c41ee83df0e331784009835106a61f7c0b181488def002c0d381a91a41083606080bb03ae076411f8d1a81571084915400b841a02ac09080570182342437b87191a9634dc038800b043e36046bb833d19e1002e38c80ab1a96083409080c11a121bdc5688d810016015c5618d369a7b171c6b54ac3a0ee365426f8ac28017015c69b80712232062405a80c1017601440de833d1aee03541378d3d1b3e108c8778241047635ac005917519f934f613780c3018218042c6820b1a0f41c414f4719818204840558d090dee2b441068057230a34ac68387191a7a09bc1398d451a860a9c5574d3d80ae34ac03881890186030405d80511a920cc46a280d51a7a354c300858d053e1cec3f387170416456c8a24d3d9a8a) (ReplayFast.packedGroup 6 0x1c5c817832286a7083402b800b0c5e188c13e831f06460cc48e882ea841b0d4c02b91d91a6e01e4005815901da009c1f886f703fa01d43698d5b23fe35ac10685c71a0e0a2467c8d05032a3674687c42f198134160288cf1016133e620b8cc099e3014437087e70dea33c409346d380ea015c8ec8d3700f2002c0ac80f71a1e44740ad83f10dee45846bb91870d8e1fe43698cf9031a352c6cb90ff19fa0fcc0424cf987e235dc02b91d91a6e01e4005815901ee343c37b91870d8a1fdc37886dd04de01d40768051016204a420b841f090e14cc6ce4ced9af2359c2e38d7e8def002c06980d522a21bda663c0790016056407b8d671a1a461c6aa459d8b3a085a1f8c05703fa181c68383f10b8e0d4a1f8c3f104f235aa561c3bf07511a4634386908ee3015c437471f9a3621cc6a146b18b42085a348c079223a056407b80c701c603a40c343f180ae002c69b8d6b00f20fc22f9c057001634e46b783f1a2aa05620a1c0b10d621b7202bc14301aa035c6bd80570286034c6a4405780ae050a0a2c15b0395050e0a2914302860fc40a58d6087e30fc4348826d001617cc354c28b06460b2418f832500a233e2348c5f305160fc40a1800b06460b2418f832500a235c403d91e9155e08fc6b0824103ae087c137912a8be7050c6cb43f1828605146bd41438286105c20e8419198e368c1a9d0771b29050e0a286830d0a18340a181ab885a368a0a1c143029710b46604143801610b40a1819106a5050e1f8842d028601c40288d5b20ee06ac10f826f1b2a35ac05886df0b361fe430086ff0ee202f405b91810482091467e8047013a02641f5815b07ba08ac0a543f1828a35da1a8cd0b04e6355a0a2c00b0be609ec0a2841706a248b49148d070842369c6d08d4f0a5d0d4620b841d083235ca0a2c5f304f6002c0a283511b1a363a1a8c1450be609ec8ff8071001601441f8832305920b8c1a8922d01521a446b8435180e201446b883510d2309d405886e10fce1bd4028871f1a490fc60a28d9686a310b46d441458be609ec0058351028a06446c7912706a733b48a78d20829b14cc877852e828b05142f9800b04f60c8c17182c91a0a0d448ff83531982341a0a2c3510be609ec0a1800b028a33046838d9d20ee34543548d94828b01c402883510be609ec0a280b10dbe1fe43b891ff0286181c6628d6b1a0e41dc0a68d9486a317cc13d91ff00160d4489383231a0a363c16482e3085a02a41a9c07100a235a413a80b10dc21f9c37a871f1a3d0d461a8842b19d90d462f991ff0c0e2b0c0a1807100a202c436f87f90ee233146b58d0720ee10ac6ca8d9d029b171c0a68bcf07ba0d441a982fd05f61a441f783f10fbd33b60c98d9c8be7002c31786230be609f418f832306620bac6768d230c0e48a48bb4d23882e438c6914ced9aea36ac2f9827d00160c7c89381430d0e1a0c871855d19da35046b1853f120e4232676d1271b3e33b43038d06a02f18e480b4dab9b5635d62f9800b04fa35d26d5c0bf0be609f400591271b5634546cf4dab8be6181c05480bf04fa002c18f83311ab209f40058d1519db3524005827d063e0c946d58cec9a93002c13e831f0662449c6a44dab80e2014413b911e9b3f064c0c58d509a7b09cc87946a980f634f448845f39b2e367c35480710016014421585330c0e121c2f98daaa1671fe43b84d9f883a10643038cc69afb01ec13c80c687cf01f41f346a9828601c40288d231b3a064c83b8d950c0e17cc68380b10dbe1fe437f87710d520532691c41b083248da38cc499026d0f7e02880b10dba1fdc362805d000e1b92154c2a9018d05361ef83d91ad60fcc0a68cfc8d5341dc6ca814300e21a1c342834d00260d3c0a48d9102b60efc2c5804f23de10441cb41439a1235f4354814321660a1c91691428287367c0a1800b1afa14bc2998d8d0d0e1a0c87746a99b3e050c28891010e3243a4038800b1ac235ec691821f20ee06446d084210d5246946b850e98e32050c0058d7d21c51c6688085ef0e3243a2880cd7d1a0e368c859cd971b3f35f46cf8cc1228635f40a1800b0a6614bc6cf86870d0609ec859912721df12442b050b39afa367c6608d07083a05148594d9f8286002c6be86830d0a367c683841d21d2438c30650e98be642ca871c52f0a661a1c31786230d0609f4893831f06461584198849505d542ce0a1800b1afa14cc243807100a236ae8b58d2101e606446d2c0b1227204a26cfcd7d1b3e09ac91a4d9f9afa181c6d18d9f20ee10646ca4da3851648d26cfc143001635f4299807100a2356c6bb821f22d612446908d9b03220ee48d74d8f827a062c8c48d4b05c60c8a6c6d1271b2d0fa603e83e89afb10ac0a14d75863e0cc46c44d739982331a6a9c3b50879353e03e83e906ae0f9c342827b018e038c0ea4d4d80be34a68d081ba9a4745dc6924d1d901a1a4a68ac6870d0610ac299852f018e1244074856099830a2491641ab850a48d20a1d0770356050c06b8da6829b09e49034143829a06ac6d58da3084236748748d730b8e050c6b18cc12285050e0a681ab1b5643a46b98071027a33b46be821f0d52050c55f4ced801609f4676831e802308d400881469a13034c06a80d71b2e35ec8938d4e835741dc0d54d078152367a2d4c031010d06ae26f814d2452064c0388da50356341c6b78d95050e)) (q (ReplayFast.packedGroup 6 0x1c2c3eb87f90e521bfc008486f8d4a407a058c0b11ee63ec47938f9304de01c40ec820d1e9e036402b8e8b048a057c118872b0f4e1b64041802f0fc300e4380cfeb0dbb0f0403345c58bda102a058c5c51ee63ec47938f931c2a3bbc7e380b10dba2022378c0f30322035403886c50d921fdc3f386f10dfa1c8c3868d3f028e08c40db82fb048e402427690308dbb03cc0c880d503b201c410f826f00aa00cc8c386c50fee1a9c378917f002e04a420b834d090e1b72058c0d5043e09bc3f08f4f0162057440446dd80aa1b741d786c50b1a1fdc8b146dd80b2017c01a83b1229a3faa369c6d3083614fc36e87f70dbf1ddc22040b181e60644038805502921c0437f87e70ff21b2436f870b00be02c40db84351fe91f86079819101aa0764038826f0fc208c439387e70d92461c404c2c51d891f8607080d500e201dc12091031d8a011c8c380990d8a056c3fb86fd02911e960ae87a1858a3ad23b8c15b02151c7e1628ebc8e2f06742a781cc8deb067429945c59ee63ec47938f931c2a3a2c137807103b2087c06a8245228208c2196cfa7043e38220acc14d0c5e188c0ac90f5065905662e2815901ce18bc89f82c68b8b1bbc0acd05706a205640a6827d06620c7c0d480b5224e483c8c4822d00ea002c6698ce519aa107c13981d9055a090411885c50e49056682b81588dcf1b441f8c7f70df905661a8800b0de905360a6807900160fc40cb81590036412c66d43f1829a002c66d87170dce1a1c030919b016a0fc238bc0f72242434237bc0ef024d1bd666a86070b8e339a377c00b19b11b9e01f80790d0e47321f8c187223908b602980551a3105360a691ff045a052c437422d845a0fc2371c199018d17260ee81fa87e30fc48a1814b02990fc66ca814d23fe35ac3038d070b8e002c66d80e71a961a1c34186851b2e0fc401e8065079e0f346cd8561081636442a183ed18cd17163fc86df015202c20a6c14d1a6d0fbe03d902c829b0534116c00b041a336a0a6c14d1b2a450c6c08d5b07de08b2280c2850c010fbe21786830692002c66d83ef018202d430080410dc10fbe343862f0c461a0c29785330ac2131424a82ef05f108b66a5818b00e235dc06c805504de367420f80b10dc61f5c3d286dd0fee1e8426f85ef0d060d2466286871b2e1574116853f180e2f2429183270c921a54404880d10161ffc3fd87e107de02ac6b543ef8b8a172417e86810c42058c1f784490a011b862da80648da7037420d80b08d531b8c0584691807a412a106c04120950536106814c87e3365c6ca86870d0a33f4208818307e60d4e0af8a7c841b002c1068cda86a3010483f431d807a41fa106c0b521c1053682b814c83fb0f1c032414d80161a1c341860710de35ac66d8d951a0e171c6c0820d03fa0534838822c83fb10ac0fe420d81ce0cf410681ca845b36746a586870d0615746cb853f19510836373806083fb365434186870aba367426f8d971a96341c29f85c7195106ae0058cda815b04dc00d904a8153002c66880db19c101ae021806a80af00f48cd400b801608341168057050e0c7c191832505920b8c05481ab224e462418e84270d2102a6106805700160a1c19182d71942083402b800b050e0c8c17191ff045a44cc687877080af41dc106800b015a01e40ac802722a602b400590f506a6083402b81fd06a202a467683f121fe44c415286a90b8e091468046a980f2002c0ac80ed223a056c10691b706a608b40528d0d198e00cc90045f38fae1bba1f8c22d00ae07f48d885c723690d46106800b21ea0a2c18f8323230a0c94164831d085e368a18ec07900160564076911d02b643d4116831d10e606546a8431d9a2e063c69340ad86a608b405280ad041a015c00580511a5a34cc10f835100f62abc141823f04820c7c19181d706390d4602b822d014a02b4106800b0ee21aa4698422da0ee3424106835100160a1c19182e323fe0fc411681aba28606ac106422d8be601e4005815901da44740ad820d06460b2418f832500ae07f4893871f045a0894153895e8be70834005831f00ae07f43b88d3104da08b41128d33085a4234153888a87e308341a8800b050e0c8c16b831f00a21a0c1f88079223a056407686d30696070c06384170dc202c403980750be51b86106800b050e0c8c16480510dc21f9c37a8127041a002c143832305ae015c8e946d380f2002c0ac80ed004e44740ad820d050e0c8c17182c9063e0c948ff8051224e1a4438f80b9082e01cc89180b119e2345a1f8c20d06a2002c143832305ae015c69a4351841a18bc311835107e243d437b832d865a486419882ea87e30354069820d00ae47ac6954351841a002c317862307e209ac18f8323064a0b24369807921ea44740ac918505d6056c01380ed066208fc1a8871e8da70834005826b063e015c696826f238e34ca1f8c3f1041a015c0fe86d30bea02a2369c3f1082e368c10643f187e2083436982830e2e01cc03a8d6e8e2f015c0fe8353041a0fc43698283051633b4054805101621b743fb86c5198e171c6888d5e8da701e4005815901da009c88e815b21ea0834028831f0646461411f832505921c7c03980b10dba1b843fb87e70e121bd40da81271a2d0fc61a980571a6634e469683f1083234ea1f8c21f00ae34e403a820d0016014405891a50dc21dc469887e70516) (q (ReplayFast.packedGroup 6 0xcc00881b5044e1c3438486a7233e1bb41a6805b021a0ec41b4845f1eea162c1cc46519ed21e8432887a49a2f1ba408547a581e23da40c580731a2e3b9416c81a520e604ec014810101fe1f9c3d284991ef91e9602887a51a36105c38d4d1b9abe34661d890648f4b00cc36286e90e121e9402d4d17806603c47b480510316357403987e70762345c7be8f7b0cea0ed468c8f75220a1c6c1aa87db082e351268cc6e90e1204340db845f0a6a136a68bc03301e2062c0ed86e90e121e9608684b3036d19463d28f6883b744140ed8ce08c433da406c80571cde09140af804105fa4824033912100c23b9405b8489010600e41e08f74891303cc0c586d50dae44ec3878127036a0b24192831885fb0364737824502be3ad40788037046743e404141db81e644148d487db046608c4328848905fa076c16686c10c4134561aa83988de303cc0c5826d0d8a0fc40a48147044e1bc2689c2311a060162688c08323ea08c21adc0b106b639bc12280cf041a37a47b482c5066639bc018819b1d6a059404186d52276201c18c80b71a1f072c0e985070309201e16482d919c23b923b8c6810ec60caa1adc0b10336201c1ad8eb51ed203c4164819b1abe0b643488ee51bd200cc67086f3045e011c3b8886e86b7357c227435986b60d6431b4d0d808e099c204809c9a13064c38d4d07808e099c2f2809c9a0b01648738ce0900f02c487d8f68900b0a2c19040b181623ec23f0d1f9058a0cb2058c0b11f250bb640087b10a8902c67938f73029a02c416481d904de0bb440287272346082410f92150db2201c70a8e8b019e09147a7815f00821f840414807900e3e4a678d0c910e51c5638a813699db0164673c6cd0d720a7a405c2c51d75201e7b982ed029a02c416481d904de201439391a30412087c1068e14900b08c41228e8a85db3ec41768f929007056c682444f808a05dc43742ed9ee6015c0a680b105da38546c98f27089e3d3a38ac65d05cd0bb60ec826f0592385410f8ce30e2a1af48b886cd0462090488188731d890b96172862905d91b4e06e86d28023062c00847ff832643da3fec05119d91b9602a86e48ff303348b447f786ba419a3f7c0d71aa51fb620d92308fcf03c490147e380de1fb23eec50d20f51bde0c686f68fb7063469f47d9831a35922d4c06f0b511f5e139917280bb014402e405980a2016202dc05100b5017e028805e8afb18ec2be414780e2051a104c0550411021e0378086846301cc118414980e20522041c06f01050f6e03a83da84230154108420b80aa082a107c055041d04be029812e8253014c094412b80a604aa096c0530259049e029812687b301d41ec43dd80ea0f72042c06f01090226037808888d318f4234423580e608d2332c6390cc919a631c866888cf18f4233423380e608ca2bfc63b0afd15e631d85788af718ec2bd47c58fde1f8a3dcc7ef0f891d163f787448f671fbc3dc476f8ffe1ff2398c7ff0e611abe3f386ae8ddb1f9c376471b8fee1c6a353c7f70d4d1d963fb876e8ec71d943b147558eca1d5239ac7650e691c1e3b287068f631ecc3d8479d8f661e723c7c7b30f1d1e2e3d9878a8eeb1ecc3ba476d8f661db23e8c7dd0fa11f1e3ee87c68ee71f743b947bb8fba1eea3e5c80b0f951f0640587c08eaf1d5c3ed47a98eae1ea23c0c7570f011dae3ab876a8f4f1e9c3ec47938fae1e4a387c7d70e1d1aae3fc86aa8ecf1fe43b34681900e1a02400c8050d011ff63fe86808ff71fec34047e590061a0235bc8010d0118863f28620802f1adc00b46b38d66005a357c6af002d1aae35580168d4f1a9c00b4cc381a601446614ce580a2062c06a821f006605746614ce380aa34f2670c0f300a6344a66fc19b2365337628590a899b71954860423780f608da050c0770141027603b809c87cb01f41f2423f80f608fa11cc07b047108ee03d823a847b01ec11e409b80ee026a04cc0770131027e03b809e82a701e40a9415180f205420abc07902ad05661e8815899af002c8ce4cd586ba4162669c041208533460219048999f002c6734ccd80163392665c00b19c533260058ce0998f002c66f47df80163372395c00b19ad1c8e0058cd48e27002c66947018016334237ec00b19991bae0058cca8d93002c66445698016333a058c0b11ee63ec47938f9304de01c40ec8cc71e9e03642b48e8b048a057c118872b0f4e1b64041802f006200e43808e148ad33ec46638f4f1e4e3e4c6c980571c2a113e1238ec5058a3f1a123c21f01b2062c0ec807104de0154078815d19b600cc8c383270d8a1b1c36487f70ff21f9c35386fd0e261c8c375870d002e33c40a4915b21e608c408681b70ad2113c17e864f048e13d43ef4cc79f26076479380711f6209bc67c8ec5198e3a2c0678245006e05948fb4cc799f23b1479386911c2a00cc7d880d501e2066409a801b10de056c6634cc399860162682c0d5006603c46634cfd9b8a05946dd4cf98332443a678c07101e205740a34ced8a860ee46a64cdb81aa0574661918699b30354663d201230d1cce3ee8732998b16341a68ca187620ea2008c15d002206d2439c0d5230d21be0708077013602640e6886f03951ce60cc81348e4b010437fc3c700cd0a6614c815f02ba390a14cce6702ca3aba0a2c2310e4a1cac3fc87a70e721b6414c8083064a0512008c0730e1e) (ReplayFast.packedGroup 6 0x7640c5807101b209bc02a87251a7234ec69f824502be00dc118872922e2485438792050db206dc04484331d9e482477b4d3f805e393c9048d3e9a7309bc0ec87251a7200bc37f4d3f9c8600ec36e8e8e9a7b142423f47259a6e1c946dd4d3b9b76372401b92091b8934e606c8dbb048a057c14c82309a6f03640af8d1b848a344235ac011002e1ad478a8e5b1e0e076412280cf041a375410f83688d6b004400b80b1028a39e479e820d1bee00c410f80cf04de0164363822f0d6a3b9c16c92090e723aec0768cf08d6b00c402c86c50666066c03880550322341438d82c90d6a3e72678c16502151ad620e88051f41004678680111ebd005e0588057198e005c7b18f1f1f1237fc35a8f3f1f72034c0c58cf11dd2482475e80471a361f9a678c07104e6076402a80f3008e346c6788d329a6b0efc1d34d3380b61b14882871b0d4e04a420b841d069a121c7df8d1f8b360eba68dc3b1076a0ee47d98fbb0b1619d42e087a10b2e167c23582bf0c6d33c6019871e8d6b3c7c7c490fd19e23ba475e803300e2064435a47e181c2072a35ac33301c2066c139805500ee3ee406b87e10d6a016a3f0cfb901c20ec41da83b91f663eec686858b0cea17040e9859b0aaa183235ac6c50fc21c6a00bc0570162005c7af8df70d6a202a678c19b089d1ad67ce80d51e2a01c4137805500ee33c479e818b19ca21cc19286c50e361ad4689c0b71a1f02d418f4cf181aa3c54038826f00aa01dc07086b521fa3b9c0c88cf084cf099c34742998e4e0a6489d82c919c133f68c887fa802f02c400b80b7016a469a66cc2f106451ff63fe83b9064a017c69986c48e130d541ca469180560e5a249c58303f50cb636286910d99090e1dc805e846b0364310401799fa076402a826d00e6015c66380770162005c10f8dd51c46011c0a2818b01ba076c38d91db0e1248541188241052a026404e815b07d606e40a185350a8614fc1d88e251c4e19d426d84d92112114c2498227a0b607ea00bccfd00ae005c6ea8227058a3a8a113c1d904da00cc43986c50d8e444c8d4822f008e08248b68231046a193c120824305620264180815b0e9e042c3a280ef059d005e00b8cfd0162089c02382c5031603640d681d900aa09b4039807719b2248c19682310482346a196c0550e4e45c48cf920510e60cb266cc18b00e601dc0ad815d01320cb412091aa802f33f402b8cc70162005c6ea8f0703360ccc0e5844f02b63a8c69080331db603bc66c4d07a20a1ba267ec0111e191f8620d87e103523ef23f0c417083a031c1458fbe8faf1c6c89246b588361ad40d48f9e8d6b105c20e80c705163e82113c0b100220514162822683b7105c20d841d1c4e076c714429983161ca43878298865b105c767841b083a3b4c76a81db8352076a113c32d01be02d405b832305920b641138dc88d231ae48cb8d32865b0764136832d046209040d680471a360262196c0d90316076413687270e52468c38782090592015c6e2815d053346640da41458022076413680b1002e05141968e671e8e09140678231242a1b641628298865b087c0ec87e104da1a4411892150db21ad406e832c8d6b083467e4691848a08346dd432d841a388a0a2c21f1a3e0514348832c828b03840cd821f06661ad48ac821f028919460cd8318828b0ccc070819b04da01cc02b81cb03a6331c6e2817b1a0e03c46908e230d1e37242aa85510d3a06447128e2705f2122c20d82c92325005e00881d9002e035432887d70ca2005c00880b1028a02dc06a81d904da344c0cd826d066634cc36282c51a1d34ce0ec91131a630824696c2c90631343e06a887300b200c472141458ca2005c00880b1028a343a689ce83048a00c4689414583b2066c0a282c51d05343e00881d9002e02c40cd81450ca2343c741414581aa09b4039824500620512687c19b0666343a328c6511a5a0b147a34d2d8ca2005c023801103b209b40588eaf01e221cc01986c50d8e444c8d4822f041208c416482410216056c695d0df0131194600b80110ca202c2693d19f00b921be216880386aa0ea2328c19b0ca2200a17ec2fd0269200e023800b089e21bc4018ec08ca3066c0ec826d0666349c36291130ca1349e0708d07039605dc0e9850701aa002c439805f0d1e3b3c2aa83b91da1348616c831a8dbf1c6c36f4017802e348406780dd1d25348600b86b580ae037471140178022076435a80170faf399c12283688533399c14c8d211d5d005e0ec805504da01cc1068dbb048a1f5c118858d0e4e485489d91a30db208241648cfd19f237240c880f30252476c2438417075e0d341aa80170072386a67ecdbb19fa34846e24d258ec61a02691c19b0395348601b80828d6b1ad468fc0571bb9346e04e850d03011ad600880b100ae1ad470447a585160c7a3d0c355077e0e6235ac0e1066618841208047013205ec66380e10336076402a826d00e6074c683868f1c4615447138193083645948d186518d6a0822310c1d906d309b48a0823086b741742bc42fd81fe0b1a113cce3221633820edc28b018d0046058835b1e6e25643108de91ed203640c58d5d04da004473782fd048a057c01887e32412020c1d88ee50daa1b4436b80f32276076c38787db1efa06dc24386750a6a1362008c6211bd23da406c826d008e194414a87a100a2062c039815d01e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa413e80e9055a090469081d904e6393c69983cd02ca3a62354c32d224e3d1a218c42b075d0cb6198827d23e506d613981d900e6015419684311d0600c40da80b901d23d1c7eb815f0fce0f347e78241009e162c0fd802b086a45943fc919f07d6016c1d88396886b10747ee859b158506d613e8073086a476c35492150e1e08c412082ad064a0cdc7a3815f036910d63038fd7083a3f72218c6d9016a0cc41104235886a10c411a46d9866209f403982ad048208c43939171242a467c90286d91a2e00c42d483cd00b610c40ad8d3102be3d5a698c3311a45345e3038e93083a3a5a650c41b0e3520260d280c6865b038c13e800b065909261248f268e173cb41d883b9076a3cbc7948355009e162c1cc839708ea1824208454f81c634c2124c1db06d200442a780b901c603a43858e8b1e9e3fd40ec827300aa0a3c7e3824910111f9e01883b507f6016c357c721010909260af83cd049609240188d9300e603c468b83f10e361a9c0a4841d069a330c7fd805b0b3632822a7c1db001600443578189015e064c3858fc71ff20cf43f381d31d1614d42a780311fea3fdc69bc3b900b63316367878108851abe0ed836904e6076402a80111a623f1c7458cc51e9e20240af803101e21abc19290e4998b0cf440486af806201cc0788165079a09041568607018a3fec7fa841d23b645943d3919f0d5e17ec662805a9a670b147754d3180161f9e8f7804704c2027428685e50fcd1ff60d381348fcf182c34746f7a13e0ca20edc36900221c7c0ed8dd501ce1bdc76d8d1b1e411bde69880e704fa09cc0ec807300aa1f9c156824104621c9c8b8913b240a105c3fe8d331e6206a48e58f071d460c6416486f69a67106c79647fd81ce09f40cd87fc9a6306341068f068ffb031c00c904a8fcf0cc479041db83b602d4073827d063e0cc4704429986620c620edc35103b637249078e0883b7382413e827303b20cc40ed8dbb100e37740af82990fcd076e198819104fa09cc0ec807300aa076c3fe92048fcf1f9c15641db80ee076c7114d1ba0e6006c0304d11a20a4492687c01900c1341e16c831899ff062c0c88ee099bf09cc0ec807300aa45948d18d30900f066c19b827d04e6076418c82c919c21bcc3fec2ad22e21f9e12082308e3f00441a88e148e3309fc156470b83163d3a369c0c103950da60088f5f0e3200447b9871f04fa343c0088f0d067237a43698e6f1ee61c2c79b871f03160da413e80cb0062014403886071f020ab412080830da21b5c38d870f084606dc7bf8535035241bc2448ee48e3f0cc47b4470b80220ce43698e6f0e163dca38cc2750c0e3e02385cf0d1bd20da4065819b066e03a413e8031055a090404186d522760c644038f6886d3056c0af8f3701d20da2378c27522c91b4e6af801101c63dcc13e832da3de011c19646b582b647ba310c41d0e35146e284868e86d30cdc691433986a20042196c26123e6027419c909a849b06a40584017897e114c8614011802e00447d342478b1a0ea211ac1b7010a460c3854011802e00447c5414586b20e62058c28b20a9004600b8f210022076413780b1048a005c0a2815f1a6e0f3401780391c121b747e740b1802e3c8400b8e83028a004400b80b100ae38240c58247046a087c06c826f1dd6069407a824d016e3f5c3fe87191fb1093610f81d904de01547eb80f5008a036403983690482026404e815b07d61b4c7ed824d241a3f62126c3b90a86017c8d081b6846b091c022821f031603641378235016e02d47eb87fd1fb2093402c80351f9e162c23c87a0849b0364137832c846b091c022824d1fb2087c6c1818b01b201cc13780551fae08d41208099013a056c1f586f10da6016402f8fdb006a0ec47e7835509220c9e21583a6849b087c6c18247008a036431082410132056c378805f07723f5a123cd83048e3b0200bc0b1002e09347b18f1f1f1239fc1938f3f0a3637fc38f827303b2057c01880cd031601c402a80f11a2e4414353871b0d6a1f9c7744cc3819a1b1c36591830e1e02140da84f120751f9e20b834d1af21f9c83983b1020203fc83246b5882e0d343ed8487074e0ec46998fb88a370b1473f8f1f1e7e057c0668ebd006e3d8c139818b01e2010403880551a2e44141f8871b02921ad428d81291dd2069486e80608a37105c243851b1f7a1c960d485328d6b0b2416c81271dd10c9e7c48f1f1cfe0c9c6ff871f04e607640b283cd04820154199819b1af21ad477482d90e7204ec17c80270036040407f865503f6160c31b46b582ca03c4018807103221ad47dd867505f20b2409386ff9a0e042a35ac03101963ee41dc8d32879b00c40658d10864f0ccc0cd80e519be074c28391f90309093600b80b1002209bc35a80d9049a3c5472d81d9048a08c4393919f064e375410f803100b10c9e1378f151cb607641938ea3007e1bfa193c0d902ce00dc68d424d879a1c9473c803102be35b410f818b01b2330c02c83270d8a1b1c36583f1230608bc3878083010a06dc12684f70d021d5467f8ebb24123b9c07987d92016051a67fc0f102151c9613781d90e4a00c469b472599fe091c1628e42879b1c946fb83cd1dce41cc69dc01b0dfd0f363928e791bee0f3401780390dba3e6a1e6c7251cf237dc06c80411f3a057c0308067016e02d41e684891f3634e61fd80848e4b) (ReplayFast.packedGroup 6 0x57c0b28ea89cc33a7403b807b1c7205747304ea1817a02ec03e8323029934fe750886a905701dc03c882b1a5f141c0e38182905734fc415850d1a5d34fe185863900ee01e42f0902d205e142c4168d3f02fe0ccc81884b520931adc821d1dd0cd140c603e807b120e3e4c48b4d3f821234fa817d02d0bc20c2c03b8079030a042408d882d1a7f20d431c84b510021adc3c58d3ea05b01dc03c84eb09f613dc0c2811b11ed40562ed88ee9ff70f542704ff98042006408f4f9384560f547c94ff787aa1742697c07700f233f61628184860b01ec03c83051a5e33f27f5c5e704d11d463e887509d3b01dc03d80791caa3c040b38e9c9f7b45ec34a4f8986163cf2750c1411221399603b80791cca3a82756c6451f7939967c48ead02ca39927eec74d0e853a867508f049f7f01dc03c8f031cae059c74f4fbd859e198c7d8c6c10fe91a9e0ec86a69f43176c4584f9f8a2a138a390c03100b61c842d44f9d91f612d448b4f9b8caa19da7c5c021017604d26b9cd7308cd348631c8d209d433a840b38e589f1305740af8e3e9cd305947344f818502079410b4f7f9ec607747b9c5ad03f53d8e13d90d4958f2b84567836f158d3d7e21590649e7f176c2f8876f101a3c3279ec5db04561fec8c882fe83db07ac0f6863695870d545614f3781e63692799c075083e1c6a798c0cf01b236c2796c3ed07f63a2a78fc1a102a13c3632386949e0f03a477cc19b018d3bd6074819d018d3bbe7e983b51fbd3afe76183b51d7d3bae21683ac9dd309e411c4ee784b208ea772d0270cc93b86187832a9db7116424f83610c6d3b5622990a29da715942bc4ed1809e0512760c3f307da390275ed1e309c50b460708e4485970b2c30c82d09d7700c41f980849d6b0ee41da8ef49d5f09f41564e9984fa0c8274bc7b110013a3e06b84191b4939e603d8283018d2d761db846516ba016a737c0ef01e638ca5aecb5d021936960298da49c53013c0164e278ade196c31b4e15818a02e410b801d00c937fe2488df788560eb26bbc4251aed37760c6913d025937260d082830631371625e84c3072909961328dab81c602726d4c34702f21a3a6d3d00f202a1a5a6d1c50d012e061a6d0c27d0645367e80986929b3b158c2bd47c18f821ed26cdc5470f62204a6cbc787101d365634f868e9b23140c3474d8f8a06341a6c6c50308f9360e153834a9aff03dc0a84d7b8c461a3a6bcc309060535de1ae83a88737179c34743938726007c1cd4d758d361a3a6b9c78b100135c634e868e9adb14546b5c4ed0a8d35a63f58cee9acf1e143db85790c36119a6b2c51d09d1358e2f1868e9ac30e342414d5f88a612026aec3890909356e35285569aaf1a842b04d558fca1f442e84d5388a611fa397c7cb0e5d35463f586689a9f12942ab4d4d8d421a3a6a5c6a5038e0d1a68bc51509c91ebe68b87ae9a931fcc3314d4585060c7a6a1c3790ece1de26a0c6a30d1d34fe8ee84690c2e198a699c38d0e7d346e08c8482855313e468d42a185420aa2682c4ef1a0934c68f6832a9a4707140df80c69a4347843314d1b80e201bc18881b302d5345e8ee86629a0f1a94347430785620c1a682c44b09cd340e14191be99ff01dc07080c699e30d548c74cc38092026a405c3e707d20d5c0ea41538856065c24d8153038a14aa403d1050da11f8e28381868abf00f404d45598abe1a2c2ac471f82060542385c04320811bfe0cf81348db303dc0cb816d02a11ad60fd82b7058d0c9e1aa84a1064d169e068803907f6021a2b9c02901f203ec1d7854f8b46169c31b43698ae618da19ccef708363be2196c50b0d1d0b7e16a82df063b0d841af8636828f14142054011828e004419c8df701ae3e72008c147063a032c06b8e93063a153c008431d828e00441968dd5063a396c0688f2c865b051c1b48011065a1c7a328c45308f90f360cd9158865b032419686511b7603341e68ddc8ca3083432880cd01b63a4a328ce6701a23d5a196c057065a38221e6ce0921fa201c6e442498f8a1e6427041b5867e1a3a0a3c369002206d41e68249028e3e2a244c27d01d20cdc1564235889613820a3c80b028e483c7734147828e0cc413e91f31cf23e7478a816501e21224038805503223384164820107e23cf411a8241055a188605a831887e309f43284147866209f478a8d6d051e188475d92091dce0644079832d1cf200c402c8d050d8a1b1c16483f123061ad40418085028e052418585e119860c640cd8f3c8d6b0cc40ad815f1e7a03a469146a98a2606da310cf1501e200cc02c86c7045e18846788e788c4300cc02c86c7045e3c5407886b5021508d601887e3010608d48b3448980621bfa1e6c1b51e2a00446fb82491f1609f407383311a36472c18e82ad1dce3aec73c820d04820644079803702ca3cf404186d50da21b5c244913b07e21c3c0d48129029206dc2898f9e84c70f140324249836a3e4a0edc6a3068d06d61b48055002201cc0ec827303b6092413e81b504c6396c0188f2106620f347838f2d0e16016c362920f0c0e3b6c799818d0c410f3672d803101d20ab4120870b0462340c02d4263836a0cb479041b584fa002c13981d9036a06240c581930d521b647a38fdb1d0603a419b82ad0482098c30583cd0d1e056c2a581d08db306d40c4827d06621b646838cfe8db30cc40da818b0322)) (q (ReplayFast.packedGroup 6 0x171c7b8424b9ce200461a08011114a02f400c8023042a21e412582051ee622f2125c88b00fa01dc00c807b00463d747368f69048a3d8430481fb0b16103c7b58f6707da22da008c0110496208443f881706821a9441580bf017601e441881410a663c94176822b0a3a240a176c07b00f23c3a125c01110fe092c1a088a110da221403b807911e202043d689128023092c008834110460ac417683051226228403b8079105e34bc436482f91e201dc03c80810f5b050472b43059232248448984ed1142176c115850912260c2c03b8079060a0504687886c85db092c00888fd05da246427a88a1104601f403b85e508221434489886d0282242c490454589ea18f475c42ed849600441a082ed0b760064295c02303f50bb647888fd1232009400c884d11c100461a08077004a006434f891d00220bb4295882f1f36393425288b1072a151447b88dd120e23a4277844b06da119c74087830f2a13841f98fd08a8b0d0434f882f1c9a247400882ed0a56009400c8f9b11620e542a2830b112a224441a88928a8b0d0434f882f1c9a247400882ed0a56009400c8f9b11620e542528ea10a8a212c41a8893202a1eb4473484b9122235c42987ad8896212a2a2c89511a623d44718853086e13b42a287ad1b0e1dba417c91d105d214e2ea903510e9212e27a863d00ee01e44318801035a1e2c0bf810908d114ae34f80bf017601dc03d80790a16336c0c188970a563a247c882451f9a0cdc7d642ed802224741a0869f05da336c435885e85db004448e869f0682226c425886710be0c2c7cd8e4d094a216c27a863d1096237c176885300fa01dc0128019086e215c2dc85e50732103a44dc0bd017602cc0108019039a047c1918e6490d702fc05d807911fe14ac69f4011923a0d04486889b10621a7c477807d00f201ec00880bb0166008400c84df122e073408f8fbf10d5226e34f889b1222245e66d882e9223208411580bb0166008400c81cd023e398428a886691371a7c05d80b30042006444d88ff19b6073408f8e9c921b3944286850b09d60d042d980bd017601f41918fc71222245c44d88f5121a0c2c74bc63d1e7d245e1ea851511d1244648b85151221394634f8ea10d1e0d0405e80bb0c120c8c1a24e4d898e3e6a6c7cd8f1ca20fb47264d8f87e60fd477948b18a1a22c248ec487068202fc05e80bb0a560c8c48e8fcc9a7f0504792491d8a2e147448348ef817a008c10a48b180fa01dc45883c9081922c603e8077004a00642dc8399081922ae31a82c690c73a5c2a3484d872a20d621b836d1fa120ae2628f9a84970d04410882b106a092c431884c910b141483348639156050403d80791e1e08ac458424b9d420d04410882b106a2214431891d0496363c483424b8c7201dc03d807909e60504158830b1e1e395c12588ee923b20844158835110a218c158830b0c72175441884f3028223be34087550601218e43388630a06237c322830b0c72419c42b84f123c92216410882b068220d448e88850c7223bc69f8eb909fe419c4714eb985623e2269fc22b0bb60ac418580770042006403d84fd060a39cc0b2811f1d7123be410882b068220d448e888500ee01e483388ef010234fc72b491f823e0b1a442c85b110a419c42b4885856218e427d8884923b208483d882110560d0441a891d0a0a23bc69f9054923b13ac43389070282245c485c2b10616176c817483590fe20d2416c78b08cd20ae410882b105a39ac40b48df8bb621aa416c82311be20b427a84ed11e920b641684b5061618e403e8077201e1fac3b785d50bc2405447dc50d0821237e411885b09ea0ac431c88859f1221aa43ac5e1202920ae4118341104221d431c84f9061620ac2ef86810eaa0ac41808141106120ae32284f90a6a0c2c31c88850ede1fac33184b9095e20ac15884f91f1120ae252815b00ee01e47ce890311be114c69f90c31056395a442c07d00ee17542f085db202a221447d8509071a104a442c535017e02ec03c890b0a5e050428a8f2490eb13e4410830b0c720d0425a88751046191433187eb0ede176c2ef891c90eb12d427c815b10ea0c2c31c88851f424122442c0bd00460854185863900f2403c3f5876f0bb616b448f8d3f040a3c2a43ac4f9096a0c2c31c88850ede1fac8078874910b176c4424e9f9d563a7c0af8e3ca0ab01f403b80791cae3c841f98f2286830d0482a50678bca40b282cc6810eaa441a44fc5d9113d415673888209d6f132423e4e7180ee01ec1538fea904f1a3413443418682209a735c07700f234be2858d0f8236061243fc07700f234ba43ec503097a354a423c7a723b520ae04088ee86830bdc421807700f601e4415834120b2343c4238e6b1cc23fe4284887f10fa05040408e549cd7211c1998eb720a9343e03d80bd0046085405d80b300ee0b146879089067a0ccc0e690550a0a34fc833909b010239c46da821f1cd5426e03e807b1f26218a844ce61109a21ac83dc2b109d641c631c8f889a1f02cc6875031851e18321a0c2411d420d04818505580f601e47884eb7828221fa738c07700f639c40b28eb686830d04347801900464152818c2f7108620ac818506790ae05044735031a0624166115883ca0ab178c0fd5031858a398440b502f84560c12816c07d00ee1042754c5650af53a7643189110456398603d8e9d1cc2) (q (ReplayFast.packedGroup 6 0x14e48564bf5a40e2fd427f8a5ea40f13dc27c8a58a40b13fc50f5203809e012c2415201852a40ea8aacb3909da2cea542c5e722a92a0e54184ed09e62a12541cc7b09f22a0a818c5ef2061421e84386689dcb175c7728ed290a7177c3b7482d86e2214c41687bca3d313f48f451fd89de13ec62d51f7a36a0f9a8fac4ef09ea32a28f5c4b306e2119a8f4c4ef09ea2a523d9c7b30eb9476e2f886470d2515e62258578a3b313bc27d84f518b1475e0708098a3a7176c58b51d18a0a155a8e6c4fb0fc935ce2b1864120511dd632d82ea8da703a436982ac8af318f46b9440188021dd42bc51cb8bde18328e4c04701410d961b18364a37f175c8df51b5818a02e48da51c78ace17c42e551c1a382177c2ee8b34a3832d5c2f08c6ca37f176c2ec8b30a36b0ab48d251b3808e026a8d8c1b30ee146be2ec85d718c546a62ec85d718dd469e8138668a34b10a4306519d8bba21b28cdc5d70edd466682e857aa32f0a2c306488b8aca175c4455195896227028c7c1b313f946260a08a70a30f192428e917ca30b12e44e0432181860c828bfc1b312791ebe3d785469a3714241c78d1aa2f706cc8ae5177804e00a411f80c507d145c606080c322e145d60d0831ea2e704f40c15119870e24623cdc64b0d29184684b8d048c1f1e2c3de45d188520a148b844e7a232183c30885d10f36139a88cc7fb1aaa1e5488c5171847e45b601583e8a203456c40747cf8c7e44043e74c29895e12e461444e18896138284ac44b09c218fc84a516b88b618da64fc51d193d45a67778e0ca12b425433251678182074a85ed0bd0cc5174e2b385f10ba5458e28b8546a2c3133c2ab47c58e9e0ac43e2515d9a62403a8add1dd19dd45660cb80c6a2ab0a9c81751538ede35a26eec0531bb945462b2914f8c7e40a289ec63b227930e625984b5094e30e28a5c4b3094e26ea8a4c4af13b1451e2f88bd2a28b441c8a0d1df0d2944f62eb85651aa9369e3258da6821f00ec087509b81ae426a89cc0e500d1113e342844ea25b037414f512b81a606da2b9c42d0ae502c603b80b08d57015435548538bae214a69cc0d11a713c1e13e8f069acb11346b24d1789da345a1e6c0e107991f9e06887e68fdb036c3f64eb78a063ada169c1e705a50966027825887b310641ec4fcd83463f32892c1a302a13e760718f9c9ccb00dc73249198a1a24626c1c6a31b05448e0cc8136a243175c7694f3181aa3cc2402c1a910091bfe07e86fe8b53032c2d4511f80e201d48a4511782ae00a488e80c307d206840a64fa18b323e82415c69d1055227e2f0889e84bf101c12f9117013a007400f8239018a0f9288cc61b09cd445e05b80b9047200ac1f2511588561244678510d8992155a880d1dd0cc943fe0e3884ca1fb132c33b50f986ce363287bc4bf08f943ce2ef8d9ca1df09ec10d410f88ca043a169c2d3043143a60ee8218a1c710bc784c1a90a5d39a6498892d096e24fa72ece5d1cd23c22867c50308fd43264ed84f3126143060748558a153197432d83aaa147197425082eaa1430dcc1b88ac4a13f126c86740b181be02c284dc3b90a86110a2afc0df0abd423e01f904684b309642c5908983be07ea83dc1a31afd419e31b835920ab15c40164d2f8c7e34ba817c6a30c190f661a783ed07b140562cd88d69fd304148684fcd884e14ba7e3c0fd20e53efe2f382ac9f5b141c350839a9f4318943158631217e09ec10b4f9d84b63e4602480989ee701a403380b9003e0e9a79fc5dd0af121b6320856310da199279bc5dd20513bce28484829d7304a4379822f021d3a86277844b08cd3a760c680d91b4939760b3815d1cb93526313863505dd1e3e7f48fdb0b8e3e42246c643091a1e3c6a44e6582ce3992355c07303b21aaa732c0cd01091b9e01d86e69cc314446e64df184de09cc6f84e51a06e14342414dcd8d4215726e0c22b20151afe35f86689b7f035410f826f0e363694362800500b136c60ec86e49b5f09cc8b64d9fa17a33ba6b3d1a3041535860ac8cc69a7f388c1fa8dbc9a5f198c6cf87e89a4f15942eb857a8ff301c43fc4d0f8ac615e2679c5091aa5248622985091ac1247631f8692923317b404b84148e7f142c39f491783223cda489c9131b8236b40af8dbe9227244c6d881651b99244e0b3815d1b5d24462ef857e921b13b48be490b8bd61a3a481c44908cd23fe679829a91fb1d9c1bb412f8422442c09747ab9b3e1eaa47bd0a711eb0ca4477c7631029238e12c82ac879f0f3c03448a583224282373c0d10326059426f8d390dce2292470cd270ef5225601e88948797010c1e548df803e0094015900d0901237683083a891af10b41d448d38b42435245ec0c30172074a45bc0b9016e1802458c35707c9229607881650291228685f821491370644079812e912f014c0ca91da86cb0d9431b489581be01923abc2310e5a1d5c2fd4847908e17ea448c63708520d941f2488b8fca1f442e5479b8fa21e6a442c13705dd21e610b8023018d21b63f587b70af121ae27982b10282423a433c45310bf197431b484b8bba212a42dc03f00cd215e22a839690a70dc4769484d8a0e1572425c36f0af120d60cd8e78905f0dc46b348238d1a060c0c0804501391dd63ba87bc89c313b428a84e0904317b404b8268902f177c187829504ad1eb62f88590860b0814176cf5d1ed2) (ReplayFast.packedGroup 6 0x13763a6873d09ba0c02995cb4b0be22d22994c287042d4c9e1458600a64b10ac1d4414f829e4c9c0c0530ba616162c2d685e326494c9e0cc8106a617011c98581f70b5a027405c83a8a60747ec7709302a6470c24883485f856a217a38ac71505c94c2e2f1858b0b5a4c949918c0503ee007c2f180290b5a02743c480b501c6344c86888b70c1a1a2c80d82c5261630cc187863925ae176c8a953238bc607dc2c585ad26464c962868d7708154c8e00f8029013a02d407080e31a2622dc868860d0d16060416284db1f954c868d283e696e72da45b684b516e54c7681c930726394c7e32d92fd0c6d4c7608882c6a637178412b531981de06346d2531786aa237298ac355260d49169239244a62712e45d0531185d64c3e0808636a61b19748b5530b89b64c047e55309822200b2983c2b7057200b297ec2bb25f9181630292f90d1d4c1606183a8a6072c2c2f88b0ca6034b6461952ff96a614545a652fd857a00b297dc289042d4be6863814ca5ef26e425a89be9b7f01546df52f589ee10dc2a44c9b8a2e326a979c3090d2e477c1815147a28e2f521fec5d907f94b9e184915ca4e3197422d82bd0c6d4276285900d005a044c23f4d4d8a0e3532609c789213a304a8a5c09711f5450631a82e698730c248a08302980b30e45f78c050966304a61ccc39096e12d45f3509da5e64b9a5ebd27113e614744f44bc5a29642725dcc17b0d1d2eae5e28bd117722f5c3cc8baaa5e7303c28a8c12a5e31d1440752ef8a0e35c2976c0f901f618da5c1c63f17054bae0e9817ea5d30ac4841c20521054b9e5fe8c0f180a1e645f752e58cea3f42971c43706da12cc8005101a2022472970c9db0956279a96fc63f1dc94b7631f863b1dca118c8a952db93c612ac4f752d3a5a62792405c80b20a521c6208880b90160f8443852d992ce12dc4b152d793c612dc4e249d9896e276296ac3711da54b4e4e384a913e14b4628383852186121422a92d10d121054205817710e21562968c5070ac2155c0bb88710819400e1ea9002a59f27ec27889d68c4302dc31052cd86aa0eaa2e5c5650b954b2e08d9284a59318fc75452c78a22429a962c1c70a0e4b0e2618d56a58314442ac52bf8a0e49ba95ec4cf1aad495692a87faa4d749ac12b4b838c92192c5c152bb85ee0d1a95cc8ef0d294ade05c8532a56b0dbc4884ca589de3292959c50b08fd4ac625789eaa55f12d44ef52ad8d4642341a54fd589e23f52955c6590c6e41562b79054a55317941c2840aa54f489401652a58c8a4a6a951c37f09054a860278397253f00ac0fd50678cb2419a94ec61f09c51c463c08710a4ff49fc309529b8aca175c81450bd8c7e42f28d3d1a70af54a6627a8adca087470c821880ea52f120c94ac3670afd34761878d1c9d53175c7545293895e279a948c4bf1aa54a3e0278226a51b179420a528b8e621d6a8f1c4f50a2a3e7c8f190a6a51314544fd5027a3e210f2754c663204e3aa2943c4ab13d14a1617c82c69a4b0c3c6928ee0a4f30bcc93c4ebd8c92113428e8ebd0d2d4a0e28e90a6a50301f4063527f827a060293ec76d0f7949ee2608d529b37366c34b527982360b1a93bc3731da549d6286926e8f571eac2a3527389ea4552938c5150a2e279a937c5e51ae949b62b285cc9da74174769425584aa49ae39a87bea4d313d42768c7ca4cf13d42768c2aa4cb03940c34591840a16428e0c359072d46fe8df91c08c1f0dcc750860f0afd498e08484a508d13ffe251852f885614ba748c36d20023ffc1f98e90a13b42744dc52618a22367a929d253137d497e22c9038a4bb109c1f3525b88b218da92cc3d106ce102a92bc2f3217149563ca84e2a4a712a44f4509d895a27623ccc36d086e12cc84e8ea08f0f1e643c38ea0a4a3406c8ecc0490309347614a88f698931dbc68e46998ede203434c4789a3b231221fec44b07aa12cc1b6843708ce0ff43b987888af30db42bc524f86da3a8259fd24f0bc2176459f524f98a2176c595501b83020614070809c98f7112c80d4c4998f613dc2768c4898f7312c2788c7aa47348e42ec85db16593e7e2258f9ea49b49342ec85db165d493663385e116a1492e25a84b7137d31e627a84ef195530e661c8c0098ef0a541944c3989722f8a61ac4f509de301a619ca03138e12cc4f24c29986a30e46148c32986b31dc61a8c78994713b46414c7798ee322c2588c2c986b12ac25b8c3498f331142548ca2986731e42568c32a493066c0c05247895e12e44dd5245937e12c44f44e8f80ea3a3a921c9ef07aa272a920c4f709da273291fc181030a03840e943d7821a0f5c0db4fd58ff61e5480d4b5f96be17642ed8b3696bf2d7c2f08c729d133f6c7ea83f51d1148ee0e18348a4732d2c2f08c5ea46f178c6ba48f591ea1a5291ac453098211f2919c42d074d48c627a84ed190148be27c84f714f948b61ab83e2a457011404c522989f213b454d522789ee13b462d52258cb615c431b5223808a038c04c52218a3a14546514aa3a44232ac2798aa2a44313b427c8a9ca43f1424049838f0829487663184f11949486e2768a1ca433176c5a34a5f94ba13b452f4c9d8a3a3272909c47d06ce3b92907d0270cc548361ab920b809a0e5a3e7c7cf238d481e31c9048a3a7196431b50ad8bae474a2a0d0ad0a8214dc857d0af065542b6807915d0fd2)))) (q (q (ReplayFast.packedGroup 6 0x197492d4739916e1832302c1f9263915e63c384e083e316b40f843fd830e060c0888578854b0ad471341f187fa12945ea85e303e2046c23f862d1a9a3bba0f8c3fd094a2f5439c85e3054a18140f88c328c0b1a84438855683e30ff45ea81f10e72301467787eb0fea1d343b18bd2854b0ff40f887390bc6181461986a11a9a07e48fb8067029a1b245d582a50e5518165ea81f10bc63b3435086049d9b0ff40f88fba97a72f4c0d691fb1d992f4e0c1813d2602492c96b8bd3045635e27ddcc050f1218e4980924b061e454c2f089c89f1f08ac12843fd8b5a0ff27bec45320cd0ff62f183fd0d4207c439c8f7d03aa414c1c091b507d13df62f183fd0d422f540f88605a3ee181279ec72b054a1b22609d321029918162f186a10c0a304c3064f2b8bc213ec90043fd87fa16b4777cbd502363a1c39c818703e222f41d44eaf88ae40e2743c38318a711542414c138c162eac0a6868e975f19648b543fd97aa1ce42f1858b082a0ff22bcc07900590ff60f88baf18a6304c1fe857898d3066c68981d298a731a464584f718a531a627a84fb18d138960c28e0d830e33f60cb90d0975f178c5ea873919fa162c2098b3703e216b430284db175e0b1442d8fd91fa63e3c7438fe71c1a0fd42e38eef18492ebe39c8bd509b6178c67e858b082607c42d686050cd21fcc3d88187035a1e247958baf0a8d33f65ea87390bc633f42c5841499fb1ce45ea81f107c600a426d83e7018a030c18f8cfc9c3f01f479e4cfd9f96434467e4d9989ea152269cc0b3017a0ab2699c0e903a51866062861897ab16b40f8868b0a0e34cc2f18bd5117a183445b91670c0134ce2838bd503e203a45d881d299cb010c0334bd583e2141c286850b09d62f5460285ad19ca30ca5eacbd50a16141c28684eb1c3d2f562f18bd50d861a2c8e54ce599de1fd43b18639202e367c981853d249a451c1849152996f067c09b4bd58a1a141c28584eb03e22f5465b4cbf8b5a3d8a65bccbf09b62eac7e54bd583e22ec4285850d0a0e13ac3438739057e0b140bf90d10b060be49868e1f17ae367a5d8c0c122352eae6898eae8e3322dc38c461981720ab20f8c7390d4607c428381c70c3107c635187390bc607c4285868f17560a9c89887ce97571a8c2f1850b0d1e18b430c81c300d21b2459f872b054a05346999320854b2abc15282450e452cfe89381aa964b00e469c41f18d461ce42f181f10d1e07dc351861909b62c941068ccb0e561b2498082450e462cde0ef823c964b449c3e7d077029918660c18187236e48f20f8c7390bc6186415381f104d208fc1428a848c331f3c0bc81bd0a1a13ac35185e31efa18641a290b919c918662f186a30b1616b426d820d06660bc48748619260230cc31c924b17a62cfc18591528c332c9430c8bab1fdd186659b8cb71b321862592d3210cd21fc43e3860d0bde34bc7dd924d164a2af45ea8bb11c4a2f227ddc63f0c72145491c900522a60c2c5b18bcd15762f3c2b385909efb1f3c26d850d09d60cf419b8fcb197f4c04619924b197e2f4a70fca0307fb283c4fd89e5138e0ff44eb47cf83ee143427586a30e72178c3e78c332602492c5e98cbf06960d2416282f102fe0684672d197064532fe1858639051e4b5c59f822b20492f4e70f8bbe8f9f143427586a30e722f4c1a587cf0b1632fa3e7c4db0f9d2ebe31c851524722ebc802830b20912f4e28684eb058a0bc40bf84db027a2f4c50189fb13ca478c4c64cbf89b6280c4f289c725c6275a5e9c6a30bc618fc33487e920262f4c19891cb0d292f4e35183490f9f16b43038cbf249a2c946728bd317aa0f443e74e2587aa3df4712821f1f75401659c8b2325c62cb2801c183030e01e499980f7236e01340a68f3d86ae00b2795d24d164a3392766ce1f174a12dc5df4e1f896a4c4a592c6390cd241243f5878506162cec5978b25249e2d12672cbb11792451c8018bd4996f2f4465b8c830a8a2e2265fc6390d86367c28a9239265641241858bcf0be22f325d7cbaf179e2e8c5e684370be24012622d32705164632590c0ef02511ce62f1807716421a8c6228739038e353487f852d09ae149c292908d255a0d2481782f105160c8a622c5e30a16046c347862d0b16120a39ccb210d4622542f1804703ee31140e181bd02ee05ec26d809d0d1e332c81b86230c5e479c61482c71ffe0ccc19e8739029a00a48d283e8988b07cc0fb80470d46178c622868f047a1c8c26d8ccb18664c0496b822b197e1bba66cc99b096a265265fc6a30bc61a3c162858b0dd61f7c2328994988b1a8c03b850d013a02dc05a80b901c64ab466c83489757322c634836d18892d7e7aa8f791c3e3edc7668ce51e5518665af8b370a2a2eac185917d0c32191c79e8cbea5ff22dc8174b41850608fa59bcb37169a2d0497f930aa66b171c11853338056009c868911101864cc61f4814c9643178c2c58b210a16046c24184850c5a114c6a684d896a70bac17381a5026d15e65a9830f0af14cb692f885e8af31e246348c45191632ac2f08578a4bf4c3492f530b8f322ca27d5c30f18ed30c67068fab043e3db2590c58b0b5a22542f181f726161a846a681f903e608f43918b21058a1bba590ccc90fbe1bac9968ccb076611945d08c3104562c82996c507265a071404e840b265f0f4466b532d9bfe213295bc0b5256d) (ReplayFast.packedGroup 6 0x2d475383a8833f067c9f28e37040e080c71f90e727bd067e2c680c3033e4fc65618e40833f39149f28e3700aa062401a91b527e21b1410291050e3601c40068e33024e067c71843cf9b5a02d41e753f5816a01a29f9c423083e392c721835d2029439e873805ea7e34f9471b8055031243ac9f7c07127db38cc0d08e3e83db07b411f53eb81b203549f4ce35041a36b29efc1a503424f7c71853e7a78a38fa9f2c0c111a54f8e2818482a7c3107472253df99c238ca9eec42d075d4f6e3c086fa8dc703a437153d988320d3c1ed53d78c0e38ea885c28b202a10b401280c6825f0034007812e91370844885889aa7ab38c40c88e330cb2031405e8ceb0746416c016810320c94f4e0328daca61f03fc9874531a1ce04b2149c781052614c29e8c3c70b4238541d453cf81ce031a714c3591c514d96135826d04de09c471c8e3726ca392a9e6c3311c794f2e20e8e4a80bb035c02e53c981ba110a9e3c2dd1c791d5e13a875686c7109c1b153c585ae38f26d8c0731b614f0e16493c19c724efe6e48e328dcb09bc02a86e52302075c0ec8241046e38e29decfc71c794bde1268e3ea1f74bdc71a90fb1c7d4bde0c586ff1c65492e1df9014904717944114c3398664bdc92584b913b94eee4988937096a24fa9dcd0b91d3f012c08f43f787ee3a7a9dbc497091e18da9dac49b093e42fa9d9c5630b254ec6286840a9d973b047654ecfa7623b3c1fa8e44a7630fec1f68e4291c3035c4709346a75f03bc45253ad883a34da390c0cb0e414eae1f693470b8e4ea63bc90b307b54d1e1f693468d53064483487030e1e04a435481489a6f035c69b53a7a3e210fa9d2c1a322394e8e32392b8a3a7254c4a381b31245424e10b82eea0170c441848a48902f05a440b4d979b2e3a827eac5d91fa93a9622991d284a71ccc1294e5d889212ac23444138bd2104a6c8d00f2126402a6abc6a11b21241e72e8ea491d313246ab44138a120e3420948e7920e23a427688e6920f13c427b8906a7431324867539f8ec647ea445c63b11154e7605e80bb063d3fae03b807b1fd5138e22684e29cbf059472f4def83ee34e26f1cde30b8e37ba9cdc15f036d4e6623c8398a72f35dc20852298bce35d2907c5d909fe1dba603d20f2241293e5278bc909f22932527c4f309da293a52fca5f09f213cc6034ca9a4522a842798ca8a5734ae48fd5395862613e43b7539386a20d2a9c8c0ef032a04a2402c33310094e3e2c982cb271b1b043e4538b8ac60d6a9c4c0d723693b4e2eb8ed29a6319146985387896a27fa876c0dd21d94e1632d82ee8b23193c2c85383892233521b1c36307d14b9617382eb034a4c4443381369f1f0c2c7c75001a5ca4002348c01d0d214e0602280a09f6f0ed47db537f8a120e3423e4fd99fb200b2824c42f20913ec6322937d1f6233ba9bec20523ed4de606a80d901ba377a9b8c53f03713d0606b80d31e81247628a891ca25b059c01b80cd0106178473243d781de06341eb4eef8a164ce201ec03d1ddd3fee998835702993c0e026847c8f1b240c224878c9a4b0ac417f43f9889a3fea1fbd3791e064dc214dc00901ae017436787810d9a1ae420e912d25d60a6c84d83f907ee34929bdc50b090543de22990f6a6f3059c9b84e5382ce057472951418c4e45029bbc285047d4dd62848484a6e718f427e876e9d63069c2994e9b9d3638da753c01f00c93a967238ea502be3ac274dce9b02be3a9a9b8ce6302ba395a781c1651e054dbe0128396a6db03cc094536b83da08e29b4c1a122394d9e21388b0a6cb07942ce536383da08da9b0c5990c6d4d7e88b8568a6bb00c402d535b810225d29acc01b26b1395603980711ca943b613890ed22594d6601483968ed71dac36d535794de145453653558d3a15829a9c0b700c14d4691f8199030132de07e8cb6a69f10941ae83aea69b17249a5c2b505e2012c1635349834a04ea6b5c5131ad54d1e20c843ea68b140c350910ca687046c85c53418c8217c4349533f86220caa99ec6350c52128a89ac96d096a259a3d1c523029244d43d15279856a49e299dc50908294ce6806847c90231f1c40853378bde2a12995c2f121714c76186876ea62718e418684ff22a54c362b287bb0af54c2e3518348a12f425c2715303997a17746395301832e0542975c0dd087d00560288014a5c7168456152ad832a122c590512b8a7a063c8954b5d80662d7219dc33b0d1d4aa62328376a4db007c1f2525b81aa0172927c6cb00b5493647791faa47b13dc3b752398ac63cda910c4fd1a4147de15882cca2c314148b0512d84e244b22e5c5d70b9547a62eb926ca3cf142495450ff8d4a43fa541d1e9150502c60d480b0879b0ccc1e6513781ea448a452c053226d1ffe0c588a4886b106421a440f80e21ffa206c40f0d1a10328f1c18d164146d61da803500b5245e038891690a718ec429516b8c761dba8b3c13d0236060235bc4f10d6d42060269081023d451e01f8064a2371edc2bf5067809a0e52698cd310cc9412613f8ef48a8f06cc27c8546a06f1454853441380ee01f420950258262401699284a29fcf04c41754fd9a5fa4c327e9c2db0c6d3eee03c8077016602ec9754eef81be0272312c6330c4a0ba23f1c1c70fc53b36288855a83e307dc0f84c9b8bfe08fa5eac0b722cd2f4e9108c9b195521c60cd817e8f0f)) (q (ReplayFast.packedGroup 6 0xee410f88e11c861b3c3c086cd0d721b1488283b9043e09bc9f5819f084a35dc9a78ac3090e39049d48e49094238c471f829f064a029c0828d2d02590416057820e814f00d436291130d8e0ee410f826f27d601446748283051638e4725807319c6107438d829b02461aaa052c355249500560c78f32801f34ec6d6812b0b1a029c16480151c624ef4014802119d6082471b8e3f1c7a003c0528195031a06447248e351c6610ac1998103020a37247838e391c76076410f820b22261b1468c805e801f029c1048e371c7a38fc69d8dad02a604ac2c682c9277a067c108800f053238ea007d3bd27d6054c095858d1a7636b410f8db11c72029c71f82c90dca003c0388325277d003e9f586e5053e003c6b3873a842309f41418e3b1c724fac10f8db08413168409541538256391420e859b1c9504ae722802902560ea41d88ea7041236b40a980af077e39048da86cf0f0210fc1f590791d9d083e01a8ea711c210fc1e78e4282a700a409583af002a08246d68ea7090e38c4076812902a641a420e86cb27ae392a104c02902564fb20a9c02902560ea41d883af090e005471893bd01da04a46d290690006493a095c0151c624ef40768417085610947248e431c8a065403a8ea71b4a391475380151c62014c20b842b1c9206549de84251c8601d438d86c50052121c24583ab1c8e0ef41e28e41236a36b2053c0a70856392400a8e31082e06547228ea701da4ef42128e4300ea2292053ce450052029c1d4858d074e4ef475381531c92124472388cd1b5a082409583b91c761be4834820f0d7a1b2c71b805b000e0842104c029014e0e9c0a98e490922391c9de812b0df241a435e83b90d960f7c1048e3682a73a9c01480a7075216341d3845b090e005471893bd01da33ac0ca841b232601c40978e331c6e040c2d540a782a641a436582931b5a029c71b820f1c7639141efd3eb236a4b8c720420f804e167413d83de814f0a4c6d6815320d21b2c37c86bd07624ef4104820f1c76029c2ce429382a61bec3c0820d07820f1471a8e451c8e1fb471d859d266a4f2a107c3bf1cde3912104c21f24b6001c1044153876200547188e3f26c202940578195031a16747248e351c7608346d681531c6e087c095820f1c8904ae00a8e3101da121c095420fa77a00a40cf83af0b1a083c149871c82a70a1c0a95361802a38c407681268b3b07f400a8e31277a03b40148021033e33ac06393cf019203a46d68e35031a049c452906900e2000c3658e3300b6040c0828d1882a700840cf80c7002a38c40138ceb032a06340c88e491c6a38cc0a981030b56085a1efd3e10b3a392a00ad3dd002a392c1458e3e85bb074c71a4015a7ba005471d81fd84fa38fa00ac0151c6e38f407f8101004e0b749b08218802b4f7405b801b002a087c0fe8dac802b4fac9f493dd018a4ef401493e51c92108c00a8dad07be16349f6c3c707510f7e9f58db11c720a0c71f4015a7d203f47198071277a4f74062810101fe00a46758d1907be00542c6803527e14f969ee810101fe00a406293e4a7d34f7406280fd1c66040407f8029032639249f2cceb0942418c1d753dd9c7e067c19182d91c794f4e20d8e448b5716942d58636a6c333ac0cf813b0cb24d829ded3bd04d6009c10a93e7277b38dc1398e3904d6009c11f50fba1f64eb616c8e3ea7530ec429d841b1d4e1e041e7843ca5ef35dc6d6853b08363a9c1df8e41236a1b3c3c083cf0fdd0e7e0ca81931c6238cc9de8e3e83d3067c09b41e780a214ec20d8ea70e361ddc3f783cf27c9079697b8ceb276a39240f381e9276e391c29d8e4b03ca38e4015801d073e0ea497183b11c8241dc35dc41d1c863b3c9f285c7069e4ea21cfce4b1c7209d40398ea7017210941cf8e430b8e4f4c290c53b083a01441dc8c3f0886148435d52f780560ebc9a793dd0756390c725842b1c92105c97b503f831e40fa97bc3c3078e0efc7238dad1c823b0429d834f0fde1de485983db03be171c71c525b843e496a3f6c3b125ee1fb472452f79c82150c1e392f71b5a392c01a93aca5ef0ec42a181ad1d4e10b414783c70b362b0c6d680eb1c8246d4367878127ca01f497b53e59d4e390c767841908794cd6216819f04fe4f3c00c907ea63f034c02d491784ea4cd2466c917003e41fc71d9365041a38d406c835d1c8601d41aa8e41005239142068ecf083241f47238543076610f446687770e36062c71f91111c65245e99289170b4238da48bc42b074e1284718849b090e4c940cf8ceb1c8a4f9475385970b36392c13b89171c6638fc020807900ca4c7c86e53e59c8a107480a8e4a833f4f946d6819f07624fd29f2c19f0762391475393e51c6e030c1dc83b51c8e39045618cf1222a166c24384991c92392c71893f304ee245c9f6419f9c8a067c20d8e49035238fa9ebd24b1cdf46d472043cf87d641e20cfce4503124fa471a8e3f034a06840d48e311cde39240cf8e47091604a49eb86fa833f0f3c9f7819ea7af1e043f6419fa7ca38dc9fc8e4b033e09bc9eb419fa7f2392c7228ea7033e4f9471b818907be087c9eb53f99c8a3a9c9f28e3700aa0624061827722ca467c8da805b1c8200bc0028355077e162c1d387a1072e121c6798da527ef126471853e9833638fa9efce3b21cf181c7254ea781ae036c9f4419f8b1a067c6d683c70186) (q (ReplayFast.packedGroup 6 0x43c499582ac801f41dc2064007800e049471b826f04ee4f7a003c05d000e003c00a82d1083610747248e4b1c7a201471f4015825e0054075805c802b001c9f090e6801f001c05780151c62017406480b9025e36b41648e45083a10647258e4306ba166c92583af1c82121c29891b4800f38fc0038e37278a04aa003c00f00ba03240538e3b033e0c94673800f00ba03240978dad00b2054c0018006833f38fc02e80b7033e0c7a0a9c05d002a38c40c68e3505a2065472480c9025e36b48da805f1c820ee488a8e46800f029c71d800f002a38c402e80c9017204bc6d680510e3645948758dbf0d8a468c003848700be082c1d88cfa814f003c71f80151c620174064812f1b5a03a471a818d221238f41648331014e01cc03893c0814f0054718805d01d238d40c68e45019202e40978dad00a21c6c87586c5000a00d41218da51c82391c2438cf0801f38fc00a8e3100ba032405c812f1b5a014410f8e3b1c7a03a41988e451c6a0634053871b0d8a46d40078e41000a369424383551a69029e00a8e3100ba03a471a818d00e601c49e180a6801f017406480b9016604bc6d6800f19d646d402d8e410772162c0278e470f4219d45618cf106aa0be497e8f7c8257077402e80b70429049602e80b711a504160ee8e28814f017472280151c6203240978dad00e6003471c812704b241a472086cb2369005600a93ad1c79005605381e9002a38dc09586590249005602e80a701d238d40f484a11c92063c722841b0932391c2a1812f1b5a0ee486081050192014400a81fd07422b245b688db02a507f65768b8d106e054e100871a802b017405380e91c6a39140f484991c8e150c25090c11c920414064812f1b5a01442c692f71c86005410182071571049602e81e9016e33ac24e88a0820b1e44362805d014e03a471a8e4503d2121c064812f1b5a041472383b90a864c7c8da84bb005e390422f81238b161e82082c49903d1029e0f484991c8e04bc6d680a707723912053c1e90942392424c8e47025e36b471d80a71c6e017406481230ef6391420d853b0885029e007819f278e04d202ec27900ba10ac1cf8e4880bb04bc6d681fd02a638dc10f8279020a38c471f819f1cf238e4053805d0d8a444c6718125129d041605381e880bb029c722812f1b5a07f40a98e37043e4fac02e805f1c820ec48a640a79c8a04bc6d681fd02a638dc10f93eb033e38fc73c8e39014e16346d791130d8a041424c82431c8d04160978dad03fa054c71b821f1c8a067c71f8e791c72029c2c68daf22261b1402e8e41074209e47188191032a38cc72480790936031c02793d4814f09e4722812f1b5a07f40a98e37043e4fac0828e31032a39242488e470772017c56180a6820b391410481531c6e07f40978dad093212847238e49077214ec091877b020909e613c8e39033e09fc73c8e3e84ff04bc6d6805103fa4fac0a98e3704de1094721821f085639247998737053e0c9413c8e39033e351471f42799c8a08240fe81531c6e09bc0978dad043e4fac028819f00e636c48b2858d233e0174720835504f2235c1d48e4b018a43b41928cdf1c7d09e60978dad03fa054c71b83b10245017601a83b500b9082672293d31c9238fc20e84191c96390c03e824c83cf166c775415382a6391410482811c720a2472580c503fa4fac0978dad25c616847208d770536390a0a9c20904d60a0471c8e4500e604bc6d685a103ce054c7244211857e38a2104ce450b4208242d0819f085a21e20fece3b03fa38dc2d0812a83fb391471d819f05aa07f420e84191c96390c13f928083fb38ec8738e3b05aa067c10881fd1c85084671d821104f238e41398e451d4e04bc6d6805105a60b5413c8e3903b238f471d8211033e02bc71f827d0662031c30382ad00fa392c1208e430b8e1d5a16ac2791c7209cc0978dad1c7a39147538e3b0422014420b842b084a10b47248e431c960b4c87d81951c610b4e2e38073108d09e671e8e3b04f20cc471f4299806a0ed447042939ec643c42d6934c84233914149821104f309e447142119d4e0a4c3038e4b042238dc2c682991aee390c210807504ee04bc6d68e3903b2171c14d8e4106aa2b0c1d593250c32392412089170a424854723889727ed0a6e21083b5069e4eaa14cc3b1042238dc14986071c9609dc1e183bf1c8a390414c819f1afa38e4723829b03fb01f40fe80c6853739140cf86bb0a6a150c16e4299885610947248e4300ea079e1df8e410786391c1d8812f1b5a0e7c0f34293a79a38fa10cc0c7004a0ea2108c58d1ec5079685f8216825f04bc72583c7202a007c033412f8bde0d4471d9365041a38d41088e31031a0f1c71e81e51c6e0864039807500e238e47218e3319aa35dc243858d025e38fc1648d0284330f1c10c88cd1c9108667228ea7083a0844718805306a238ec9b2820d1c6a06341e3853f0dbe0fac10c90791c8508667228ce51d8107961e38e4519d616849e88e1505a607941b083ad0f0e08620f4c00f03d10846007819f19d638f41e380691ee604d403380b9093a0b5400f9064841f010c36e420983ca1ac20a9c42b19d6054c1d793b5042e0a1c71f415382a6391c1dc8ea700560d341aa835d1c82390c20c8f8125f638e49d58e4a82a70f0c6ff412ba7ce43ba091c21f27d6467c02f4105a7d6110a053ce41006a) (ReplayFast.packedGroup 6 0x31aa081d32520a1033e27f84fb14d5033697e8fd2810706940cc81db1761005616382b9002a42e47e481a502690056761801502163ea485c80cd048209747c680571c1603541368fc921b63dac47f8872802b3b0c742803701063bb407780150206090416382b926023c8c0b2810b1f52033c119410b8216020a081c08302063ea4085d1271f91040e08181df046e3f22081ce851d86020c00a8f8d02160594791930102060b1a085c245019e3b0c01b8eed01de08ca066c015008e0fc404c40839d863bb47a4801521720b1c31a862901063a148f78fa91efe3c8c0ae80571c16248c10f81391f91020e0c680ef1b0e00dc0b380cd0216439437683250daa1c340418085225a06dc12088a109ee438c81d40159f92005416382b902fe04ac0f0417fa22205fa0f0d0b9063500561068014825736241f8812b03c21a8c1a5412b808e098413e86b5013a17a409543f1816e02d485c83231f91005670583f121721bfc00a43f19d86382c01990b902b63bb407781e1021617cc36586a71ed621cc7e483f11f511a9e86d8fc883c30b1c15c90b9037a04d477681e1041a382a0f0cec301de42e40ad8033021617cc3658fc9066e3ea44398139a1b63daa00ad0b91f163b0c79180f100e200cc02882c7057207840ad810b0dd204e406480cb01aa3a147d4804704c2005482b802d1ed63e341a686a682733b0c019815b1e4603c408585f30d9642e47c58121058e016c8608fdf093204e2860c3b72182013c7e850e381de033c01b8d8902161bb436a8083048a3e349b18fc8a1830edc98a8fd0a17f49144e34531861e177c14a8530884f068c21390d100520fa27c8c4111f22102a425c56310951e6628a8798a163191c28a86968607088c18146f78dee4ba27eed1071fba4ba2855c157223a406601493049da718ec76943018e9a1e5c180861f2031428653784f318753dce1aa9324803300649b746bf8d7e3dca84bc5152179424628a88d6a0bb0c7c13e919691ff087c47f5055865647b467750238262041a80ed097220d235e0a084f311ad048e0278122a00f114c6c64ff58b2e2b0a766c1ad1d993e9627c91b09f3f041c82a4f8f836647ea7c0c9fd0bae2802674cce90cd137266e48a0083db18a4317863503d93dfe08181569efb142484c4e33831638ca3d6c6470f591e4601a8790825b06340964f7389ea47aa7a0c5db1f1d0fe627883f89e7b10749754f3389924b42783c3ed27b1359e2818d669df309748554ec18a124a8a753d1311e79051e2f281469cdf03547a04e5581964d72725c69d22c11c760bb871c9c9301bc72a4e47856a497a722c5d725b9390e15e9310880317742004435882e10d2307c5dd0c1d390694989fa8f3313d43cc4e3f86120c024ddc9bb25a538f629a92729c7713bc7cf42bb85764892629c35518a538e666a84109c6f03846614e35809642c2719c0cd273538c60c8936c9c3b09840954e158a06132c34e8556850f1a848e8421b850e086a6e4d17f136536c693e900698f3130463c432d8bce0cb26d7c745059923be28b88ee9ad70dc43c646138a1643da0b0c61302c235aa477c1b311dd36b630e82cc9acf132c23f4d538d4a141c2b04d3b89e6050492a4d358a0e42422e2ccd50b8934b631c91529a33158c2c84d038cea360a67dc5e71a0d33ae31d85630bba41744254ce9a3da47ea673c6a10a0a1572477d0a711de4cfa13dc6a304f52c6e2eb85df16351eb62b387ac99c70c4c04084ff2046095a4ecc5bb03e126ee4dd84b113b126ee4dc84ab13752f165e2925313b9337e03991aa994701349cc4ca185d20bac14381e4843b0a1c10e4c978c5219da645c6710d1d31e62298d5308fa301e0268b8d86aa0e5a576c2b526592b56158873c95971ee42c84ac98d3e0bdc726476b80720ddc3b58084958f481c33490bd0fea14e49cf4ab9a11a4c2a471c8e314db060c8db8186948f0b141754917831a06da471c50721c523862eb92d491b71a7c95d48d7a17620343a68797253a0c02466c8a1144a0c2451148a1861e0c2c52342ff884e0bfa43cce1d07e6386a411cd8f1de12016402882315a921c618e83a6908f0074013811e90472b1c402836d159505160268144900b428456347ed87f60fd47fa47ab81c2027a3c8c3b72256468498f47578096011c0c2473ba6fa4e342c842a5854a4a9a39bc69b19b51c76070809b808a026a09cc2c71dda0ae409c46f9863a0eaa372d307266218da36ec5150f551b362f085dd168d1af625a8d208d7737ec7d483b51f491ae62f388228d57009c00d81fa8b3b01040334531a4d615ea290c30d1a41129e284926e887f1794350901c87bf17742eb8c5e871f0e3c77943af8d1610521cfc2b505e24cac1a282e700963dfa17fc35707d10b76188830914990b5627e8a6c85a74e1c4f042d18d120d1214fcc970a2e329a14dc29b1406279425389f085370a6c94389dc853712d48a442819392273c25a89d684ff030410b427b854e0d1213cc1970399098e1b38c0684b3114c9bf4243870a4dd210ac6ed0219082e11582b106160bfa104c62702364a549bd420789b211fa101c5b103e107f6187885283d300b4806837f26f5067e63c8ca31915054e2f6914a825f0a2c77c412b81c6011c04e91ef0a1a35048f94125807e098a053c68b030d01760d0887080b3036c650401584f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea439642638626214a0b1c6690fd629c452486c30bde2a147828a2705aa214a067c2491d0a033c4bd816304c626942ad912b20a9156e537840fa0aa14f46cf42639d0a19a485e82630fd61fd43a68763220e4d5c0a08be51f1e30ea0b1c97b0c8a3a1431c840f094a058c2ad8be914ae2c3c1438be10bba41645f2455b8a061a842529055035a49842ad41638a061a847428ba71726292453481ad0ab62dac2888163173d29a65d38ba316c1103e74286690fd61d344c891071c9e19a43f5874d220e103c51dc1411379058e2ee84ff22f9033e1248163147630cc2528e8516d229a45b680cf17c613f469685dd17c20a1c587c51111ae2f92067c4a520aa06b45b58b0f183617740678d2c961f129482a81ad16d613f469685dd161e050460f4b6da3122c3e8838a6ba2b61d3a534c4a514d629c452b9055035a2dac5349159161d2dae3508af696d31a847428639174e2e845c98a4909fa2d840d68d2d0bba2bdc5cf4b61a15e1dc428885dd050e2e7a51dc163094a09247428b6f16c228ec5b48b7309fa2dac46b8511050e2d9c587c5dd1a59098e7428b93149245ec5d241638492058c1314af78a0a15820b1c6451d0a19a485e86c30fd61fa43fa84230e9a1e143a0876313220ac48838d25059e0b3403880f304e6393c8ae8667125a26e474e816302ba3972131cb6f16c228ec5b28b690c7e42f427e8ce90a2214840d681b30bba2c3c5b642498492353c6a88263137e142c2528ed5248d098e57b916f22c2310c33487e9202640dc3f5863f0c72098c61f4c438cd218fc3f586391886098e2b28ad5088e142c08d8263090545be5d38ba922cf18fc94d4af796de2d845b686690fd2404c3f58b6b23d6247471f85ef150a2bda6a8cd4f1866353c8b38d50a2c319a43f4901322c1459e33487e9202626fc81b89bc964740dc9338e3f150a2c8a8b0cc41206e30f2807c5d7261935466a78d509c7f0c2c4294d5196e62db485e851516d5353e1248bed8d46141c0e38bed094a15825f6d0bd0a2243fa587cce716cd09264bd824913222c3c4d28bed094a142c76a90be97db0ac4285900f19d21fac0d6874d22ce38fa587c97b1322092458789a502b6103c2528be78236465c8674b0f8d4247b431792ca849325ec924824917ce2c3c0ad8c33081d2f9e1848b0f980a2f9c6d3851517c90926924831b12f627041248b0e881f0ac48078da70d8633a475687eb0fea108c3a687631a4a38fc333826d081d2c3e4d289b9161e391496b4b0f8c8a369c6748511035a339c8b0916f1a41092628386a10562191431c867f244a0c24587839b029a2fb45f283d10aca112c1248ad50a22353c6a8524992f62e9c322929b175148fe04b850d0305243628a890c881f03642075059828213cc82c5215a32e11fa706ce0d012e36ea8e2c6a52389354e0e38d52a313462461e42d585aa4854535522597420c245f1521589fa13cc615435b8c760d6a902c31d20c947ce155860ca3e313e411b51ed961e0cb474251eb96da13b45b551e58f6a1f2c8f451d988a64aaa623cc47230a3102083c107071e00b25d1ca4909e62e8a8e8d1d109fe13e461051d194de13dc53451658906402e22b84551f9f07d47cfc1ef00593a168059165172504ee0cc813a9d0302e406181ca84cb061c02482649b77142c23f84571c490fd61fa8d3f9a7e0fcc1f68e809a7f3f3c1fd8e8290f321e469f83ed07f636ea1face851fae0fd47e84e0d8a1611fc242845708aa0e5c7cf80491c1946d62418eed08a6136242bc11b1dda433c02788569f3f3e7c1cb51a1a34248fa65bccb726a12c3e5878b93061e2c0a8d8c2bf1e45465e08d9196a35743ec17751a38c6a21c28d0c1a12491465e31a9284a2ff038c04f47c38f9a1f0a8b7c4ef09f6307a8b2c309061a295a8b0c5dd0bae30928acc4fd09f629a2481c2d9269115de32184491a42198c3f5878515aa15dc4815153883610f28a5c5ed1b290b5627782d48e6b1cd46935149a16e498c92b512d8c8a08da39ac7350f7d2c3e1858309161d44ae0d989bea25317940ea511386fe1d22886c1172611442607a8136a1f74c3c09b487990f236e2877c50309ad43b62ee86b6a1d71a2c1a550e78d463df2707c6a522dd374e3518d629b6f3764707853f1c151b9e6e18dd31b6e381c70486e71c1d43961868d3a887310e48944335866a1a3a871c5e51a8108061588201059919063208236a18318fc27f8236a0a305e46c1503b8d1618327fdc7631f553f7e08d8eec8bd717ac9774fd9831e06da7e9c11b11564dea7d4c50322193e9e281855691d3140c4744f9f809a47627c5c4f91a413c8e02786b49e0b0c2c1868a2695eb0a0c0f64a3995ea0c4c51c4eed8a16121276fc0b901393b662fe8ffa8b530fcc2d44ec38b8e3e9a72dc07922b11cd639a8f40808301042ce4e4f94ae05045f24d8f8d4218326c4c06f00ea396a6c3d2b70ab101060ee85b50081342620c83f3087a47c40434c4f899223fe28184849143403424147878f0e3f62439c6311f3d208e6c788231c9e0fec77b46ed86221dc2020c0410dd910be21785328dff107422146eda6a6085a374c561033a155a353c4f7240917ce0ec827304610fc61f88191031a3c121f8ced903163b7a11bc63923c908ce21483e483b701c46844139891638c2095c1a10e3d042e6118c4f06e2) (ReplayFast.packedGroup 6 0x26bc32286630fea1d8c8c78a610655362e2818d5724de4a046c5508ba50a4a7484586450cc61fac3a6925aa117198417c908b24e64a8c7d6508ba54e198417c908b0786136a7d1c21f1f45387e48c8e1f02a54a9e33082f91cd64b2c7e981f526293c8e08d8f231fa54a8e83e86eea53b4a144d752978b6a3052949d23122594a1e9188236a50b1914754528187961bba93ec4f9240d49ce6c58faca4df355c31686ef09063adc42d526b98a213dc64452678d424b1c290526386120c3c5824b9596220c2c5ca525f835a339a7c5cf8b1359496e4b78dc113394956494899d0bae17ca929c5db2729391e3168e46856f18d415b41038ad6040a8f9c5e523e5493e1848fdc8dff037437f4293854e0a4a925c0db24953a1e7358e86a2c339ac8b04b279cd62c9a801c687200536260388d888e77193c39d47a388324eaa36ec4ed0db91af627a86bc8d5303cc354419383261e8a723c6311c8d01660c78058a497063c9b8518f9272463c4d74a35946a0c4c1858a54a4930c345104a35961a0c3451a5247861e0c244af5231a4620c441848928987b30f4495523192560c344c74b9d861e0c444924a59973a29641898b10973b0c3c1888a2894cb48c45ce830d14c9468e31391a2a4630c441848a54a45f12c44f752278bce355a912c37b03a948761d19306a42f489c90e4d239a4606028e0c1f5238147f631b835908e6419a8fac38b1d6d47b61b88b74a3d70dc41b78bac98eb0b1494b4a81950213cc63a519789e625aa8c4c4f3046d3b0631a8ec1056d0e3e8fa9188856f0adc538838f260d0a6e252856105352ef65de84ed177d32169348c84a31348c4644517b89f2273a8b7d09d153613c453e509d89e613fc62f4aa1a45e2a8427f8c6687170e2c1be8a71201a4e82473c4eb11ce11f4242845514e12e6684e8a1306262a9a528c20d272528c65188a5106262c22518c30b061a28c2530ca6114a20c445cc50f992de0c2c4ce4a6186120c3453050dda56227f2848c9fd09f224e251dca3b13bd3bfe08a845520713a6e1c48e8782364dec0fc8e869b5706a46d04d3b84c236aa226c44d0a3a34ea72fd0f909fe4372545ce5f151613ec53e4e5f89fa13fc6284e53897e357a65dc2f91b012c668d78cba96172c641878309161534d61de84a2993f3a6c7298e5f1dfd31fe1a28347037a423263ed1fd189a13c463e4be7a12231fa14fc29f0a2a327a529c6a1099234d45f34a3394a628cc1868b0a94a70c4c1858a52a2c3046c7e982c707160df49834aff95fe25e28aec30b12c12e3e8869307058d2ae605b80b50172070c1918ab8947b28f427c84ff16ed2b4e4bf84fd124d150633f85408d4f1a9c56984f914312bfe4d989610416263a57ecb8f15fa175c57f4b8f8bb6177c5c750ad963642b460b4e9f858e1aac74f515b803e026251eca3d09ee290a550d22f154145662ce86ee9d5f03841344e8783e64032593c50b02363a1c757847e963f456458f85d9164d45662ed85e11849146e2f6851aa2ab3a9c1a44b17962e305c1058b98a1f32a5c2788a78a1bb13cc62d509d861a0c2c508509186120c3c584508b86363f2a82cc4811142140c26c4da78b0a369a812ce810ab138f671e915509de2d12803c0e301353f56976811e9e0b011c02581869c9f116c7274f03a3f2158276ac3f515893af627984ff18b939a65d4814c9b0b05646c24bbb977612bc5df4e5da69e1032727c65d2049369e23586368f4b06843d24d51a36609a26a7d0390ada2bb2081c56d020533a66bb840c83a302e406181d099c704dc1744a6994d227aa63fcb1706162e625cdc4ed09ea31fa58ccb1906162e6a623d08b24e1310e95789fc987f0df484e4b6f8bba48f2466c8cd16de30f61868313160130de015801f03f530ae1fa8c6a983b44dc1724be9856a0bc49a682e697c74d345b9cb7305d52f860e18180979318dc343847e975335847534ba782823f525d2c03f09052e8e355845c97430b1c46b93b896e70ad416c9217026d29c608e8a7096df0c4446648bd917a0f925b6c4ef09ea2f225b4cf0308fd289e1738a2705d52d8607b81569647147485d4b0f85e24d0a581c5e119c529c608a802c94df0a543334a698956277a51dc4fd09de2a5a513c317026d235e07a82ea8e97390c5a946c38f3640c419445f386224dca2adc45925550c06806911285ab0c3c6964249861a40dc28a814106022032067c0cf138d058e0cd90dd0399033e12480cf12f6058c16a85f30d86264462389bd061a1a8c31c81410ab641642ee85d718421d2c7be46c38be60924067897b02c60b5425286450d461b0c51389bd061a18e446b851d20b214442ee8521050e3072513cc3d09e60c348c48c3d1d7a235c61b872d8a221482361c4a5174e1b0c5d186391ad21dbc2eb8ba88d87140c1898b031752179c683862d21f23b922f9c24912590b5633487eb0e9a24b44c8830d05a9148628185208aef12f48034521897a155a0b1c97b049214840b1455b861a4242290ce69132235a4186874d05ab28ec883416392f6033c12486690fd6058c4c882d50a4219a43f487eb0e9a0c3488381410d8617bc8098b23187514863a6830d2312441a16ac6690fd61d341868d25220e050415887e90e8219141668da70d86108c75681950a6a462418686450c720b5461585211c7e15dc2eb85f30a46)) (q (ReplayFast.packedGroup 6 0x28742778a1a9487296c2798bfe8b971edc3e6912124b2172a4d9c80b050d260654f84f3194d259e50f84f315c920ee25c92f5210a404241cd1030ac11ffe9a7840a89eb290c2798b8489a313447b64439a4d613ec27a8c6686d70dac21c47278c8a12bc33187e92026470a2a3c8951bc9080627e8200896f176c90344618bb22fda15bcc8524d2329212cce091c22171c6f9420189de29720ffd15b081905a615b82c6829307fc4c581ff0292129432289b30cca1fa43fa90130ec605a44f184b51402080449e933f214e06b4960420183fe05240b489e3096a19144d986650fea1d8c3f49013107220ec0ad879b214e108c10083291a620364138818f0fad08060ff814902d2278c25a8a0113661984187820112e505a612c864503fe19943f4901302921294330816924ce26cc49e86450cca1fd43b18dc9267d096632281ff0cca1fa480989ef250627e20ffc14903fe09648b3898712fe12dc393425983fe25e40a484a508c21ffc12c897d0bb2151c493831121811ffe23081ff0292260425887278b7625ea230c1ff12f20524252898708c2249c188863f0bae08dc279898288c7175c696423189fa13bc49a41ff846207fc32281490e4e19943f587e90fea1d34809876308c61ffc6e08fab12891ffe96c879b0be216c44b84463829207fc39386450cca1fac3db87ff12ce0c3c2ed912d08c613bc89089f492cf25bc9238e448fff07fc11887270c8a19943f5874d12ce37044ca472783fe33bc3f5874d15fd17ce33085bb137508c60ff86450292129431c85f30e4e1ffc5ce86650fd64774118825912562b4c896492b8bb617644b242318c8a19943f58b9d094a18e44958231241e0a5c531c41326fe0e3477f93749257191433287eb23ba2e74252863921a60e2449585db225a13ac23e8d5d01f611545698413207124ae32286650fd62e7431c892512d2483c2578965087e25b23ffc72703fe19144b0892b187a176c8c489aa8e4f17cc0a48703894a2c9a2f9c1ff0c8a052425287270cca1fac3db874d0be6114c38187ff0e920d9c890925a8fff2e7432291bf15aa44b2381c4a5214917ce0ff8645029217cc46687030ffe08c2381c14903fe1c9c2f988cd0c8a1c0c2528a630bb644b456a90c30c5a10fa56ac66523ba1fac31c8ad3951e483c27989cc951f24d435b892e94c724944b785d7232e44b22f9c1490a8f1294230c66102d10f4e54784f3192507fe0fb83d303fe19140a48a6315a619943f487f520261d8c23083110be617542a345f38622191433287eb0be6432411b44618c8a19943f58639127224c42b28ee508c22b5492a4ad383fe0f4c32289a9135e175c49584fd250d298e33093bb1886175c3948311225a13e427e89dc8e5326a425a89ac87a707dc1e9850303fe19140a484a50e4e19943f587e90fea1edc80987630e5215dc1b391211272429c99f86a11d991ca639381ff0c8a0524394823106221ffe3ff8985a32a27aa3ffc5d7046e13cc4de84b113cd1ca632287270cca1fac1e98149094a18e43948311241e4a944e890c30d424082394c1ff0c8a4a6c49c4727a54a26ba1e9c1f703fe19140a484a507a61c0c22987270e520c443ff912d0bae46147c047ff89d6484c8484729926e12e449647278c8a19943f58639002e088c3938311046e483c8bd4727802e088c49b892f09ee4a4a381d0dd0bae1b0c188823709f213cc4f946c3926e12bc49943d3925626b44d784f90bae4a4a14bc9cb096226da118c933096224b2111c5d7250107fe0ff866104033eb418d8cba83ff19143308149094a05a40fb929b188505a6285811b242905260b4898b02d2191433187f50ec626cc4ac81491f5625ca0a4c1691366256432286630fd61d340a4893d13424c8c0a089f88293090441c86450cc61fd43b187e90e821fac3cb874d02b6268418482b126464b9c8fb8d9104020b3c19487ff03fe088c11880f3051e0a5c39387291042337c89d87030e1e27540948149036e0f4c80445478d421b0a12bca111e4505a62a38979128619a43f587f50e621d8c4c2895d061e176c14a832f240e298c493816904ad26162a389790cc20be45318927062226140fb8986930b249c2f386690fd61edc2eb9121240e49f41b384eb15a649bc4c24a638a8e198496489d9130d285688c81f094233f4c73583830c091526034889510b649922a3c6450cc61fd43b187e920262c5c8458a150a8e152418886a10bc61b0a2a4c1f70c8a198c3fa87630fd61d346c58a111b82284a2a3ca151b02198417c8b17211607dc32286630fd6073c531854709b649cc7a545478c8a198c3f586390622483c0e787f50ec61fcc3d8866105f23b8463b896d12ca258c0d9854709f20e3428885490b3a3d141da8db69dc3191433187f50ec6474c99f4a63a116285458b81f70c8a198c3fa876314c6362e7d5892494c7191433187f50ec6474c7708a10942b2c5c84581f70c8a198c3f887c7142a298c46689611352176c9104a638cc20be458b908b03ee3e2c2f18d8a942b28543d685ad14c51eb610287ac9f1719147c5892aa4e706cc4b689dd0bb617ca7c5cc3d12c2176c7c5508b962e19840f88d818b762c5e32292850cc61fac3a68d8124b62c5a6c0d08b0cc24a1417c92730d4229846c084eb0a0a44b4940c5d913a136062f3868f06363602939d2852116) (ReplayFast.packedGroup 6 0x55c3938907127d1c9e26c9233074e40bc83691ef120e12dc49b87271265289e5188d2c942f0d5401649278a9e2a12455cac515522b3450b84ff10730c4c696474989fe098a238d00d20b10b462ce82d088db17245b941639b06058c13d42999ece3dac14c8de485a30b4451380110c0611c428186a508da013c3a48ee7009e140c95086b5107226ca3a4c4790e920b1c3178d6288db11c4301850308da363422a86a5124e1582236c47105a2180c28188ab0586045451380110d4a11b42658c250a062f8c1a28ea71ac636cc2cf85c097c71a94710850317c630dc6b18d5782b2335a5f1d12907c61a947108d610c12355a513c60308e21a94168932b184a289c23c89b30b164a824d9c5e51365289e301932b022a0ad423885030d4a2f8c6b185ad0c463de45134be388e20b4435286031f0236343138be3073d3e0e1fa8c729f03180c23884cb05a24d345b9cb730b813de686b8f630689375e4f8851d13f530968f791b895670fd45594471984a136466f8ccb08e2162c3518d6305a213ac8b48dd688e3180c3518c2509b2337c6658f7d05a230dc2388e91809e0e5a238cc250b820b4430184d919be332c3518e91023a17240fd8b7308e235766ae834a9d13066c19144718c123504238859f20b530962d982d10b7230dc1d5478f8f1e3a246124f779b82275266fccdf217d3b9e0f9838319491d2602784790d690b4630181f705a21d2435285e71aae188c87e85c08e930b442b7c2a70bce360c13d819b25fe0732168cf7700fa0b4435282a70bce360c13d91a5039204bc81742d19eee0a9c30181ef03ea01f46528357201a1d2426c8ee71a621a14168819b0d1a15ba3a4c47d0e920f9c345906d069532969838ca49eef07d40f78603054e39c42f38d8304f640347bc8d57039218bc5a08d51058e3ddc0a34f798336179c6f9906d19fe09a48ea902f15ea153a7bbc37f14e122ae45584828adf07d40f781cd016615bc8b2900d058611f431b865309b13b9e26c869f1a620d146f9906d033633fc5a0826899bf491466f4e91915612026f6c39322d137ae1db8fd09bcf379c6f583b71eed379e1dc83b31bcd378e8f68b789a630bdc34f834a986345a4067495d92e208144ae46bf809a0e6232fcc93074d180e2ce865f1bda1afc301868d0bc630dc493c3a71a6241b2301c9271dce249c8178603057e37b435f8f791376332c2d6854f0d5630dc22e46038cbe37b435f8f7913761a8c49383451f02178c2f286031d3e17043d583930c520ad46f180cf19aa30c44a68e9112953e0632f8ded0d7e3de43518927068a066c817828b1f024cac1914f819376332c0258573023d3de635182f71ef11afe0fb86bf03ea37b435182f70b6619dc31482c7023e00a41d54ded924e1a8c26b82f70b660d142b88ec2924f197c35182a7067a0cdc3048ded1ef226ec7e544b7931a262c49384b712b93de62dc86770c523a7a6f6c4d709a616e42a98e9f0c5e35d24bdc9491386271c4c88fb112f5373e6db89311b5709bc06a49319f6e3f0232fc6a30cbe0d246e78dab05ee135c4dd8c19064a24c400d801f009e011c66a83a7081a030c0a88b5e9263373c6d582f709ae26ec32f86a3069230646f68ccb064a3d14498843f01424da45af49319b9e36ac17b82bf0cbe37b499589310b82178c773ceeb205d24c63518931013202842cd91f29bdb07dc35fc5c10b362a1232fcdab05ee135c4dd8ccb057e373c99582a7066247bc1518ee70cbe10fc2ac93a524ba241c49e8929124a24bc7c989348cbf135c4dd8ccb0cbe006c00f81f90b82033c2cb859f074e1afc31b465f89ae26ec66589310756197c18e4dd7938a24b44b189c7096f0c4c25b493189ae26ec66585ad019e07ec355859f10e2416c35fc0c3088e0544483893f126224dc35f89389b57373c1638629055e18bc99586a3068e04ac1a591ef1b0618246a084eb1bae37b46d585589bdb1a8c1a3932b09ae16cc7614dd789a62f1433b8907127e24f449490711249373e162804b0586360c08f8e9f005216b41d54d919b2237b26d9c04b20b618dc71a856d03f536467bc83b51f050d4e2068f811b22375c6d98dcf10f20d4a7c0cf671e970ed47b54c85990a3d227a2c58b1c893b0e64983ac84b33b0c10f82589d873e1c7618fae99db39c40978a8481ab035410f8cec84ef09cc13b8f989dff27bc28e89f89dc3278c50389f90c1e2752766c3f515b1391694f8398889b0c342264e21a1e2436c1a24e1b8052007c08f4b5f920e2d7c496893106da24ba708c59f10e137ce05b80c103992dce15a865b05ce0c5c15a865b16e537a618e906110e1378e86d859922864cac97693b89b83264c4e8873512c936de0198031000d36466f18de89b17034c0dd45c79bea38842e38e1a9b033a9c1a24d5d82c60d121a0c2f1068134c62158d5a82d311e41bf816899bf280c25689f099773f8c7eb85c71f192f8e15a831717c515c617b82b50cae0c5418b90d516e515be319856f0ae2329653882c68f43013c3d04c93818a4632642c3b51e89238631d88e098ef0b1c0259046987b16941754b9d8b324ca253bcc5509e629da54ac4f709e213fc54a4b858a0a1a8414381470dd2457a3f0c5050d422dac4d986e90fc12c5e2818d8d0d424d14374909e95ff12c44f54ad595aa13fc2788a2c95ab28a42798b2c94b7))) (q (q (ReplayFast.packedGroup 6 0x37f219ec9311c050a360c5818d0ad243d437e41b596d6124467340eba14a30cc66540a1836a028417b9077029a0cc434281f101d506d605081b504cb143487141b581420bdc0f8828d067a028419f846d072606d408d8264867f0a340508341014e0cfc2c4c58921fd0cfe14682f105ee029c050833f09b630cc19880cf0b2b165470c428d81420a3417b81f0867f114c39f428d814e028417b83410b821a8c19f923b069206f42d083a50b36031c5428b3705190cfe17b86a30b820284199859b0c1a2a1434682c50d5644440c040a181420cc43e7833e88df11e4840433f81420d0405382bf23de0cfc0fc81f30b1621ac67480a7057e0cfc2c193b708dd180e1898081263511be05080a706820cf423785590b13149c292908c88df0b14053833f0b16357c05085890a1e06d219fc0a123de0b1415f8331067e0bdc05386091a8211bc7be843f09b630cc3d0840d07a238642ca89bf137a271c84a89b888df0a9c2e0833d2542153c6af846e890b12145b38b9f184e3ec461145959ffa0ed47f7454f8b2e4eda237c46f0a1e126c2ac446f8cb241d210cc40522ee09a2050c2f1043207e40fb80a108de1a0c1a48d2b0f5514b60708ce88143086405080a706820afc0fc81f310d6162c2c481f7205e22dc04c8ce888df0ccc3e7421985ee02842f280eb88de1702050c0a1066606ac07585890b1607dc0f981f90e4e02840e491b3014e0ccc0e082c510fa0afc1a082f705e20c944358d0721d2154c817842d04321404135897b0cbe379c1bf845d07720edc6db80d51f69117630183b31bea37f41228db881d7028419987270d4a03ac3428c1281d7029c15f872705ee170432c86a50b36165c30693b70c6e1a3424d8d5a8143029c1a082bf01d607e40f981f701421eac43582f10e4e1a941a48589188a40ba075c72701d60bdc35285c1014e0afc22e848f0a9d03ae17b85c1014e0afc393834101d607bc0fa852d0b2903ae39386a506920d048e485610ab203ac346824d205d22ae0f9886b8ad6156a3d5c68322a91c9e15f834105ee029c4358df320da1c9c26d8c3319961eac0fc81f30b0616242ad88aa8f57332c39382c5057e0d0417b82f1014e17043d581ef03ea165654285950ab51eae1c990d906660c943d5865f019d1c9e16282bf0682029c39381f903e6160c2c5858911421a1c75288ab8c0240ba2a7c68d0d0e153c817486b85ee21ac46f84db1866332c351850f1ac512de25b88ab040a24ea46fc86b03f2162c2c181f3058a0afc1a080a71142357c34393b6915712dc10f895d1156081431c8b0313a522ae5068205096d21ae16282f705e20c9435183490e4e136c6198ccb10d6143c1cd486b8726436c35591c91e3e2d7a393c0a705ee170432c82bf06820bc4393935925421a444358e288e4f029c22982f70d46170416282bf09061a34343854f0c19197e6c88dcf1c31156e5d7855b0059180e7008dbd048a37e22b8c0ef1d71135e7678ecb1d91121655488ab0bc22b12238c157228511be2cd902e88bb12442ae437fa5b225d210ec5e5014a18320bfc0290731055e2cd85c0820f256c25c8952814f055c083885b00ce01a444a801b0386039c053817f069105a677d8eb51b95055e0ab837f08ba16e40ab810706fe117417b804f0b6605a426983930732383c6a5927500560d5c6b08571043905a623682f71cd6046c0b482c7254218bc914445d820e135c26c811b038e1f8c0f88049171a046c28581810d463df46d1933303f50dfe0ab810708ba0dfa236c50b0a1a0e4a22ec6a305ee19dc2dc86230c5249d4163811b07250dfe0ab86a3020e11740f8846d02360dfc23f446d820e07c40ab86a313760e4c665909888bb055c083850b0a1a07c41c94157820e055c22e846d05ee16cc7e98df721fe134a236ccd5020e135c26c8e6b0236314c0e3814722ca1f8c7828edf074d11763518157020e11747e98d53178a332c3478609068a11b42d990b71d8511b6351845d02ae041c7e98d53178a332c3478609068a0e6c6e9846d217211ba236c6a308ba055c0838fd31aa62f14665868f0c120d141cd8dd3022e11b4237cc370cbd11763518157020e0bc417b82c503e23bb42e089bb19961a3c1cd86090bca30dc06785a1074e36446498e191262087c4028fee82af041c285850709a6055c08382d18b7207c20abc157020e142c2838bc50d460b4485c82c70c5219dc61842d182ae041c28586870222045c0bc8d83186e07ec22e905b0b3e0eaa0abc1070a161a1c17b82bf0b82165c2cf859b0c6e0c745428ba2820f167435182d106820bdc30182c502ae041c2528cdf0a06433c242837f8c5a11540278f7d072d055e0f9858b03f211c2083c2d1057e0b14351834105ee0bc430185c102ae013c237872703de0a9c1cd900d222e21ac1bf81072286240c76c486ba45a053489890df23651c9e30182d105ee0afc0ab846f0d464a842f28f7d1996335467880b91f2111be2e086870a1211bc49392a082af180c16882c505ee1a8c1a082f102ae120c8b2862d1efa111c3938a090c76375c507898d134627ec49f8565170621aa393d1bf0c7218fc33187eb23ba1c9c6968a8f15a64272393ca351d5228c20abc2d1058a0bdc301850309b2237c9198a8505a20b1430182f70a061364178848108ae237c1d3906d0d1a48cc81791ef09d6) (ReplayFast.packedGroup 6 0x354615810302c6062421b900083132ecc5bc8c6d0a8a2cc20b1c3f51899040e4028189060a058a06ad1bf01aa15fc3de876d0f620eec21b8d6d1399035608181c8807346fc06a81ff133600e42bf87bd0f162804750873516890176351908d00ba31fa10ecc3b185a31043078c2083ff2efc59d87351911077601780a11e4507261b78371165506261fa8de282c7323c1b68c6c820747ac1b783710e6a314206ac40d07ea318a01cc36f06e2312a017c0a1014e040c415802f01aa00e40fb82a71b0609ec89881c1062a170467f85fd228500e606a80a1007200ba06ac0a1005e029c081882b01aa07dc153847081ab0284017862f058e040c3528c25010741dc0b1402f82061a9405080a7005e4cac9a580830cba0ad480f81f701aa4ee463b845b05c6328206ad1c10aed020e08186a50142020c1a280a7005e197415a934b2656035417581dd03124ca42b58ea51fa9062601780a70cba028415a810301aa4d3417540d5814e197415a934b18ee114c2bb886720b616140fd4083814e00bc32e82b502061a9405080d5066e020c1cf8577203e07dc8e040d5805e040c35280a1014e0624041c65d056a4d2c9958fd518ee3e84175402f82061a940508083068a0d2c0e481c101aa00bc6498cec81ab178c2b8402f82061a9405080830696072421f91b3068a070486d8493014e20ac1928c37254215dc74f82c302564c1c5578323019e00bc83c826b051646fc0ff833d0dce03548b4845d06fd07fe0ff8259146a2a2c6968f8283ff1c5c14c4083820610fc35280a1014e20ac153917f0022020c0e0908d05fa1494290821d1ac607cc2a983a5267a0b1c83c842d21023ba4242916903fe32ec1dc83b30b8d087641583a50b81020e08186a50556358c0fc80a701420a9c0088347087e020c4558da101420b1c0fc80a70206087480c811e8107028415380a70206004410e808309d607e487886a5068e45fc41582c302564c1c5578da11926149c99e90790f560e8c252897b264e21ac1a984b712822e644ad894b0bc2481a041cc7701060ae409a42ab854e040c21f92a1186e029c050821d0d4a0d1c74f82c31b42324c041852707ca4cf4252917f051e3b846e08d3f00290876352818883ff4b5c7c14189897a140c2b0410381421bbc08140398c5e0b1c3418c251b0218bc59b87230d060b1c6128189224e1c040ff858b0d924d7c0af86870d0a1f7c01c86071992105466783fb10aa29f42fa82750ff107fe9a68d56831318bc31182e7197e2fa20b1c14d198e3a9c87881588207028405381030d3e195466d816326564d2c15a88471faa31dc3128b9d05d5058e08181890142058c05390e30d3e336c10e85b303fe34c429687dc83ff16cc155833f075241dc0ff421d809e3d12081c1890142029c10e932b2696040c0fb86a31efa170432e82e28207029c10e934b26560624050865d056a104c1578c7702063f52209c453022a416c6d9841303f50abe15a8e9e843b062405086a30bca0abc10e834b068a066c26b8d770a1e15c6885860c8a1f038420644d783121a8c05082af068a17941a5819b064617fc30644939fd6004212cc25905d90abe0c480a1054e00441578d7709260b1c8f787ab0819124e15782a70312124c911804b1aee3d1420642af854e004415186a3092602840538659074a423404184d7058e0abc31a834709b63bd425144d781420a9c00880a70cb2124c1618e9f058640f46d9863701ea040e26d81028927439c0c442e3856a3f5463b8c3c8313028405386a30312195466d85b305c60ad49dc8c7708b63282171c1890b7216cc17182a7067e11b661b83a8867f324c83688da85c706246988df301421a8c74483448313028405382e3054e0624995934b056a197419f84db18ee3a7c0818fd4867f197415a845310ce416c24942af8352136c99e418985c60624287846c83130b8c35180a10312030c8368da1068d062617180a121e2029c229845f05560a9c008917f05461a8c24380c70312020c19f82c720ae0abc83c8f7f0f56120c6af84eb094a1cfc1a381ad0d6a16b43038727090a20ec26b87a105d9135e26b882310f236dc2b8483b9f06280441d89d48d6b0a9c05082c7014e121c22f82af1abe12948bf828f0d691cfe153917f051e0cdc35a85ad0e4e1cfc4358db7096e15c464f84d7125d21ae4898879125d1ad635a802f0e7e15c426b8f768f57013c98a433f85c6028415382a305560044063808321e2029c8bf86a3023a045419f83471dea41e43d58453267a128c955906b00560d54473886b090b0fd4242486b8dce21ac46987a1096e34fc6f548d38dce21e43d0486b820e1c9a19fc115023a0b8c05082a705460aac00880c7010643c4053845322fe06a483c833f0f5711dc236c6091a810cfe99e84a3255625ec83583550dce45a423687a1067e21e23d0c97d040a274a373cde71b210a6637387a105323da23d0cdb71b561aea373c6e700291cfe411897d1d5a275a393cab317323b341fa8ad715562b6c32785db1a410b8e35180a1068a0d2c0cd81cd016637cc053872726564d2c15a865d0e7e411c09882e308a64b941b08e348e7f197446982ea8e4f1a8c0508d5c85fb33e417e465f867a379c10f8e0b0766381a236c1071da90d061fa89b6867f0edc1dc8fd0867b0cf419f83b707723ed219fce010766)) (q (ReplayFast.packedGroup 6 0x132475b8c4f0ac20d8c881840c8a8317bc2e5450f8d4a408475b44f58bde405a081c10304c74cdc80b410399de1fa480987eb0e9a18ec2ba80110d4e040c28784f5263a098c2eb8afd0d7e40dc5a5450f99de1fc43e387eb0c7615042878a350ae21eb443a47f986da1c5e1c286448d4f33bc3f490130fd61d3431f86a7020613d471f8a2f145a40dc51044f599520d1c10584f48207040c2f28505202e17bc3fc90771f211a9e94d8a548a8333bc3f5863f0a8213cc4298d2d0bae2c322a0d29b179d13d627a84f90a8116464b384f9243515062768a4082070524081867d1ae619fc00888790c7633bc3f585b510e5040e08185411076029a2a0c0110b6a040c43c854119de252c3f887c70baa0a9c351859112fa1a8c1538cef0fd2404c2ea86a70f1631722c8cb7718ca158c8e585908d4f1fc43e38563266e16422a0c87902061a9c38b8a590682029c51e8bf519de15043fa8ffb165d20ee8a88aa08e2f15d4376887902061c5c8df8d2d1ae620ea38bc67d1ae621aa353ca190d4e2aac38b883890f3040c43c92310bba2a54053456f8b6a15ba43cc10310f121fe2da8a0a90f300442da85dd19de35cc3f4901310f24c4c4cf4879953e291481b8a9890eb16d4519410382060522439ca7b263a2ed2435cb33062629ea081c86b020635cc00885b513a521ae00881030bae21ac54285b50bde18fc33287f10f8e2dec6388d1915b121ae2ef89650207040c0a4464589922c5a081c86b0c8a00442ee8d731e6e19942b287eb0f6e15fc1b9916f014e28d40f78e7103ea040c2da8c9090d700442da863f0bba3cdc6b985651721215e1b9911a90ab0f5c1674847a2f624ba41dcc6509f229ea413c36f185d208e0148e4e8ff31a8c8f947dd88aa444a3e0c5071a451ef61848ac68f57036c81f47a3869e1e8a3d0cb2710ad1e3e50084af13dd1e2e8e5891c814f029c11b42818cc20a023b6c3730afd1d5e13886de8e7f04c4650473581a23422255c0c521890466285801b02323892238c9c90956272a04fc09f116e11c2393c5dd0bbe2be238bc5dd0bbe2aaa376c5b50021171e08d850b0b8e189635582838c4a389402382828c83190490346c986b20da235fcb510bae2d3a320c64105a512d625a89748d6b27ec1ea89d68927124c4ad465186223e92319cc6f19620f5465e4251861e09449458faa8c5347946934369a0b60da2312c75720350bee3cb87cd0ede0bec63d42078236142c10386ab1c4a189405a90d117c11896023809c8c1f011c69d45e194a6004217dc2fb2055081e008811b0a162c9c25f82068b8f28445938e87057e369a2c4d1a9260515c651c830b249115161028bcc8a5b0c241888a128a5714ac54e84f114fd14ae27f84f318c112de25b899a8a4318cc439450f954e2af455f9253142513f62dd801088db343c23687b489af07d40f78ca4896f12bc4cb44b592da12bc4b4449392a612bc4a7448594b613cc27e8adc88e345fc306446d8e824ba222ec141249d081e0f981f9114240341c4820686ff38941bf925085170a2c65e44378e3a1582209c2c123f90f96022811e860304741808a7087770264071833e873f177c5144299822a047401683590531029e30a80a686db0db427e84f316710e6e5dd84ab096a2f1a1bfc04905050db651584ef14590d4e5cd8ca709de321a1a3c96d09f224921a1c5dd0bbe2cba1a0c5dd0bbe259219fc8b71b1d0c863668c5a839317742ef8b1082c7058c0e48b1c860b18ec9c542fda076102a0e4c16303910b8e5f786ed14e90b462f2838526750aae23c82aa81d703ac49f42af9eaa3d641da8de08557386c35f42a3894a194466f4299823a4ce2149c4ef09fa2a32145cbdd04562d62141ce25013a02d48684231936a0c244d1421d818a0c82100c5630b1e1f042bd41ffa4c62e520eec64b0d2a36bc40741c9862228da0dec1bd0bba177c59541bd967a178462641898402290a0bdc875113e224a0b1c313061e299a081d00d23e903ae50181b31369035689589a4814f18ec8cc40a1990a3762041c9ab0a2a26b202ec231219100be60e83428023167405380a1005e020c05380110cba00bc0509343056a4cac06a868300ba3e6c075829309320baa075c6831b0205dc69840d5805e0b44050802f00224cac075934b0a560352075c6a320a20e6a06ac0a700221974017932b02220ad49a580a10b9236cc24e82ea802300bc05380110142020e43f85891c1d004601780a1014e004431782c7023601742dc80a1005e004431782c70d06020c1538d8302ee3602041c0a7005e004431780a1058e046c02e8c3701aa05dc04140d58b66236c64983a880bb136c0754011805e028400886a307360a9c6c1827b02f6209c0de8283064500e60f781f5171d004601782d1002202843518345192600e42d9846c8073028401780110d460d2c0de82fd014e033c01c82c70c6a18a479184db1ffd00e6050802f0d460d2c08d81791866136c8718dec8023004461b802f014200e4163910d03c6077408b8e4521120a8c05386a30c0e18246d490351c3a0f8c19181a900ba033c7cd84a5043a1e3c1fa8515183d01769db8f9b186645a201cc6ab014200bc00882c3186e4c1c023805d018604d435180a719260d1c0d691b10c6a0a8c314936b03ba43c414786070c1240d483b8fff094a136c2d983410072) (q (ReplayFast.packedGroup 6 0x218c3ce81ad24fd00be8ff82b526560bc40ef905704ce2d0432e802e81830bcc32b801103f216dc06041f995920042069c0d30fad055e2f786a10aae055c0fc828b0b6642dc00885071d0a0b7c5f28ac114ae2fac5c98b6502823f7216fc5070ab206b416f8a732746292216fc559035a0c44195875920261e6c7868b708517055c31689c703f3181c0fc862d0b7e16d42ac81ad0bde08043238a0c8403268c95c89b483f31a842ab868d050e15640e093210b7618b42df85890b6a141c2f7842d0a02447419d828b141a191c10041578d42155c343855903f20ec416f815683f30ec4008862d0d42155c28384eb0d0e3e9c2ac913903ee07e416f887f02c63d14303814b0b0616b40f38aed113e0afc16181e10b2a197c2bc489f87624054014801105f2141c48f462d8d42155c3438661113e156414386a10aae141c31684eb0d1a3e9c30388a1002216ec4558103116e46fc51348b783de4ddc19d48ab802216ec35082f1056a0d148978e9e91430a1c35085570a0e1564303868d01560cec27588cd114246fc69641cb84960cfc0e548a18c7216ec6778b1f23c1227e1d8801110fe055c2c181e715da05220abc3b102ad224e8cf8e5490ff009480a42df83ce40547cd865500521164251819905be04d2378c0730de1064e126807711c503c607884df032521e683b814d10eb004418d42cd8c960b3497890a690e749348e1487185e620aa423c2f30c611f062ec91c68c6b004417c462d81c246ca2ffc3ed268e0d3c6a143af8d120eba2fec30f24010dfe28592b31dda115c1bf42bb82360aec28585750c4a046c73582bb0aea18cc0fa850b0b6a314c1cb42bb8c5a346c2ba8209057641dc0a981fa85770aec83b868304264ccc28585e5205a053420891e7112a3584377860d058a0bc42ff85fd0f824682316c20920ee479c2f2921f0a1640b4806821308a618d431693b108e609946a68cb7234612ac9c247ed8fda3cb4746483b996a2e241028aea905b0ea42cf9065093621c2397c22b1e821cbc8f448278c7a4732405c3891d0d1f0e18d814c8a831a8428285e50a8218323a5c4c9048508464ba822b1345006600c93590d22084239fc41907da1fba39cc03500b64e240698f3884a30a54128463180220be42d980110c62167418d81aa8c630afc008863105f11be66fb90250759065e0c38197030918ce285916482ff006c0bf46318cde1be22e6c6270e950e06032870b1749010603080410a3e0b9a0f9d0b9009607cc1c08aec84d3351411082688af32b8c5788ab11d2e2bca2b6ca75165212be14a8b0285172a945ee8cb10c660a2c0a08f1487234bf40168787222e04621c0c6310c5615b432e92fd0e7e00b21a5ce2d1f0a3d6c7e187d91df90cee7578d50862b22542064197832e34ca139c65d1015046615e811884c31f0c2e641798c8e366a0a1c38107224bf2099c65b04c102a635185b51ef1023632e932b056a0b9c257808d1b06179c0bb817923aa0cea046c133056a1974173831505d604c43518a5126564d2c0fd9089186e078c868808d07c602a46b08ba902ee0d2a054c49d10bd023600886a307620fac28685e5011a1a3c0638723223e1c4c664841700aa09cc2bc81770e0202a414681428af341dc47d44af856a197417582e70d4629449958011269631dc22980170ade089c9c084ae85d318ec5b7429b9232054c1b383d10af109fe15a80bf0cae09fc66d84530d061a2c31b8ff5246909fe011827f0cae0a6a13fc2e92655030615a80c1217207bc13f4317862e2b7c2778ae4862f13b494c42e9856a195c34f80111c9a16dc13f40c1856a1aac5a990d721aa0ba40608136822f0ad485c8117022217245a9427f84fe4ca446b8b5284ff0ba4173827f22110b9639c806882670c5c09982e490170af47f3474b8c6218d43a5466386de36c442544a99a7a0e5c2404449889212a4416410b8aea042c1b988268b8f2a5442344afa0ee2ea221cc92309e625421efc661097213b492089bd002e3902169c4f909da12bc54642618eea03d45a94207986a081a08cc45b204501ee03d807704d1024604881188307141c7078d4b038e09848db818285370ad401080bb273a338a140c1111c3d099e5a091ff05cd092e06080c30c01086e61f8eee841306e40a4420797fe13b460041b980221984081815b0d46081c28381c70bc24b1431f90ff0536198c3f587b70372349c43941b9802214d41d8832507d6179421f880b00ae332438080a9051a06e43888444840f1a8c00881030cc20824252821b1cd6142c08d83df08fe36ec103862d04cd086e10480110206086c14085dd1ae616d4169421b8d46004428685e521c6405c83b85ef029a18342da821b219a3612104c6a30022040c2ba824b22c2046c31f86630fd61fa43db90131a4e0f7c10485d50bba46fc6338c5f054e1e2a104c11b0a1639ac2bf8c7504120d9c31691650b8d0f7e35185e5070a3942125c10304961a8c008863f19de3aa43f4901308720a9c2f3883b0bba0f7c3c58c669077004431f8ea919de1fac3db8d9d10fd10e667787eb0f6e18fc75484390aea46fc6ce8d2d0b6a20ea125c0110a1a438c1258ab921c20f0c66548738aea3b82435c3851fbd20ee5ef830b16b51afe1e489188d4f48247e381808ae3050471d410382060522287c3850a1d0d8e28283851f52) (ReplayFast.packedGroup 6 0xfac1f988b11ed103a604780b9016a02dc67f80e91cda3d8407e8241048a3d7407fc1eb047103f607e86d5016a02dc05c8cff1cda03946f280311ed603242d385a9010e3d9c7b483eb116103f605a80b7017233fc73680e501fa3792059c0ff0932448a057c3fb204e2c92002d2b71ed602bc7b380b31bca4e243629105092212847b68ee3000a3d92059c0af1ece121c0478f6b019202d406f80e51cda3cd424884a11eda3b8c2a1818d0c5e3acc05986d50dae44ec3878e31122e3c2c0ad871e81673dac592815b02be41ec78540af9ed602bc20e80a51ee102be05784911ed902be7b280af011e02cc021835525fa437a057cf65011e37940578ee305c2437a057cf6b02563cd400281db0df500160958f35031a121c1038f6b019204b43ed82c9000a0c6c19280ae8257121c0478207017202d405b8cff1cda3954362910504da3b8c7188f0b0256070c8ba426d811e0b8407f87fc815f150c694931e811f3dac047827b1cda02bc7b3832304da356420e84191ee23da424d849f080a2242136c27b1cda09b47b682f51bca038479a8f6b0a8634dc1a98f71015e0c5a1a9c00500060c8c243827b1cda038479a80e31ec2023c1388e9d09423b8a191d2b7011d076e3c0909a815f09b47b682f51bca09ec73680e11e6a3dac2a180e31ec2023c10387390d961b3c38787810dfe1cfc7b88f6906ba076c0578d8b064a3d9431090a30b3610c213dc323016602e404780b704f63cd477a8f6105ea3794103869f0e410c9e20c8f688647023c7b583eb064d09ee17a8de50062023c1038f6b263e1b1c8c183531ece0c8c13d435385ea37940188207263e1b1c8c18f6b016a0fec5928e65071d0bd605a80df01ca39b479a835302b6059c0af82f51d650d4e06f8e6d1ed60d4c7b383fb04da3db40728f350a86081c0648b250db60de63c0844486a7023c05c8d5906aa0f04416432787e63da41fd93671ecd0c8e1f583f305034d9c7b4427b819202d4732838f010909b604780b91ab212441e18e111bed023e7b580b91ab23dbc047853b1eda0f0c1198e11075908ce1e18497091e481207ec2071125039e13687aa811f3dbc07e827b1ed20d740738e6d01c63d84138826d1ee23d74119808f07dd039e7b780fd04f63da41408de501ce3d84138826d1ee217447ae42819ed6106c10380c9198a081c72a427b9ed6106c103827b0ef61de48cf87692166460c1918f6101c6039c1408e6c86473dac138826d1eca3dc41918e6d062e0f6459284df02b64da4785432381be37947b882071ed602947b3803507da0d3c783862906f109ee1038f6b019210f41f98e6d01c64f247b040fd9ed63dbc20d80fd1cda037c07081db1bca3cd47b58207019201443bd8777233e0164001805a83b7081c7b580c9088503f67b58f6f0836081c064806f01fa3b8c0298195064d03f67b58f6f0836032405c80b701660c8c79a80e50dc637947b080510a9e076c7858f6501fa37940188f61040e3dac0648e550d8e1b3c8c1878106a609ea2a7c2071ed603243bb843d06a71bfc1fd83171ee10c8e0378f6b1ede106c10380b70646121c1a9805900a200046f280e71ec2153c7b487350d3f0904122823b1eb9153e0288de5078e33521a9c2071ed603243628777087a0fec1f98f671ed233541e0935d1bc90c8e7b7818f00de3dac20d820701920c8c193c71b0eee0d1421e4323835a081c0288de5078e235446c84990ab1081e7b580b91ab20ec41038f6d07720ecc6f28f6701ce037c0728355014a3d847368f35074e3dc42a18271064e3dbc191818f20ca0d4c24e80531dc50c9e7b582071eda0ee46f280e71ec20ecc7b380a51ee209c420e83b101720d541d3848701ca3cd42a180df1cda01bc06480b5064e3b8c029818d0c5e1f5c1c7c3031d650c8e7b582071eda0ecc7b383b91bca010c1aa83231ec90d4e7b5841b00de032436f834587d60fcc83c8f68840f02e41a2859b20fa081a1a2cf6b019202e40598d5906a63dbc1a28f6715860d54678858d0a9e121c24c8ee3032a0e3c7b080e301d239b479a853f0c5e3acc026921c8c5f059c68891e2864702d405b80b325fa0c8a1c7c0b5016e02cc1c78e6d00924bf41918f64871f3dac7b882711ede107406480b900de225c3d38f650bf62bd41f482ec868b0d147b543539ed644547b38345876a41f46f24317814a3d9a181c15b02be0bd66bf8f0a856f1c84120824507de3d72140ce551bc909ee042815b1e3d081e6f28f6b076a2b0c7b3419f850209ec103819f062e16cc2dc875906a60adc53787b321e5067e18b819f19de1fd43b18281040e09ec537875885031e242f2828109fa0ada140c4eb0502067c34f82f71b2a294437742818c7e4a6c1c7427b95060c0c3c48e3d04f60bc485c934b03de0a02145d12f068909ee1818a830f1238f4145827b033e06e415b427b9c7a1e241818a8309d6452c04b862f04f616fc17a88788c5f0a9c89843038f1218bc0cf8e3d150619fc1038759027b33bc82a87eb0fea06b43a68763247e0ca4147813d06062082055c0ab104118be3178e3c8eb32db45de462f89d648a40fa85bd063606ac316c5bf0b3916f6317862305e6162602086ee8a0305345d48c190ddd0a361468700867716e450a42dfa2e24342145ca150b7a0042133c50b023645920fccd97206d077e28984ed1002))))) (q (q (q (ReplayFast.packedGroup 6 0x38c07cc06b1bc9038e03c8f6b0002026c0188f6d01aa14d406b83b901c5018e1aa83bf01ea3b8c07b8f0b032203b40188f6d01aa14d40e18129227641a438686cb1c663cd40318de51caa01361dc8f6a806301e406a8d5901f600c40928f67009a11e41aa812d1a2a419c07c85050bd238e49cb856b175d04967b58031000244fc6f28089083610647b793831ed100c600080d500f244fc6f280fb1cda00c4065853507620ef402d8f6b1ece1b3c13c837881f73dac06a800100f2026c282922b01f6132425e84790b8903ee06a800100f2026c282922b227e37946ac80fb1ece022420d8f6f0a9a411207dc079008a0d541de812d073203dc07d8f0a811301e406a853504f24e2456887ee80f3035429a815b00f239b4022817702e63cd4785818b024a3d9c7b580db036e1c348cf9389011237920dfc70b1bc9049603c8e6d01aa00046ac8d0d1a99038e1f58405064e10f203cc0d502b614d40928f6704da37940df8f3505023c2c03c8f6b01c60ec41dc83551eda181465140e38196395407186cb1ede1c3c7ec4281837e01fc06a850722e506fe1368de5006204947b3804d02b603540b681bf038e3c2c1408ee3226e3dac148834501fd0a467b58de5077212647b6428181e606446f280cb00a201bc7b58291220a0a040948419090e3da41df8cd485233dac6f2803101961b443628ebb010a39547b483eb07620ee41ab8f6d1b8a3352140c191220a1c6c670826b05920c647b2426d824a3d9c0bec001009a4102092c15b000204ac3f38f6a81ff395406586ae81c7036c0188e550d8e460c0428ebb07d60a0206ac0e31ece0efc06a40e381c63db47b5800102fa3dbc29d841b01fe3cd489f8de527121e44367815b0f0209e43f740ff800204940be8f6f01c63db47b580ff1dc6035409c90690d964e241e38de481ff00040cc913f01fd05f60be8f3523f209b213dc8071c6109b6000817d1e6a06747b580ff9bca03fc0e6417d82fa41bc771417d82fa091607e8de482fb3dac0718f6d0a86036c06a83b127121b2c367870f0f02245c0ad82790889038e7b58001048a04ac1368f671e6a036c06a83b127121b3c3c0817d04f2038c7b7853f22a509e600083eb07f6026c73640e381c6386c06a849109aa16dc218417d84da3d9c9c486cb0e1e3cd406d80e3000235640ad87e71cda05cc0be8f0b031606dc29f8f6f092209ec26a426d87920352122cf6b01aa09141e48f66848b09148fc8de4848b000407f81cd03363d9207fc15b02ee0b8206ac0e3000203fc7b38245228e379406a8f3509a6121c7b593890d8a441424c8ee31c620496785816d04f1035612280ff1ece03540928f6a81ab09b400880d5125909b600091471bca09b407f8f6702b63dac14882e18fce39b2148c1ad000235640b9817d04f71ae46ba426d848a038c26d42459eda038c61982450d363e6a122cf6d01c62f1207fc04d01c6356468a8355072a0fac07f8f0b048a04b401380f901ea3b8c136856b175e4bb43298c2909a109b61aa8d7707560ea4992886f1ed2121c06284171ede38c426f86f321660f7411f82ec81f703d4771819101f603e41aa8d590b02419483187f725da105c21583ab1ed23dac7b78487092e137c7188f6d0df614ec3d48522825b3fe4026812d1a290916071804d06aa34541228023004216b446e424581c6013468a83550c0908e617689c481ff038c07f412d86aa40e207fc04d1a2a01e407b83550c0a013408f40e39ed603fc7b680e3048a04b44df41c3890e122c1d3842b1edd04b609683551ed609b46f280ff1eda038c11c8ee3048a00042a1853b1e6a3dbc215819d074e121c0e18f0b1c6241a43658e551cda05dc0e641c382da41ea096c26d1bca3dac07f8f6d01c608e4771824508be3d9c9c486c5220a04b42a1815f1e6a121c0e1412da7121b3c3c086cb0f2612ec39f8487025909b60718001228d091600083b307723d9c6f2804d00c908e607180ff1eda3dac000823907660ee47b38de508e611ec1c0423981fe3db47b580e320de081e7b781eb8a7626fa0edd1471bc9070e71886d91e15038e07f8f6d1ed6038c1df8f67078e37949c486cf0f02057c39f8f69269e41e42cd83eb1ee210743f7415f8a8614ec79a8f6f0856413a071c01707623dac22f8001078e0efc6f28f670c2600d49c4907901361b1c7b483f50ece038a07fc3c301fd04ae89f8de481ff3dac09583eb01fd04b666a8f6882573dac23c8f67024a117c00089bf228e379401a93890d8a1b1c882876706ee004c1a78f6919aa4e0c24384991ede14640948ee2824b00041da81251bc903fe23c8f6700020fec736811b013503f6000913e81d34e241f6834f11fa1b1a073d24313cd037e29480de81c70d3c1bb40df97ae3dba064c5cd20c502de06893a7010902be8918ee2811f107420d8f7120923dba044c00100c101661fd876a800b0f140348001800239b406f8de501c63d840028f6f01d23cd47b5820701123d7412e80588113014403980e680b3023c05b80fe800300147b780e91e6a3dac29f841b040e032403780fd087a1de43bb877d23061c3c057924b010a000401880591bca0d447b08291011102be0578eb301d23cd405a830281fb3dac1fd80fd1ecd02be7b580051ede03a479a853f0836081c064803702ce02bc7b380fd204e021207ecf6b0172) (ReplayFast.packedGroup 6 0x9ac1388f651eba3d8419b8835055a054c0e8403181be004e0528355000a41dc6ac8013259a00c41d380450b3e165c23580c50c6e27bc0f682ec8027018c02c8f3520ee0024759887d00fa39b482980130b0e056c0b2817f26023c2a03ec00910fa018c28285351ed641dc7b480a51ee2108402c8f351d66356402484091a2a01f40ad8bb902de154478580f11edd01f629a80051bca016479a8d5923ae026c1dc890b0aaa3db2031c535000a37947b580d720ee3da40528f7108420024759803300c610ac7b78d371eda01f44e5904d27b601aa03ec0051bca3dac83b8f69014a3dc421080091d6600cc29a8d371eda0d5402f84bd01cd018e1aa8009074e01f4561400580c60f1c0048eb31ece41dc7b48f6b07da00147b68465076602b418a8c1a815b3d9c83b8f691ed600147b683b300120fb46af937511fe057c610409b80b23cd483b8f6900123acc01980d7006a016c7b386cf0f0210f41f583f31c6e39b2044d38901ae02b202cc0891ed614fc06d80591cda02bc7b3800101620fac661815b013606b483b8f6900123acc1aa805f08be142c0c090f51dc60f5c019854681630164736809b016201442a340b181123dac29f80db20ee3da420f818f00ea1b7c02c8e6d015e3d9c024809b00ee02247b5853f01b641dc7b4841f031e000413580b11dc602dc7b8827104ea3d847ae8f9d02b6110438881b6816f0d54437842d246619642d18809093a1b92058c0091d6603bc0578f6701123dac29f80db20ee3da420f818f08821dec3be913b0e1e478c09392ad0376121c1648f6d064a33c410e8f64815f026c02c8e6d01123dac29f90771ed200d42a3409b81123dac29f80db20ee3da420f80091d660ec41df8f6700760d3c1f68035087a37943bd83c50ed24aa47b64089a0ee3da404484191ed502267b2809b1eda00247598f6b0a8602246f280331a6d022602c8e6d01363db47b5854301b63dbc044800100ee09347b881a920ee3da421580af018e39e4135827d1eba3d8437f877f0f461e9c7b385fb06aa0f04123409b81363dba057d077000202c40d48e7905d9026e83b8f69222a3d9c7b580db01360ec41e28de5271202b63678781268d026e0048491222a10ac1d3835f01364f8c018409b9bfe16cc24884d881130ec444a408580e2062c0ae80d280ff002475980ed01de02ba03cd26d0139018e000870a80b300247598167002501361db804388ca26e2009cf6b01a20024759803700c63db40218f670766119459280590daa004c10a404380c63db47b580d100123acc01b800106aa01347b483f30832021405b86db07620ee43c08de50882010c370853b264a3dba026c04d000206fc0048eb3006e0f3c07f40639ed6018c03c80d100123acc01b83c5092212647b78ee300d603bc3799183045e2c94042810d1ece0fac22f80430e1101e60318f6b01a20024759803700fe0f1466a8f6907e6106404286d10db61d943c0844100f2334488a8f350a7e3dba03cc535078a33547b48f6b1ece10341ec85291ede144c4e540639ed6002475980371bca1f9c7b3807901fe0fcc7b48063077a335203ccf6b1bca1f9c7b380d1076201341aa91151ed210d47b78ebb07e61b5436d913b0f02110429a806b259a16cc26c406b80123acc243849927223b8a031c3c9090e0024759804d270612647b78ee3032a2c8483486cb1caa0f2c6f2404d87620004031804d01f1018e1d880011ede01e4035806280f301e483c407d8b5a21f41c9407987623354243842500020fac2028f6b1cda034420d80791dc601ac148407980de0024759800101de06546d28b2104d61bcc72d91831cca3cd2031cde50762335424380091d6600cc785907907d610147b582911cda0344771816504f60212026c3b1270601347b64031824600c202fc3eb07e60e540248e6c808b0d541df83a7082e3dac6f280091d6600cc29a8d371ed900c60188f670a6a3dac0028de5006a3da41e18cd4806b4e24568873e8063002475980311dc603bc7b38f6b1eda00d46f293890d8e08bc08740359ece3dac7b683b300123acc23283c7137100c60188199015a06647b38f6b0a6a35646f293890d9e1e0439f8f69269e167c2cb90fa806315642158eb08013035403c803100123d9c01a8ee301ea3dac13c8045211e379402f83e51cd90116281857708fa44dc2ac81a7213d00d67b580fd1bca00d407b8f0b00123d9c6ac8089271210743628f71220a15cc2438e30806b00247b380311eda000401a83b1076e076a01ac0631e1601f41228f3500123d9c018807901aa14d400080350d961c3c7198e6d00ee0114915809b023e032e3ee84d680fb00247b3807901aa00046ac80cb1ede15447b5827923f2379402f807d1cd9032e0318f0b00623db4000813920d21b2c09580091ece023e9c48f6a80fb48ac80f809a80c71b6403180310ab20352031c07920f500d601a931e801300240be8de480133dac0048e6d00c60d1402fc0311eda0ee472a86cf0f021b2c38780cb00f2035429a843d0836107420c8f6f1ee23da4892807d056e3c2c7b08e33011e3cd2004c0311eda01e4000922b013610141f58f6b1ed210640be8de501ae0ee4071877b0ef2467c859805b00be00248f7825d07b6029412c406386aa00c47b6800101da03d407b8ee31e1606440318e6d077e070c09486fb0f02)) (q (ReplayFast.packedGroup 6 0x14446b5894c81ab07cc2b58aec81a7114c82d82988027192c00940c9961e1782063c4ef046902f68dd91d519fa006c82581aa816f10cc1b540b38bda0862058c5e50fc102b62f282fc814b0a8c619409f8bb23fda042c385002e13241b183af2456440c6c3407d912a339420a406b899a12fc03589f10992280c42184a5079201f42858e9b02362824319863b13f625d42ef81df0616268a03ec06b099a01f404f89750bbe021204fc07d099a01ac0fb8a090bae283a03ec06b099a24fc25f89f1013e07dc504863b00fa27ea04fc06b099a1324551893f097e27c450185170c9225d418985bb141218ec8be40858b76282203ec44d134501ae2dd807d097e27ac03584a5208501f603e91e707a201ac25286690fd61e5c25f92c913de40244fc4081870a142426484bf023617243558ef3196e352488891a080fb01ac25286690fd61edc25f807d057618fc69389d52472282a03ec6690fe61ec43f587970f6e349c4f789d5127a0ba40b089f880d7132403585bb13f901ae2648a01097e27a432184a51d51017e2dc89d8808f17c43d688110f35002632385f10101000604285bb0b5a000401483a9002207dc30c40018d4201ac02f85bb010a16e400485ad1aee01f40238f631ac221342ac85e3002207dc04f86191a72162c1198d4f057e0002042c0850bc6363a042c5bb0b5a35dc05285b900fa017c023806b0d4214d4303886f03ce052c80a855d0ab2213424384970932007c1b084590d0e18dc7ea80b1057e43ac00280b3010a02b405b408580aa01fc04d81490d76028475f82c904de02143ec90ab1dad02ce7048dfb1b8637646e3807526f209bc98c40ad817a39bc06380c9016602b47ba40c9815a3eca063c0ad1de102ce0ca80b2817b3d5c7dc8e231ef63bdc0c680b3843e206c6df40b181660ce405b841b1eae3ee47118f7b1fae02c43ec40b7857e3f6a059c419083e0d2c7f080b1859218d2056d389076a3312052c05f00d6140c6e6409b937a27141ea89b680ff1ad450740098aba43bc2ac400182922834004800080fb16ec2f186a10b5a334c172405f816e13f402f807d01621a84023809b0b72149c29285e30b5a276404f8719015a28340b180b3199e0a3c92e858b0b06029474c807f0fda3fca059c5bb19a5017e2f185ad0b760cfc0348525008e01f405885ad0d42178c30685b913b2027c2dd85270b1615dc2c1858b0c020a2492e92f9264e02940a488cd0a56017c2bc901509223b6c2ca82bf0cbd02c629285270bc60a8405885ad067d02c62dc85250a4e0a844ec80470bc61a840638d51050a183203ec1f70b7600442f186a11a7216b403e860c8137026c2f785e30d4218342dd80111bdd026e04d8047016e149429382a1015a02c42dc85bb03e245fc05985ad24ba01ac9928ac300523b6c1fa815105860fdc53f40b78b5a16ec6fb40b3813602c427e85b90b5a16ec6fb85270bc61a842d685bb1ec60be415a865d0166125482e82ee8167208c6a740b18b76011c92e85e30d4205340d480af80224172056c5bb008e4974056860f19a61402056c1f7002218640a48bb10b060296576853281371a842f785e30c19011e2dc89d90a0a07dc023406b89fa178c350806b0aa6152c0ab860d0a0e07dc369408f84560942044c5db1a5901ae2dd80110b7201ac2dd91390d422cfc6b140818ace1764130858e80ff31cc5fe85f10c8e23d203ec0bd017e1802035c6a10bc618342d685bb0bc607c40e540638c8e080202fcacd184e2ca453a8bef01020a5467b856c80b7275c9ad893e80b33e8c7024051966a17c459940478bca162c2d6928d008e0eea026d275246e0e4a022c619176235f2021c5051ae100d6874800480670bc49958d8302ee0a2a018c5bf0021004e187829511e900261fa8adb040a2df2002c001000a0efc7b3400580263db400083b100123acc0028de5006641dc7b4846501d23daa009c001076200146f290771ed20ef47b580891ecd00060028de500023d9c7a580311ede004c0008f67000a379401a806b20d21b2c0474035802600047b380091d663db46af80428063004c0008f67000a37940048eb30922126c7b684810099004e7b590771ed200047b380051bca4e2401a86c50a6a1d9429483d90a2a3dba000c0051bca0d540098487074e3dac2158f6f00023db402283b903d500061aa8013090e0e9c91992cd00b23cd46ac807f000202cc064813a800310ac7b780051bca3dac06b8f71082e163483b8f6900ea3b8c0ca803100023d8413888a51eca0b246494031800a379406b8f7120ee3da403a8f5d05da09d444b87a70bf5000602c8f3500023d9406180c5066e12247df825b04d1004e0048eb3000a379402880591e6a41dc7b48001014a3dc42108f6b01ae00c4009911509323dbc771806b01de0654379913b1d1e1bc48c1826b04e23d947ae8f61066e0ab4120825b0b5239b2009c0131ed600146f28f6d0772081c7b580051bca3db41dc805b0062004c1aa80591e6a41dc7b480090002067424d89b7039a4acc02f405b8062004c0028de51ed6035c83b8f69014a3dc421080091d6600cc02c8f3500020fac0318f6d0772016c36787811e7a10f47b0853b1ede06742158d7d0471018e0028de51ed6035c83b8f6908420024759805100b23cd4000911509323dbc771806b01de065489d8e8f0de2) (q (ReplayFast.packedGroup 6 0x47e1b38fde821f043c31f86650fd61edc69389f8821f0434074870313e9043697084f108e20434275866114d226ec2f483870b621ffa086d16725b503a608680e90c8619943f587b7021e349c49e410f89e627e4321929a821b1294086810f023e2a3454884f114c629da08fc10f09fe13cc62a8a631929043e1498a80821b041c25284b1021a13cc970810f14c61c5c4e0410f89e613fc4e6410d926a0174278892f14c624e2083c107248a0434252819f13e613c443589ce821b19842768e40820f2f5c16983d3096242848808ca90be216d44c040e580ae039438581d481ff0abc6ef83b71ea503f617985bf098218c207dc92512c206cc4b640f9841e216c6af40f79cd6099a078c65505820d640a284a72415036e18785df0e62205c8b5407d80fa16cc055407d8156267c07b80db125203c403e80fb133901f607c8647133218ec03e84a50086266c05585150dba31240d681b30bbe263c681895e81b7267c06d899301ee17943238043133614344cc85150d26203407d899d0b96268207dc5b9015503e6021899b09da266207bc99f0be2268206dc99f0086266c05580f7013616e44ce8663132e01f405584c1132a010c4cd84c701361e644cc407d8086266c05580db125201f44c7923103661a6c85b897701f242ba06dc0ab006203ec06d895f01ae02ac4c78d1d216a25da07dc043133603e628a899881b7010c4cd80db0a1a142c4c98999132a1e6404d80f78b7e02aa06dc0ab0b7e02ac2a492290136010c4cd80ab19961bbc259884719ba2652021c0ab0d3a035c4d08043216e25dc02380da808701f44c78043015648c42839247134219fc26584cf098a265404d8549132e211c22486ef0bd6267203ec0310155010e05585bf013600044ce804313260dbc4d0899909e23b4a021c01101561414021868500fa1bbc17980f5a0ee1f0a021c5e5008602aa078c031246103be035821a81b716cc4cf40ab815626744d189a1010600044cd40c78bba215a055c9a319de1fac3db8d271341020e0558d690106036c07880c681b702ac06d85d703ee267449c8cef0fd21fd480987631f1e26bc00889f50b6a14548ed8a048157036c2eb867d01de03d419d899d027a02aa07acd690106036c2eb805f12dd03be2ec85d7125607dc4e840db9ad21edc6938d690106198406d896f13b235a404180db12de18e429a83470ede13f446640db83ee33bc3f4901313ea145485d40ab935e0a9c0558a84810718e42ed80db06161dbc276824101de14d4120808281b718e492982410a6a020c49440c792d6257c6b484ed0a6a42f489a86610c7214d425284b9096a026c00b892b263a429449240838bb6020c31f86390f6e1e143cb80f5133213b43b7830f131e00441d88d2721f2202c66c8995210e473c3d78ea1018e036c01d85fe81eb176c330863906161dbc0cf83df09da34bc2f889f713b20aec4fa40838c7e18e428a896b1332176c18586bd13b633bc3f5874d0ede082c1ef89830f7a2c3c04140f18a2a18e46b480ef926a494c4b540e993ce13cc499409b81362712065c6ad0f9d026e065809b0be216cc4e1408f8bb6023a04dc0e9002226944c883091382175c31d859d01de24b432889bf137a13cc0a0888b26be10fc04d40ef81de16740748011134a264418489c10bae18ec06589bd01e226fc7d68ccf035616cc86340f189da145434c40ef8022035c07489631382269414a872f132103a62dc80cb8196271c0f891671381032e49689c70c72004406589a5062233bc31f87eb0fea483c3b189b701d2199c4c840e980222694188828f052a258c0fb89c10bae15048f889be81cf1a7426580e31ace36342818677108e104c2c08c7881c7189c22988470ced035e06b80e881bf0ad413282f12696162206bc0df01ae252c278895081af037c06580d70a0e16fc2a48031087e254427781ab129a49e418d40df8196035c28385bf0a9200c4073895512b215942eb80df0c76038c4a5843f12a2461c0d5894f10e20c6a071c94901be039c4aa836f06b5035e4a980df01ce255431d895912a2175c48686470b66255a065c0cb090a037c073895501ae256c69685d712b1035e2df894901ce2554065894d06e2121406f8ed312b1032e07389550196252406b8cef0fea1d8c3f490130fd600444a3892301be206c40c80e3128a405c85d90550cce144421181ad035e06c41388ce723021d244a540e38cc233bc3f987b112a6041c07140d792b603bc0658011128e252449180e712aa1cdc2d9894f12ae035c4a991d309f2145c256817881df0bcc2d9895912ae250c32780e712aa175c06f863b0be210e47de40cb819616fc4ad40cb819610e406f80e712aa198408182f119de34b43f985dd0f62252c00b8717129e124c4a991d322c5032e2df895b087201ac67787eb0c7e037c0738955103a08dc42985dd1282032c4a540eda52a3f7a06fc0df01d3256c073895519de1fac3db8d2712b1037e2df801101bd039e00085b901ce041c2dd894881cf256c33487f30f62254c2dd81f10022038e8e98d6d12a1037e4a383091289035e34e8923090e0c9406b84ff090a252c2658fa701be2daa06bc9230622035c4a58ceb0b7e252206bc3250c9a121c06b80df1c960a1c70a8949094a25341b8878d0a3a254206fce810de9035e28292bd26aa339c4a484a50996) (ReplayFast.packedGroup 6 0x5b42b040d3a0f23622068c8870c964bca067c8b31146347443b40bba2ee0b7a053d117223d028601888408127002c08d84d91c19021e3db857c810317746b94049810e02040dc8b0f012602040dc8cef0fd61edc04380490bbe09042ba86391ae615fc1b3801126560bc415a934d014202ec09940a1946629ec91e8a9e812702040dc863f010e01242ef82410aea024c008932b05e20ad49a680171ae640a409986c315262a7c30d85170919024e04081b9161e021a040c0870bbe090433080a1014e33bc3f587b7019e142c2ba811b0d5638942bf809306ce3f7c04091b4819f021c050850b048215d408d8624814f028404382410cc20be412b40a18bbe18fc12088cd046e297c67787e9202601242ef80a1143e284c3de85372175028667787f50ec629bc5274087814206e4120857526560bc49a68109056a021c0cf85df0c7e33bc69690291ae61fac185861b0f0a0e6c23481331785021e0cf85df04120284008932b0212021c6b9830b19b219a48d387eb0c361e1423483a117850286043830f0e52028404386690fd61edc12090f30b6a2c2a050c19f0bbe198405082d5180902860cf86690fd638fc043830f25922e4c3f5819f0bbe20bc60140878c7e067c2ef82368093056c08183130bbe09042ba80a709f20ad4024801126560bc49a6914f033e13ac0818d730c2a19943f587b70afe0d9c87b81331301012618985df014e33bc3f587f50ec6164452f80db065d01060008577097a00dc14382ff019d00de01b8041010e483406780490122073a043c049012215dc0e7404980160be401b80410092021c90680a1019f002c3e192268143024400580d2810f0124048800b0aee034a024c037012201040058d47009248342bb80a11382474404381030bba0b8a050c04100160282024c0491cc600dc048804100163d1c7a483f3010e028660380a1228e18847a140879382040c61340378016024443e80cf05f2034c024809110fa073c24382410932124483c8f471dba3d340ca8eab1cc600dc7a480d107e6021c36a913b1641033e0208d5f00ef0d5474840498122157c020800b00921c740678c070aee01da067c00b05f1012600582f910fa0244020800b0abe073c024807781a60284067404980ee4d643488049142d03fe02080108123046c020801101fe142c43e81130122025c6d18115832e2f5490888208227142c93d804103e103fe229835526f50246229937b008202441cb40d381d6040c8c7404b80960abc1d980fe80f7146c020890b18f1012e0938dda80830efc87b868d008201ec72982c5073a135a020c2a70016394c87b868b00820be402581ef002e394c309900720f20e741fa8ca5029223c2020c2c51c99002e229865d056a07dc0058017097e02ec1be80d30c562f241f1814d0742197486b8a47009e1974098812905b20102069c2b503ee002c05d865d08a60e8436440bb8cba114c87b868707420e741b440b38d460cb2005c1f70016034c2e0400b83ea04ac08a800b058a09ca005c2b50016219c32e845320b602ec08a812b02620bbc2f6850904e60cd4059802126d21482059c5ed0a120ad408980b2822b002c05d85ed0a120ad481691d8817704ac22982b50016389c32e81f7072e046424181150bce02ea08cc453056a002c713812b0cba1a3408c8115017738d416280bb00f6004411082e68233002c32e82b50a16114c71381f7072e04ac6af8011023247649ce849905dd046632e813102324da4177412b80160ad42cc88668017002c34382c908a6121c1d183a520ee4cc40958577090611f478491b70932447c2ce91330dfa335c3778ccd0ad20b5c20f80f31cd21c4c6b0825d079a37c4395918b232504ae229868724061a140fb8397205a114c343920303ee0e5c83b862b09ae07bc6728501058a025c1c84129a0ee1bbc839814c80cb1bbc28f806481a7130409480d3071a0e0c1c4812b0d06336c2d7922d029a0b64865412b81a604a415a858510cd034e09582b524f613042298b690cba16f4179827f01a504ae09484c1056a1974229868708f60d641b485b7009e12a2094c4c1246a1a2c85b40b388a6120c43e80971f76368c0f4814f1a6602cc2084127855e0ee407f41258262116c09281190cba4e9469a4125877e006c0108027024e0aac2378125058a4562093c823058a167422d82bd04e61bbc2d54125828616143c3411f8372310a083c11f26b21a440839316823f114c6af8f73094504362c58ed0820f006c00f9305026903b658c91af0bba319a074c0e9094a198408380ed021a047c86e8b2703ee1b0c25a85db1071047e000810d01da041c074811f1a5a2bfc04d87170445047e0768aff0136041c252811f14c23ccc08d837f01ee39ac0f7838a823f03b457f809b020e047c0e081c714624d142178a84823f2bfc087c8e901350436083878f094a48bc04d80ed140e0e246c6845708aa20f481c40ed81da3bfc6cf40ed8bae041c252810d19de1fac3db80ec821b04342eb80e91a5a1b0c18684b6821b041c96f84a506ce19145c2809b06de0a5a083d2db0be6459c53440e9820e049408784f1021a129407489d51396190c08f8ee4820f043425280e9023e041c074810d024a3ccc04d84b10cf621b415d89ec824b0434252810701d204947998b271309049608684a501d22c9c08784f113a1)))) (q (q (ReplayFast.packedGroup 6 0x61404980bd087d003608d8007007a00444da89d91412035c4ba8ffb0f7e349c507400793b228244eb85dd000e026c1b7800d259e417a006c007002208c2003c84313b2001c006403d80d6090a006ca0901ae25d44eb863b141e1594006803d127e016c27f84af136a0044322836700fe100201ec975007a035c4eb85dd0c7603244da8ffb259e1a0201ec313061e24fc06489b4801b25d4004830b00f900260018a0313ae13dc5048a0f0aca175c31d883f0fca1fec3dd87730fa21e5400489e5001a25d495a835b138e0d9c1ba806b1fbe27ec03f9289127e016c819809f1a2e0ffc2288225045204fc05b400d9412283c4eb800913ca175c31d8a0309ee1fec3ca800d13e2145c1fc89fa801b03fc01b4009940613dc2eb863b24ed001e0fa81ef01dd000e00187eb0019000e001866101561d340038008805f0d9c07b4009801200366778002801320a427e87eb0e9a000c00681b9115e002445d400d80e201bc03982f1265600bc73991571e1d00260388073060d000e05088290006002440f40039082000c188806f00e616e42d98837001a177c2b182550af50036037807311020a5412787330ebe0ca2001c003108a028442880091092210403785b90b6621a441b85630a610026006883310821a74004807100ea01bc039804d0faa1f4c38387550f3a01e4000803d09e634146b284e50a22011418884e7227a05ac2ec925f11d50116420869d0006029c05088c3008a231201ec0a100e201cc01e404d90821a74036804d00f301c403a890f09e634146b284e511f21cb4480404d80ea01cc026406d908201d4039879d000201b4026c5d3009901b600180a70142232c487891b062213cc31d88010bba10fc476400980060034432800910821a740018861014e01c403a8d051aca216442e80458a0601ea006c00300e201d400688611a2e00263cf875500110036050882901420aa400687048013000c050807100e6213c6bc8850800f01c40398d7880072104050800700060bcc001804500e201d40378e8301a63c82001c045001201c403a806f0f860c6c0368003133622241878f271d16364c0ba807500e61a6c6b19275117646fc45a88bf0aca13dc6aa400380120114036831b0f8601c403a806f00e635e43aa8f271d16364c40a817502e605bc7628f4f000601e434b400380e201cc6bc87530f3a01d400188ad1a2e22a2001c07100e635e43aa874f0e8a056c32582b10612028c001809d033e14e422f8854813b1a042ea8d7480db01c403a888d11662324453830b220e1d4c3ce8d17118d01160048071008a1444036809d111a22cc453830b220e477c853409d80da0114288800900e201d4039809d019e35e497987530c2e192c3ce84e911510276038807301a22222036c09d008a3f3432b911f00da01c4037925702220bcc15a8e5706ca40e477c409d808a3f340388073013a0bcc787409d80e201cc18d8f10808b01cc05d809d008a01bc73e817324ae0c6c7cb40bb81760132069c17324ad02ee02280d302e602740b7864700e201cc92b831b105201f405d8c3881a7011404e80d30caa163403780731cea06847f48e731f8e128c2638d7681a716349a740bb80e63cec7ca853f0be2245204ec0bb008b0024022823b047a03148b6404580e201cc78d804500e601c478e809d122a17c4026409d80e201cc72480091e2e447c29f853b1e023c6407080d31772101c04e801f1179034e03880730ce63c3a022c07100e63c6c34d8009008901e6323804d8b6620da022c4290bde392488f807100e63c5c022853f1e0203845dc840700f10116038807500e623244cd889d122a35e42ed87510b9d0026004804d008a01d40378d891d2a340491481711cce3a4c29f8832809b0024026806f00e633d493a9078809b45c46a280bb001201c40378e58808b002429781a3033a362491f90788013002488f869b065a067c04b8045001a1e0c02688e5118e22e447983090c7a1fec2ee85b91211013634d807100ea345c28a879d1026013446190a708964524453404d80e201d468b879f0eaa01cc6bc8824808b01c403a8073119224144cd89dd0c2235e2006c07100e64644006803d918e35e445c400d8f2a01c403a8d16801305d400440078a0e001c004d22900ea01bc039911f001233d405d8d008013447c999809702aa2d0411f814d018a0f9a003c69d00ea01bc0398007223e46f467a8d6f2376109c426400781424bbc2df85e5009a141c00384c5108e0b1c15c8282800f013497785d502b601c403987a10212036c003803d0012034c12f8f191e260edc6e840098a0e05bc9aa4007a5de01343d080db0a0e056c0378073030e001c0e29139001a011408c85b3024e20dc43d80091105036e2c38392801b028c006806f00e636d473d8b5d1ced034e051800d00e201d47978dd51d462d74794404da5de1a74069804d099e036c0898af7080605b46c4404d81a6046c283804c81a74bbc95f80d302e6035c09386090231049e4148295103d046603a806f20f239fa084c06f00e62304447894911a2233c187829504a6209a069d2bf01a64afc283810925de1a7421b84c5108e01c4039811904be3c3a08cc07100ea3c82089c50702ee1582084d2ef0a0e1a742db84cf01b62bdc72586e902da113c72e842b1b120e741f440db8d3a133c283843701a6) (ReplayFast.packedGroup 6 0x1ec008901714d634940528d2d1cbe143c51d40a58b8632ba051c0a3064a33bc3fa87630cc224d400b91fb0155028e13189aa81430a3c6c7409f868e1fe456a4085810a1d2a04ecdad0b2502663768cac801b027c16e80a1061a2aec5cb809917a2030400685b30a8a2d8a04cc0a1061a027404c8bce81430b7404f8a5d152e028454e8cef0fd61edc6938a9a8143287404f80c1001a16cc52082051531027e0fb809d145a0c34583409d86160c4c526409999de1fac3db8d27179607dc583408986160222019c2a70d46179c019409383ee03041318006811f0e7c53c407f86421b342ef8b2c80f70b240a4407981b2063c013407581e2211a039c42d1a3d01c604b86bf136501be31d85df0bf901b60088021029101a62308c1680cf25bc2ed8a0680cb26a42778b1280c713cc3b7402b832a00aa02dc4b90966320a027c5bf004101360108208808b16ec010400380061d5a020c0030fad00ee0018e9c8057000c6d2402780064602012c0030539008e242836d1f560622010c01b0135007e075801d81f601248c7401b8046007400f8ce506aa42a415a8011004a006c010939d1c51008600f835500220ad4854801d0046009c010805a804f006c1aa8ce5004a42a415a804f1bd1006e1aa90a9056a004400d914d018a12ac35882ee80370d5485482b50022006c010c0c509560e94849401b86aa339401292710036008415a83a90ad605fc005804c804b42a415a80110dde032c17784ab07520e9c24380448047007c1aa90a9056a00440128023026204048a68cd50c6e12ac0a6402399ca008c24e812910bd009600f80250b2e4b32012c01f003a04c47fa862b06aa42a415a80bf1c51007600f81e3004e33941aa90a9056a0074011849d025218da011d14d018604da00ec023003a0d5485482b5002200ac1d483a70426121c17582ef008a0094066402b804e008c1aa90a9056a004421284ab029a04141774025804e008c00e8355056a0ea41d391d91c8e0e6200fc04106c2007c15a802500560d7401d814d0f0e00a41af82a5075a031411f8003008200a41b0801f056a0094015835d007605343c3835f054a0eb40618137018a085c38a80b900d2105c775831d0cae004416485c1000207c40fb84d919be074c16281510c320264373833d1d8e05a41f88f3104ee4eba01dc04106c20d7c00f8029004a00ac15a801100ce00ec0328787054a12ac1d6403b80060d741a68029004a00ac15a82db05ae0b6418e822d0fbe1bf438991111ac2344c2558b410ad21cac39180f303b20b148d686eb025e093401d870123163334359815d0d51010600880630082344c034404180da004403184ab00820b5c15a806f04660e9a037ccd702b21cac80a91ac80db018c008806d1a2601a466487df0766332a036c041202a018c16c82d705e60ad400882c900da02d4061819b035201a41d390650ab21b9c243845308b630cc9ce806f067a3f3c5d5406d8082018c16c90a9056a01b40388f5f094501c603684530936121c020901500c60b6416b801105e60b242ce86e700e61a2434686090aae0cf4619807080e70104179806305ae00442ce86e7090e405416c82c9015e1a2c30586a1014a0cf4038cc6900df000c137816900964de43ec8ddd1c561074717406d80c600441d380c5063d018e85482b500c633541d383ab029a030c2d085972355018e85482b500da126424782ef00de0e94998806280df35dc1d4814d018a0792036c04105e6016c05f83a50b82208c81c405b87524cc402d4063856a12649db85a52709016e15a9063093a16849c2404d8ab615ac0fd40458b1a0b2466b80cb2662056438982d90e561bf413780450ad2226c8d681d703b2326c39140458f4a46b2020c59d21520ad43778041008a17041d583a9017e0352022d0a9056a1a6c2d990b7075612642478ca08083418c2cb85a11c8645043ba81a5093a04da01ecd27196643cc5a54017935606cc4f9400d85ee16cc01a40098c964512003c04500fa005c4da800913ca001c00689f1007a280c0758872807b005c03e804500122794003800d13e224fc5078001141227ec31d85d708990036005804106360be40e780eb1e850026507803d140618f40228017136a08c40268a090012175c0068651127d013600b805f0b5a03ac50685f100c500f601e85d70002282201ec04d0c7a011403e8017136a08c43b881ad007a27ec49f844b21ca2e9c2888ce713ad013627789fa808b25d400b89b500fa035c0478a0e802f005c3768a0c802f13f4504801713ae17746ce87b50f96283c03f91c6802f004403e86a30bca27ec2dd8a090c76005c003850d001a27946bd89750896283c06f830b0aca08444c6864b0f8a349200bc01113f624fc022801700b601344c6405b802e2794225807d028213cc1868249203a280c28884c3050d013600882b505e219740548ba0808b27ec03e893f028213cc18686a313e2375c271879f0eaa441c4c682f1265629445b0935f1e4a10fc294403d864a017c504800713ca00344eb837309f6283c1188ed2801b179c04b8919007a10fc00680e5200500f6003803d1406054c1e889e513f613843ce85b5102642c4506403d8a1a001c4f28549001a280c619829b13f5003604b843f2252400c8ea81aa800f210c285811b13b2001c760803d058e18d400680971b46)) (q (ReplayFast.packedGroup 6 0x7e03686ab24c2007a011d16712e5007e17886a521fe3ea49dc401d8082008c00e8cef0a6a1fd40248763003e288c58081b30655007e011801d0a6a15d402480410cc200f4512801f20a900f6011801d0a6a01b467787f50ec61fac3cb8f8f00b6009c4d485710001008e01e80511ad2010431c8023163601943b74023807a01446b480410c72008c0cf805e80470104011804c807b35a43db80410bbe0124030804d00790186024843f122201241b39129028e015c997405180ba0aec03080510001018601f804880a333bc8ee80410c7243b4028901680b701040248b1519de2c4417487ea807b01b467787eb0f6e00f44d480c71a4e2fea01fc06d007b39ac01f40238bae177c020857519de1fa48098507000242b40369055164606b49618b42803b0074020806d0046009c01e834119de1fac31c8063000100f60368023004e15d401e85dd011d00f631c804119de47743f587b7004601b4013857f00b600f2011c0410aea000401184f300c242b4696406189e633bc3f580410c7207f403185d50bae01ac586402399de1fd43b187eb008201d40118d2d10a617540308a2280eb06244298a2480d733bc3fa876300c3405c33385ef01410076020857500922c5400e905480bf466c4b9405d804e01b202dc6b70001012e2778d2c80831984055924722b900f6020804b03fe0d9c01e805b009a26a4322806c80b707fc0248b2f16222c1420787bc807b012c0ff83670aea1c9c2ef817b037a072482a80210c8a0d0c0d9806b007a28a2025c1ff0aea012c8df845f1a5a067c026d0551a5a367c0d684eb1cc1012e31f929b17f5011e2ee876c80830b24104403f899200f2012c02506a21a1c341820d0692015c53640258dde06ac34386830d0a0904192833314da0cc460c86a7051a022c04b825d0e5608b468591ad2316064c6669321004a107c66340118d4a141c008804100ae1f8c781803f098641fc03090ff238a02e439240418a0e0a9c67d91c5038e3a9c395808b235a064c87f403d82364acc805837e806b429c5c54027a0ee479a00dc5150001005e06c8026801b1a8c15385e70f160006000800d002e0ec400d8982802f035c00b804713f1005e4fb85b3000100362df809a8003001c01a8149000e18fc01e929b007a005c003800d00820224025800103e2202c0cf404b802e0904003804b19dd010600689d91795005e00b803d000e33bc3f587b703ee349c4fa4017960e00d4589803d000e33bc3f49013001a0c2482a9017217617c45a480410a7a1ef41018016808300d45898309000e415467787f50ec6199c06c88990fd2404c85d818f202e09c401e85f5001a056c020403d807a001c67787f50ec600d46068bcf169629bc574404b8fea1d8c01a8084807b07dc657800d007a012c04b82d10041012e025803d000e003415d8cef0fd61edc0268bcf0612415462f8cb3035a212c087404d801a00f4048800719de1fa4809804d23863262026c007001a0aec62c8081194d012e01e8007001a0aec01a8c0b17e600bc8ce403d979e07dc0038cef0fd2404c006803d0612415485d813d035a144401085b50096141c6e6404b8612001c0cf8641139a17744fa403d981a00d601a804b000e06e42c68cef0fd61edc01e80330019012e0038035037215d4006804b26560bc40c1804d05e200441538feb01520232026c00d000e00d40dc804b26560bc40c18b0f0a5213549708fe50dda0a7a025c007006a06e42ba800d002227dc32d82f10742045a01ac9f500be0032015c0210c6100661b8809a802f19ec2319218801b005c2df800c802f0134003400d809a003400340138bba417a006c01313ea005c04d800d00ba276c47089f8802f006400880210136004c34d802b01fa18c407180f501f200d40e78935002e012c337928e806b0084318857700ea21f2015c5b30d36004466d802b09961be2015c011039e14a449a801717ae3d3200cc8310bce008400c8879005611dc645402b804207bc00c8879058a0b0c01580350d1619ac14c40358136004c00686770d1e194c27589f5139a33ac4fb4019802600ac0fa81ef201a00d423f84810d161a1c02d866f0031016e64b82c6806b40346b380110042026c07e84c10ce2078429488790d1e11d44fa89cd17ae0dbc7f8402b83ea07bc806802b1d8234f407e82c68057008418088790ce2146a009c1f7009a16e40008b4d153a2bac65585bb013600840088b89181e004c68e8fab11de06cc2118bd30eb61d743b087450f6201ec01a8c8300b6366421d85ad141a20ec84185f905960acc0154035809a16e42d68921058a20ec01a407b8e622d3414a860318c1013603d80210b7633bc3fa87630fd6028c006804d010a25ac03f8852810b2b9c5e58b4714de3022026c07b056a008402680a305e24cac3518c2505a23a7a03dc103010a027c5c38bcb00f63ec404c409f8b7601b2042c103014618e455d8aad156e2b9c15880010b223e24574407f8cf60134051863f020633bc01087eb013e012494d8085015d013603f80a50b8e000472f8d73009a16d405a40a580fe0034696407f80da028c2dd807e8147028c05385d713f1028e052800d1a5a029c67787eb0f6e1fc401080a3016e349c8b740b78e2e403c05740b59d7a2a62057c00d15364dcc64040a783ee27d2052c0a303ee00340818b871796) (q (ReplayFast.packedGroup 6 0x12c03789708027281400989ff006e003c4f08023003200ca009c00f005e00dc43a859d03561a3c80f8d4d09d6042c4e9805f0025003e005800e802f000c01e8988800717c40018021131500160028a4a8007000c01b80390052035c00580510c8e013403e8563003200c423640038006035c3238fab040a1d743a287b90139000e001830900f9000e01c85ef0be2000c06b807d003e0a3c5ab802f0bce1832001c0d70ac6191c102800300a64e3a001c017040a000c165800f0c76158c01582b3040a17dc2fc8647090e164c3e48763065200ec19540038d821d1440a875d214e0ca4195818f001e002c000801d2162000c01a402b8c8e1cf43a19082802f158c2fb85f90c8e187c00b820521061d1c3e393b2802f187c3238017059e1d1c01587c700aa164a00bc037088e016401f80530242005c28884a30051005e85788f7031a005a015c6c10e8a20543ae8697065601e419440158056005202cc0590029015e0108874809f009401a402d800a2a22013c02110ea009c7f6402b80ae00aa013c021009e3ff40138e16802300b4008400781ce001a02fc02d2461017601691d280b7131400340598cde001a02bc655000d014601689a8809f00b418d404d805a26ba025c02d136101260168978808f001c2dc8b7f0bae2e02022c005150d010e0028a1a8083001451f403f800e19d400a4035806e008443a859d1c2e001c00a80350cea3ff201ac02702463fb2014c02b0029003e00a80370055001600780050072277a010c04f000d006e00385b915c1001606b801b13ba000400385bf0b66278401680070b3a00141798875035626a40378311006a008421f845d17590086003800505e61a7457d901f16e9006e003804f12fe00b44d481b30622006c8574015800e013c00385bf000e16cc43a859d1c0a010443a859d1c0a00540058122802b4b340204005805a008418d8007004220ac34e800506a21bbc01b803f0996381402182c3002a00a40918fc48087001c3368e05021a01067e280291f9100fe00386770ca638147e58027259a3f12010c0070d3a42dc2678020800b035c00385b321d200143168058807b16cc00340398b72001a01bc5bf000d00d62ee800d060900ce0fc800080630ac433c867d040a4ba4166874309ba0002005c0070b7e16cc260800b0caa00cc229803506aa00c44014035806648d434582c519b500ce01a85b3006500d626083bf1abd00ce2608cf31abe16e432a800b020d00c6061910f2009002e022845300161974018811d000e16f411340318cba002c22980212522394c343928e805f1a6c003402d8062001a014c3b50135009e1db809a804b0ee404d40238966026a001c0dd0005007e18486f6803b18ec8764003883a000a008c63d16aa3054635830f1e5500361b7809a800f001c04f800c801f13cc000400d80da007c00e8011001a003c01391bf1cbe34b200fc011001a003c518401d802200340078a31001a00740078a3b1a5900760148011801e281c2f38011003a0a9c27a8d8e803b179c00880430d42003c01e89ae8023020c00789fc801b003c67787eb0f9a00040088bdb001a2ecc1ea87c100da16d45ec400d802200340008025003a01c4036401d99de4774007863917ce008c35b804b176601745e04011805a003400e8011003d0076006802f001e000467787eb0c7201b4038803f18fa00743b783091352305c5fb82fb0be24a5a00ec00f003a01a2017c00f00022f9c0178033003a42b2019c06d004e012c02689a8805f33bc8ee800f0c7246fc01f86b700963132016c149004b2fb4006c06d005a003c06b800d006600bc4cd8c11061204f40768025242e481a017c001212e009600784a501d24294621400d8292009408f81490002003c33487e920261d040068b8b133600d49748c9d074232e2016c06d005a142c08d80270c4900b60148cef0fd6003c31c819f21f21dba014c00f00cd008e5ed85db161100763508309007a1754026400f804633bc3f587b7003a349c8ee8001001e18e453290ec803b003c6778029003a1fac3db85dd005e15fa007c02d0052003c00e803701220aec0128bf117f233bc3f4901317f6000428e9340804b009405940378206003c00e802d0126269a016c32519de1fa480987eb0f6e003c01485750cc2007401b802d1a4e315c8e18c66805b003c00e9167176e179c035402999de1fac3db8029008e349c00789d4805333bc3f587b71a4e278a011c2630039003e1048cef0fd61edc00e85ed00da0ad4013800f06f6349c0118e1b265600a46e4835d081a102c8f7868b0c1a16d4125905d073a073c013866101d213547a8402986f600a4912843f0162051c8f7862309860f846c785b519824c9c125888480470dec48c400f99de1fac3db8d2700da00b4282801d004e08240208039001e17b4011840b07d210a48f78d8e805b007403680270412010401c8023003a01b41048041007207bc0078095005a015c2ba8049039e3724380907723de02b42da8c4700e5003e0368027003a082402080390046003a024c01d00da0bc42b74023803a07d40368cef0fd61e143db8367004615f42bf80e90c3619ec23389e2807300e403882f103ea025c28681ef058a04541fe404199de1fac3db8d27107900f667787f50ec6199c8189016804704947cf401d803a06e42ba80230092) (ReplayFast.packedGroup 4 0x1b8001004200e401e80d7009a012c03e800b0091000601e80570b3a003400181ab0bca008c01c8021000e00844c4807d1276017c00481410001000e002802900ae16742f2800f0c8e000c0d58695004620542968763065606b40da805c801f00e40108011130e00642b180030c8e1a54043880c800b015c2ce8021035600e42f28023005e003c01680050017000c005400d8042005c0128039001a006c009802b003e158c32780031e7e45e434a400d8042191c00186950022203400a801d00621edc0068d0e804b005c01c807700ae167406b80330032384c01f8fef004a009a019c0110042261a00bc017004218f401c8a051312274c003864b0bba13ec03e83091f79003e00780448063003c023402f801e010200dc00f003500b600780428057003c4024023805e40d200fc00f159d00760078b74800b003c0024017801e278200ac00f16fd004e0078ab48023000c102879b03ba203c30e8aca8017158c39d4007800600f400585e50bce001c5778011001e3232003c00b007a000c01b85e70bca1a1400a802910ea167400f80070726016c0858fef009e384a005c03d002e000c0098a05004600dc01488750b3a002c0d58d4d000200b4277801c8047000c00b803d140a004c01b801f8052002c0cf801d81ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34986 : (runProg 6 (evenMask 217) (s34986,get4 s34986 0) p34986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h31 h63 h64 h76 h82 h84 h90 h93 h94 h99 h104 h109 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R Z7808 u104 104),(R u1 Z3 1)⟩,⟨Z922,(R (R (R Z4885 u12 12) u76 76) u117 117),Z922,Z922⟩,⟨Z1949,Z5610,Z1949,Z1949⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6834 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z267,(R Z4167 u84 84),Z267,Z267⟩,⟨(R u71 Z1167 71),Z5012,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u122 122),(R (R Z5764 u109 109) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6993 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4607 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5222 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2370,Z6080,Z2370,Z2370⟩,⟨Z3445,Z7295,Z3445,Z3445⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4804 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1744,(R Z5469 u117 117),Z1744,Z1744⟩,⟨(R u116 Z2589 116),(R (R Z6536 u28 28) u31 31),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3696,Z7622,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3984 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z4922,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z5656,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6862,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z298,Z4248,Z298,Z298⟩,⟨(R u120 Z1212 120),(R Z5038 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u99 Z2233 99),(R Z5798 u117 117),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7059 u31 31),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z493,(R Z4716 u117 117),Z493,Z493⟩,⟨(R Z1604 u127 127),Z5248,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2417 63),(R Z6200 u31 31),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3515,(R Z7356 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 Z1799 99),(R Z5522 u93 93),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z6656 u104 104),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3742,Z7677,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4043 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1076,(R Z4958 u109 109),Z1076,Z1076⟩,⟨(R Z2054 u56 56),Z5687,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4423,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1317 90),(R Z5115 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2271,Z5886,Z2271,Z2271⟩,⟨Z3339,(R Z7131 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z609,(R (R (R Z4751 u12 12) u76 76) u84 84),Z609,Z609⟩,⟨Z1651,Z5275,Z1651,Z1651⟩,⟨Z2467,Z6300,Z2467,Z2467⟩,⟨Z3572,(R Z7439 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z794,(R (R Z4843 u12 12) u76 76),Z794,Z794⟩,⟨(R u99 Z1848 99),(R Z5545 u93 93),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6733,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3784,(R Z7723 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4091 u109 109),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u82 Z1114 82),Z4985,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2138,(R Z5730 u109 109),Z2138,Z2138⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z362 71),Z4508,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1379,(R Z5151 u84 84),Z1379,Z1379⟩,⟨(R Z2316 u61 61),(R Z6012 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3385,Z7196,Z3385,Z3385⟩⟩,⟨⟨Z655,(R (R Z4771 u12 12) u76 76),Z655,Z655⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5419 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2506 u104 104),(R Z6432 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3618,(R Z7578 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4863 u12 12) u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1898,Z5587,Z1898,Z1898⟩,⟨(R u62 Z2792 62),Z6789,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3835,(R (R Z7760 u28 28) u104 104),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R (R Z4892 u12 12) u76 76),Z938,Z938⟩,⟨Z1969,(R Z5626 u109 109),Z1969,Z1969⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6842 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z271,(R Z4199 u93 93),Z271,Z271⟩,⟨(R u71 Z1174 71),Z5016,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2193,(R Z5770 u117 117),Z2193,Z2193⟩,⟨(R u126 Z3201 126),(R Z6998 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z440,(R Z4627 u109 109),Z440,Z440⟩,⟨(R u62 Z1504 62),(R Z5229 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2391 126),Z6112,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,Z7303,Z3469,Z3469⟩⟩,⟨⟨Z705,(R (R Z4808 u12 12) u76 76),Z705,Z705⟩,⟨Z1752,(R Z5486 u109 109),Z1752,Z1752⟩,⟨(R u116 (R u82 Z2599 82) 116),(R (R Z6552 u28 28) u104 104),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,⟨Z3712,Z7637,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3999 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,Z4926,Z1030,Z1030⟩,⟨(R u71 Z2019 71),Z5663,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6873,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4339 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1224 120),(R Z5061 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2244,(R (R Z5819 u109 109) u117 117),Z2244,Z2244⟩,⟨Z3318,Z7070,Z3318,Z3318⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4737 u12 12) u76 76) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5256,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6232,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3522,Z7371,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4828 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5528 u93 93) u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2658 99),(R Z6688 u104 104),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3757,(R (R Z7692 u28 28) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1084,(R Z4967 u93 93),Z1084,Z1084⟩,⟨(R u57 Z2086 57),(R Z5709 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6898,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z334,Z4443,Z334,Z334⟩,⟨Z1341,(R Z5131 u84 84),Z1341,Z1341⟩,⟨Z2279,Z5956,Z2279,Z2279⟩,⟨Z3353,Z7146,Z3353,Z3353⟩⟩,⟨⟨Z621,(R (R (R Z4756 u12 12) u76 76) u84 84),Z621,Z621⟩,⟨(R Z1656 u94 94),(R Z5287 u109 109),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2480 u64 64),(R Z6312 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3579,(R (R Z7448 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z804,(R (R Z4849 u12 12) u76 76),Z804,Z804⟩,⟨(R u116 Z1858 116),(R (R Z5559 u93 93) u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2738,Z6758,Z2738,Z2738⟩,⟨Z3792,(R (R (R Z7736 u28 28) u31 31) u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4099,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z4991,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2159,Z5736,Z2159,Z2159⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6942,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4528,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1390,Z1390⟩,⟨(R Z2321 u61 61),Z6029,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3412,Z7242,Z3412,Z3412⟩⟩,⟨⟨Z667,(R (R Z4775 u12 12) u76 76),Z667,Z667⟩,⟨Z1714,Z5444,Z1714,Z1714⟩,⟨(R u57 Z2521 57),(R Z6456 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3635,(R Z7591 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4869 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5592,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),Z6812,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3858,(R Z7767 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R Z4904 u84 84),Z943,Z943⟩,⟨(R Z1974 u104 104),Z5632,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2936 57),(R Z6847 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z290,Z4208,Z290,Z290⟩,⟨Z1184,Z5023,Z1184,Z1184⟩,⟨(R u99 Z2220 99),(R Z5779 u117 117),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u63 Z3228 63),Z7012,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4636 u109 109) u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1516 62),Z5236,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,Z6160,Z2401,Z2401⟩,⟨Z3475,(R Z7334 u31 31),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R Z5499 u117 117),Z1757,Z1757⟩,⟨(R Z2635 u52 52),(R Z6572 u31 31),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3725,(R Z7649 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4020 u12 12) u76 76) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z4931,Z1046,Z1046⟩,⟨Z2031,(R Z5668 u117 117),Z2031,Z2031⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4356 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R Z5071 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R Z5826 u109 109),Z2250,Z2250⟩,⟨Z3322,Z7078,Z3322,Z3322⟩⟩,⟨⟨Z535,(R (R Z4741 u12 12) u76 76),Z535,Z535⟩,⟨Z1637,Z5262,Z1637,Z1637⟩,⟨(R Z2452 u127 127),Z6248,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3528,Z7385,Z3528,Z3528⟩⟩,⟨⟨Z772,(R (R Z4833 u12 12) u76 76),Z772,Z772⟩,⟨Z1818,(R Z5535 u93 93),Z1818,Z1818⟩,⟨(R u116 Z2695 116),Z6716,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3762,(R Z7699 u31 31),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4071,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u18 18),(R Z4973 u93 93),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u57 Z2102 57),(R Z5713 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3034 57),(R Z6912 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4475,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5140 u84 84) u109 109),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2289,Z5972,Z2289,Z2289⟩,⟨Z3372,Z7159,Z3372,Z3372⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1677 1),(R Z5294 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2490,Z6340,Z2490,Z2490⟩,⟨Z3594,(R Z7457 u31 31),Z3594,Z3594⟩⟩,⟨⟨Z808,(R (R Z4853 u12 12) u76 76),Z808,Z808⟩,⟨Z1871,(R (R Z5564 u93 93) u109 109),Z1871,Z1871⟩,⟨(R Z2744 u61 61),Z6767,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3806,(R (R Z7743 u28 28) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z4996,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2169,(R Z5743 u117 117),Z2169,Z2169⟩,⟨(R u116 Z3114 116),Z6971,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4548,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1421 90),(R Z5185 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2356 62),Z6044,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,Z7266,Z3422,Z3422⟩⟩,⟨⟨Z682,(R (R Z4779 u12 12) u76 76),Z682,Z682⟩,⟨Z1726,Z5449,Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z6476 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R Z7596 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z4874 u12 12) u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1927,Z5599,Z1927,Z1927⟩,⟨(R u63 Z2836 63),Z6818,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3862,(R Z7773 u31 31),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3977 u12 12) u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4910 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),(R Z5648 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R Z6852 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z294,(R Z4221 u109 109),Z294,Z294⟩,⟨Z1203,(R Z5031 u109 109),Z1203,Z1203⟩,⟨(R u99 Z2224 99),(R (R Z5792 u109 109) u117 117),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7047,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z484,Z4668,Z484,Z484⟩,⟨(R Z1600 u93 93),Z5242,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u63 Z2411 63),Z6184,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3503,Z7339,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1762,(R Z5515 u93 93),Z1762,Z1762⟩,⟨(R u116 Z2643 116),(R Z6585 u31 31),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3737,(R Z7659 u31 31),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4033 u12 12) u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),(R Z4952 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2045,Z5678,Z2045,Z2045⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6889,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4391 u93 93) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5095 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2259,Z5838,Z2259,Z2259⟩,⟨Z3326,(R Z7108 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4745 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1641,(R Z5269 u109 109),Z1641,Z1641⟩,⟨Z2458,Z6272,Z2458,Z2458⟩,⟨Z3546,(R Z7418 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z782,(R (R Z4839 u12 12) u76 76),Z782,Z782⟩,⟨Z1836,(R Z5540 u93 93),Z1836,Z1836⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6723,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3778,(R Z7718 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4083,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u82 Z1103 82),Z4980,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2123 121),(R Z5725 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),(R Z6923 u31 31),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4485,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1373,(R (R Z5144 u84 84) u117 117),Z1373,Z1373⟩,⟨(R Z2293 u76 76),(R Z5992 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3378,(R Z7179 u31 31),Z3378,Z3378⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),Z5301,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2502 u104 104),(R Z6412 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3614,(R Z7479 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4859 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z5572 u93 93),Z1893,Z1893⟩,⟨(R u62 Z2780 62),(R Z6783 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3824,(R Z7755 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4136 u84 84) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z5006,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z5759,Z2177,Z2177⟩,⟨(R u62 Z3188 62),Z6976,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4575 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5211,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2364 62),Z6060,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3428,Z7280,Z3428,Z3428⟩⟩,⟨⟨Z691,(R (R Z4800 u12 12) u76 76),Z691,Z691⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R Z2581 u52 52),Z6512,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3690,Z7608,Z3690,Z3690⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1936,Z5603,Z1936,Z1936⟩,⟨(R u63 Z2843 63),(R Z6824 u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3868,(R Z7784 u31 31),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,Z7839,(R u1 Z4 1)⟩,⟨Z924,(R (R Z4887 u12 12) u76 76),Z924,Z924⟩,⟨Z1956,(R Z5613 u117 117),Z1956,Z1956⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6835,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z268,(R (R Z4175 u84 84) u117 117),Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5013 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2187 u122 122),(R Z5766 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3195 126),(R Z6995 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4608 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5223 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u126 Z2386 126),Z6092,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,(R Z7297 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4805 u12 12) u76 76) u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1746,Z5479,Z1746,Z1746⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z6545 u28 28),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3707,(R Z7623 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3992 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z4923 u93 93),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z5658,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R Z6869 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4315 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1217 120),Z5040,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2238,Z5800,Z2238,Z2238⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7062,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z505,(R (R (R Z4733 u12 12) u76 76) u84 84),Z505,Z505⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5250 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2423,Z6212,Z2423,Z2423⟩,⟨Z3517,(R (R Z7357 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1805 99),(R (R Z5524 u93 93) u109 109),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2651 99),Z6664,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3752,(R (R Z7688 u28 28) u31 31),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4044 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,Z4959,Z1078,Z1078⟩,⟨(R Z2055 u56 56),(R Z5689 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3021 57),Z6895,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4431,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5119 u84 84) u109 109),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2273,Z5890,Z2273,Z2273⟩,⟨Z3341,(R (R Z7132 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z615,(R (R (R Z4753 u12 12) u76 76) u84 84),Z615,Z615⟩,⟨(R Z1653 u94 94),(R Z5281 u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2472,Z6304,Z2472,Z2472⟩,⟨Z3574,(R (R Z7444 u28 28) u31 31),Z3574,Z3574⟩⟩,⟨⟨Z798,(R (R Z4844 u12 12) u76 76),Z798,Z798⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z5546 u93 93),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨Z2723,(R Z6738 u28 28),Z2723,Z2723⟩,⟨Z3786,(R Z7724 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4092 u109 109),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u82 Z1115 82),Z4986,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2147,Z5732,Z2147,Z2147⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6936 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4516,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,(R Z5155 u84 84),Z1384,Z1384⟩,⟨(R Z2318 u61 61),Z6016,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3386,(R Z7217 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z656,(R (R Z4772 u12 12) u76 76),Z656,Z656⟩,⟨(R u65 Z1703 65),(R (R Z5423 u93 93) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6440,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7582,Z3619,Z3619⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1919 u109 109),Z5588,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6806,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3837,(R (R Z7762 u28 28) u104 104),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z940,(R (R (R Z4894 u12 12) u76 76) u117 117),Z940,Z940⟩,⟨(R Z1971 u104 104),(R Z5627 u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R (R Z6843 u28 28) u104 104),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z287,(R Z4200 u93 93),Z287,Z287⟩,⟨(R u71 Z1175 71),(R Z5017 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z5772,Z2196,Z2196⟩,⟨(R u126 Z3202 126),(R Z7003 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4628 u109 109),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u62 Z1509 62),(R Z5230 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z6120,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,(R Z7322 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,Z5488,Z1753,Z1753⟩,⟨(R u116 (R u82 Z2602 82) 116),(R Z6556 u28 28),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,⟨Z3713,(R Z7646 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4008 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z4927,Z1032,Z1032⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5664 u109 109),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2958 121),(R Z6874 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4340 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1228 120),(R Z5062 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2245,(R Z5821 u109 109),Z2245,Z2245⟩,⟨Z3319,(R Z7072 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4738 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5258,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2449 u109 109),Z6236,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3524,Z7373,Z3524,Z3524⟩⟩,⟨⟨Z754,(R (R (R Z4830 u12 12) u76 76) u109 109),Z754,Z754⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5530 u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2659 99),Z6708,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3758,(R Z7693 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4056,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1086,(R Z4969 u93 93),Z1086,Z1086⟩,⟨(R u57 Z2089 57),Z5710,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6900,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4455 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5132 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2280,Z5960,Z2280,Z2280⟩,⟨Z3355,(R Z7147 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z623,(R (R (R Z4757 u12 12) u76 76) u84 84),Z623,Z623⟩,⟨(R Z1658 u94 94),(R (R Z5288 u109 109) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2484,(R Z6316 u31 31),Z2484,Z2484⟩,⟨Z3589,(R Z7449 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4850 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1859,(R (R Z5560 u93 93) u109 109),Z1859,Z1859⟩,⟨(R Z2740 u61 61),Z6760,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3801,(R (R Z7737 u28 28) u31 31),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4108 u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,Z4992,Z1129,Z1129⟩,⟨Z2164,Z5738,Z2164,Z2164⟩,⟨(R u116 Z3102 116),Z6959,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R Z386 u104 104),Z4531,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1391,(R (R Z5170 u84 84) u109 109),Z1391,Z1391⟩,⟨Z2348,Z6032,Z2348,Z2348⟩,⟨Z3413,(R Z7251 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z676,(R (R (R Z4776 u12 12) u76 76) u109 109),Z676,Z676⟩,⟨Z1718,(R Z5446 u109 109),Z1718,Z1718⟩,⟨(R u121 Z2535 121),(R Z6460 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,(R (R Z7592 u28 28) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4870 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨(R u126 Z2816 126),(R Z6813 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R Z7770 u31 31),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R (R Z4907 u84 84) u93 93),Z958,Z958⟩,⟨Z1975,Z5636,Z1975,Z1975⟩,⟨(R u57 Z2937 57),(R Z6848 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z291,Z4212,Z291,Z291⟩,⟨Z1187,Z5024,Z1187,Z1187⟩,⟨Z2221,(R Z5789 u109 109),Z2221,Z2221⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7022 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,(R Z4644 u109 109),Z473,Z473⟩,⟨(R u62 Z1520 62),(R Z5239 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2402,Z6168,Z2402,Z2402⟩,⟨Z3498,Z7335,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,(R Z5509 u93 93),Z1759,Z1759⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6577 u31 31),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3729,(R Z7654 u31 31),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4023 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,Z4932,Z1047,Z1047⟩,⟨Z2032,Z5670,Z2032,Z2032⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4371 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1251 57),(R Z5091 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2253,(R (R Z5828 u109 109) u117 117),Z2253,Z2253⟩,⟨Z3323,(R Z7097 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z538,(R (R Z4742 u12 12) u76 76),Z538,Z538⟩,⟨Z1638,Z5263,Z1638,Z1638⟩,⟨(R (R Z2453 u109 109) u127 127),Z6252,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3531,Z7387,Z3531,Z3531⟩⟩,⟨⟨Z774,(R (R (R Z4834 u12 12) u76 76) u117 117),Z774,Z774⟩,⟨Z1829,(R Z5536 u93 93),Z1829,Z1829⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6718,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3763,Z7706,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4076,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1100,(R Z4974 u93 93),Z1100,Z1100⟩,⟨(R u121 Z2112 121),Z5715,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z6919,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4476,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,(R Z5141 u84 84),Z1369,Z1369⟩,⟨(R Z2290 u76 76),Z5980,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3373,Z7160,Z3373,Z3373⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1678 1),Z5296,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2493,Z6348,Z2493,Z2493⟩,⟨Z3595,(R Z7463 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4854 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1873,(R Z5567 u93 93),Z1873,Z1873⟩,⟨(R Z2745 u61 61),(R Z6769 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3808,(R Z7744 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z4997,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z5748 u117 117),Z2171,Z2171⟩,⟨Z3116,(R Z6972 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z398 1),(R Z4559 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),(R (R Z5188 u84 84) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2358 62),Z6052,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3424,(R Z7267 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z683,(R (R (R Z4780 u12 12) u76 76) u117 117),Z683,Z683⟩,⟨Z1729,Z5452,Z1729,Z1729⟩,⟨(R Z2556 u117 117),Z6484,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3675,(R Z7599 u31 31),Z3675,Z3675⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1928,(R Z5600 u109 109),Z1928,Z1928⟩,⟨Z2837,(R Z6819 u28 28),Z2837,Z2837⟩,⟨Z3863,(R Z7775 u31 31),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4911 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),Z5653,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z6857,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,(R Z4224 u109 109),Z295,Z295⟩,⟨(R Z1205 u56 56),(R (R Z5032 u109 109) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u99 Z2226 99),(R Z5794 u109 109),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7055,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4679 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5243 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2412,Z6188,Z2412,Z2412⟩,⟨Z3505,Z7340,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1764,(R Z5516 u93 93),Z1764,Z1764⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z6588 u31 31),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3738,Z7661,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4954,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2048,(R Z5680 u109 109),Z2048,Z2048⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6890,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4399 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u12 12),(R Z5839 u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3328,Z7112,Z3328,Z3328⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4746 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1642,Z5270,Z1642,Z1642⟩,⟨Z2459,(R Z6276 u104 104),Z2459,Z2459⟩,⟨Z3547,(R Z7425 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4840 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5542 u93 93),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6725,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3780,Z7719,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4084,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1105,Z4981,Z1105,Z1105⟩,⟨(R u121 Z2125 121),(R Z5726 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4487,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1374,(R Z5146 u84 84),Z1374,Z1374⟩,⟨(R Z2294 u76 76),(R Z5996 u31 31),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3380,Z7182,Z3380,Z3380⟩⟩,⟨⟨Z652,(R (R (R Z4766 u12 12) u76 76) u84 84),Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z5303 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2503,(R Z6416 u31 31),Z2503,Z2503⟩,⟨Z3615,(R Z7480 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1894,(R (R Z5573 u93 93) u117 117),Z1894,Z1894⟩,⟨(R u62 Z2781 62),Z6785,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3825,(R Z7756 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4147 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z5007,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,(R Z5761 u109 109),Z2180,Z2180⟩,⟨(R u62 Z3191 62),Z6978,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4576 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1455,Z5212,Z1455,Z1455⟩,⟨(R u62 Z2365 62),(R Z6064 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,(R Z7283 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z693,(R (R Z4801 u12 12) u76 76),Z693,Z693⟩,⟨Z1739,(R Z5460 u117 117),Z1739,Z1739⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6516 u104 104),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3691,(R Z7618 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z4881 u12 12) u76 76) u109 109),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1937,(R Z5604 u117 117),Z1937,Z1937⟩,⟨(R Z2848 u56 56),(R Z6829 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3873,(R Z7786 u31 31),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R Z7845 u104 104),(R u1 Z5 1)⟩,⟨Z926,(R (R Z4889 u12 12) u76 76),Z926,Z926⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2909 116) 120),(R (R Z6839 u28 28) u31 31),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z269,(R (R Z4176 u84 84) u117 117),Z269,Z269⟩,⟨(R u71 Z1171 71),Z5014,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2188 u122 122),Z5768,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3197 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4623 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u61 61),(R Z5224 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2388 126),Z6100,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,(R Z7298 u31 31),Z3451,Z3451⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4806 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1749,(R Z5481 u109 109),Z1749,Z1749⟩,⟨(R u82 Z2596 82),(R Z6548 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3708,(R Z7624 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,Z4924,Z1027,Z1027⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5659 u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2955 121),Z6870,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4316 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,Z5045,Z1222,Z1222⟩,⟨Z2242,(R Z5817 u109 109),Z2242,Z2242⟩,⟨(R u126 Z3306 126),Z7064,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z512,(R (R Z4734 u12 12) u76 76),Z512,Z512⟩,⟨Z1606,Z5251,Z1606,Z1606⟩,⟨Z2432,(R Z6216 u104 104),Z2432,Z2432⟩,⟨Z3519,(R Z7359 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4826 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1808 99),(R Z5525 u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2655 99),Z6672,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3754,(R Z7689 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4051 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z4961,Z1079,Z1079⟩,⟨(R Z2056 u56 56),Z5691,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3022 57),(R Z6896 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4435,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5127 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2274,(R Z5918 u31 31),Z2274,Z2274⟩,⟨Z3351,(R Z7139 u31 31),Z3351,Z3351⟩⟩,⟨⟨Z618,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),Z618,Z618⟩,⟨(R Z1654 u94 94),(R Z5285 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2475 u64 64),Z6308,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3575,(R Z7445 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z799,(R (R (R Z4845 u12 12) u76 76) u117 117),Z799,Z799⟩,⟨(R u99 Z1853 99),(R Z5549 u93 93),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2729,Z6742,Z2729,Z2729⟩,⟨Z3787,(R (R Z7733 u28 28) u31 31),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4095,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1118,(R Z4987 u117 117),Z1118,Z1118⟩,⟨Z2151,Z5733,Z2151,Z2151⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6937 u31 31),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4523 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,(R (R Z5165 u84 84) u109 109),Z1388,Z1388⟩,⟨(R Z2319 u61 61),Z6020,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3388,Z7221,Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R Z4773 u12 12) u76 76),Z657,Z657⟩,⟨(R u65 Z1704 65),Z5431,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6448,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R (R Z7588 u28 28) u31 31),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4866 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u117 117),(R Z5590 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6808 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3841,(R Z7763 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R (R Z4896 u12 12) u76 76),Z941,Z941⟩,⟨(R Z1972 u104 104),(R (R Z5628 u109 109) u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6844 u28 28),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨Z288,Z4203,Z288,Z288⟩,⟨Z1177,(R Z5021 u109 109),Z1177,Z1177⟩,⟨(R Z2210 u35 35),Z5774,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 Z3207 126),(R (R Z7004 u31 31) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4632 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 Z1510 62),(R (R Z5231 u93 93) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),Z6124,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,Z7326,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4811 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,Z5489,Z1755,Z1755⟩,⟨Z2613,(R Z6560 u28 28),Z2613,Z2613⟩,⟨Z3716,(R (R Z7647 u28 28) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4012 u12 12) u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1038,(R Z4929 u109 109),Z1038,Z1038⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5665,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2959 121),(R Z6875 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4343,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),(R (R Z5065 u84 84) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2247,(R Z5823 u109 109),Z2247,Z2247⟩,⟨Z3320,(R Z7073 u31 31),Z3320,Z3320⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4739 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5260 u109 109),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6244,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3525,(R Z7383 u104 104),Z3525,Z3525⟩⟩,⟨⟨Z758,(R (R Z4831 u12 12) u76 76),Z758,Z758⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5532 u93 93),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6713,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3759,(R Z7694 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1092,(R (R Z4971 u93 93) u109 109),Z1092,Z1092⟩,⟨(R u57 Z2095 57),Z5711,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z6909,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4469,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5136 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2282,Z5964,Z2282,Z2282⟩,⟨Z3357,Z7148,Z3357,Z3357⟩⟩,⟨⟨Z625,(R (R (R Z4758 u12 12) u76 76) u84 84),Z625,Z625⟩,⟨Z1659,(R Z5290 u109 109),Z1659,Z1659⟩,⟨Z2486,Z6328,Z2486,Z2486⟩,⟨Z3591,(R Z7450 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4851 u12 12) u76 76) u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u116 Z1860 116),(R (R Z5561 u93 93) u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2741 u61 61),Z6764,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3803,(R (R Z7738 u28 28) u31 31),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,⟨(R u7 Z1132 7),(R Z4994 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,(R Z5739 u117 117),Z2166,Z2166⟩,⟨(R u116 Z3105 116),(R Z6961 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z387,(R Z4539 u117 117),Z387,Z387⟩,⟨Z1392,(R Z5173 u84 84),Z1392,Z1392⟩,⟨(R u62 Z2351 62),Z6036,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3415,(R (R Z7252 u28 28) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z679,(R (R Z4777 u12 12) u76 76),Z679,Z679⟩,⟨Z1723,Z5447,Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z6469,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3658,(R Z7593 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4871 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z5594 u117 117),Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z6814,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,(R (R Z7771 u31 31) u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4908 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1976 u104 104),Z5638,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2939 57),(R Z6850 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z292,Z4216,Z292,Z292⟩,⟨Z1193,(R Z5029 u109 109),Z1193,Z1193⟩,⟨Z2222,(R Z5790 u109 109),Z2222,Z2222⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7024,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4659 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1584,Z5240,Z1584,Z1584⟩,⟨(R u63 Z2404 63),Z6172,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3500,Z7337,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R Z5510 u93 93),Z1760,Z1760⟩,⟨(R u116 Z2640 116),(R Z6580 u31 31),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3733,(R (R Z7655 u31 31) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4024 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R Z4933 u117 117),Z1049,Z1049⟩,⟨Z2035,Z5673,Z2035,Z2035⟩,⟨(R u121 Z2963 121),Z6886,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4379 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5092 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2254,(R Z5830 u109 109),Z2254,Z2254⟩,⟨Z3324,Z7101,Z3324,Z3324⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z4743 u12 12) u76 76) u109 109),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1639,(R Z5264 u117 117),Z1639,Z1639⟩,⟨Z2454,(R Z6256 u28 28),Z2454,Z2454⟩,⟨Z3534,(R Z7413 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4836 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1831,(R Z5537 u93 93),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6719,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3775,(R Z7707 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4077,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u18 18),(R (R Z4975 u93 93) u117 117),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2117 121),(R Z5717 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),Z6920,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4477,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1370,(R Z5142 u84 84),Z1370,Z1370⟩,⟨(R Z2291 u76 76),Z5984,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3375,Z7162,Z3375,Z3375⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4762 u12 12) u76 76) u84 84),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5298,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2499,Z6404,Z2499,Z2499⟩,⟨Z3596,Z7464,Z3596,Z3596⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4855 u12 12) u76 76) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1879,(R (R Z5568 u93 93) u117 117),Z1879,Z1879⟩,⟨Z2772,Z6773,Z2772,Z2772⟩,⟨Z3809,(R Z7745 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4132 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5000,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2173,(R Z5753 u109 109),Z2173,Z2173⟩,⟨(R u116 Z3117 116),(R Z6973 u31 31),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4560 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1427,(R Z5208 u93 93),Z1427,Z1427⟩,⟨(R u62 Z2360 62),Z6056,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,Z7268,Z3425,Z3425⟩⟩,⟨⟨Z687,(R (R Z4782 u12 12) u76 76),Z687,Z687⟩,⟨Z1731,Z5454,Z1731,Z1731⟩,⟨Z2560,Z6492,Z2560,Z2560⟩,⟨Z3677,Z7606,Z3677,Z3677⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1931,Z5601,Z1931,Z1931⟩,⟨(R u63 Z2839 63),Z6821,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3864,(R (R Z7782 u31 31) u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u67 67),(R (R Z4913 u84 84) u109 109),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1987 7),Z5654,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R Z6858 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,Z4227,Z296,Z296⟩,⟨(R Z1206 u56 56),(R Z5034 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u99 Z2230 99),Z5796,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3302 126),Z7056,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4680 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5245,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 Z2413 63),Z6192,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3506,Z7342,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1793 99),(R (R Z5517 u93 93) u117 117),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u116 Z2646 116),(R Z6592 u31 31),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3739,(R Z7673 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4955,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2052,(R Z5681 u109 109),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4404 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R (R Z5108 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2269,(R Z5858 u117 117),Z2269,Z2269⟩,⟨Z3333,Z7122,Z3333,Z3333⟩⟩,⟨⟨Z599,(R (R (R Z4747 u12 12) u76 76) u117 117),Z599,Z599⟩,⟨Z1649,Z5271,Z1649,Z1649⟩,⟨Z2461,Z6284,Z2461,Z2461⟩,⟨Z3548,Z7428,Z3548,Z3548⟩⟩,⟨⟨Z787,(R (R (R Z4841 u12 12) u76 76) u109 109),Z787,Z787⟩,⟨(R u99 Z1846 99),(R (R Z5543 u93 93) u109 109),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 Z2706 116),(R Z6726 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3782,Z7720,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z164,Z4087,Z164,Z164⟩,⟨(R u82 Z1108 82),(R Z4983 u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2131 u109 109),(R Z5727 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3060 121),Z6928,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4488,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,(R (R Z5149 u84 84) u109 109),Z1375,Z1375⟩,⟨Z2308,Z6000,Z2308,Z2308⟩,⟨Z3382,(R Z7192 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z653,(R (R Z4769 u12 12) u76 76),Z653,Z653⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5305,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2504 u104 104),Z6425,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3616,(R Z7568 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4861 u12 12) u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1895,(R Z5575 u93 93),Z1895,Z1895⟩,⟨(R u62 Z2789 62),Z6787,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3830,(R Z7758 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5008 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2183 u122 122),(R Z5762 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3192 62),Z6979,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4584,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,Z5216,Z1464,Z1464⟩,⟨(R u62 Z2367 62),(R Z6068 u31 31),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,(R Z7284 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z696,(R (R Z4802 u12 12) u76 76),Z696,Z696⟩,⟨Z1740,Z5462,Z1740,Z1740⟩,⟨(R (R Z2584 u18 18) u52 52),Z6524,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3692,Z7619,Z3692,Z3692⟩⟩,⟨⟨Z917,(R (R Z4883 u12 12) u76 76),Z917,Z917⟩,⟨Z1945,Z5606,Z1945,Z1945⟩,⟨(R u120 Z2857 120),Z6831,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3874,(R (R Z7787 u31 31) u104 104),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R (R (R Z4890 u12 12) u76 76) u117 117),Z935,Z935⟩,⟨Z1960,(R Z5625 u109 109),Z1960,Z1960⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z270,Z4195,Z270,Z270⟩,⟨(R u71 Z1172 71),Z5015,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,Z5769,Z2189,Z2189⟩,⟨(R u126 Z3198 126),(R Z6997 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z436,(R Z4624 u109 109),Z436,Z436⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5227 u93 93) u109 109),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2390 126),Z6108,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,Z7301,Z3458,Z3458⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4807 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1750,(R Z5482 u109 109),Z1750,Z1750⟩,⟨(R u116 Z2598 116),(R (R Z6549 u28 28) u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3710,(R Z7633 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,Z4925,Z1028,Z1028⟩,⟨(R u71 Z2018 71),Z5661,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6871,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4319,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1223 120),(R (R Z5059 u84 84) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2243,(R Z5818 u109 109),Z2243,Z2243⟩,⟨Z3317,Z7069,Z3317,Z3317⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4736 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1620,(R Z5254 u117 117),Z1620,Z1620⟩,⟨Z2434,Z6224,Z2434,Z2434⟩,⟨Z3521,(R Z7364 u31 31),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4827 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5526 u93 93),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u99 Z2656 99),(R Z6680 u104 104),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3756,(R Z7691 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4052 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1080,(R Z4966 u93 93),Z1080,Z1080⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6897,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4439 u109 109),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5128 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2276,Z5950,Z2276,Z2276⟩,⟨Z3352,(R Z7141 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z620,(R (R (R Z4755 u12 12) u76 76) u84 84),Z620,Z620⟩,⟨(R Z1655 u94 94),(R Z5286 u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2477 u64 64),(R Z6309 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3577,(R Z7447 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z800,(R (R Z4847 u12 12) u76 76),Z800,Z800⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z5552 u93 93),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2735,(R Z6754 u28 28),Z2735,Z2735⟩,⟨Z3789,(R (R Z7735 u28 28) u31 31),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4096,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u82 Z1121 82),Z4989,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2157,(R Z5734 u117 117),Z2157,Z2157⟩,⟨(R (R Z3094 u28 28) u64 64),Z6940,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4524 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R (R Z5166 u84 84) u109 109),Z1389,Z1389⟩,⟨(R Z2320 u61 61),Z6028,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3390,Z7232,Z3390,Z3390⟩⟩,⟨⟨Z663,(R (R Z4774 u12 12) u76 76),Z663,Z663⟩,⟨Z1712,Z5443,Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6452,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z7589 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5591,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6810,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3854,(R Z7765 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,(R (R (R Z4899 u12 12) u76 76) u117 117),Z942,Z942⟩,⟨(R Z1973 u104 104),(R Z5630 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2935 57),(R Z6845 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z289,Z4207,Z289,Z289⟩,⟨Z1182,Z5022,Z1182,Z1182⟩,⟨(R u99 Z2217 99),(R Z5775 u117 117),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7010,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4635 u109 109) u117 117),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u62 Z1515 62),Z5235,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2396 u109 109),(R Z6136 u31 31),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3472,(R Z7333 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,(R Z5495 u117 117),Z1756,Z1756⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6568 u28 28),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3722,(R Z7648 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4016 u12 12) u76 76),Z35,Z35⟩,⟨Z1041,Z4930,Z1041,Z1041⟩,⟨(R u71 Z2023 71),Z5667,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z6880,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4347,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z5069 u84 84) u117 117),Z1235,Z1235⟩,⟨Z2248,(R (R Z5824 u109 109) u117 117),Z2248,Z2248⟩,⟨Z3321,Z7076,Z3321,Z3321⟩⟩,⟨⟨Z519,(R (R Z4740 u12 12) u76 76),Z519,Z519⟩,⟨(R (R Z1632 u28 28) u64 64),Z5261,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6245,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3527,Z7384,Z3527,Z3527⟩⟩,⟨⟨Z761,(R (R Z4832 u12 12) u76 76),Z761,Z761⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5534 u93 93) u109 109),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u116 Z2694 116),Z6715,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3760,(R Z7696 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4067 u93 93),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1097 u18 18),(R Z4972 u93 93),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u57 Z2100 57),Z5712,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3033 57),Z6911,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4471,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5138 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2285,Z5968,Z2285,Z2285⟩,⟨Z3359,(R Z7158 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z626,(R (R (R Z4759 u12 12) u76 76) u84 84),Z626,Z626⟩,⟨(R u1 Z1666 1),Z5292,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,(R Z6332 u104 104),Z2487,Z2487⟩,⟨Z3593,(R Z7455 u31 31),Z3593,Z3593⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4852 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u116 Z1864 116),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2743 u61 61),Z6766,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3805,(R Z7742 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4121 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z4995,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2167,Z5741,Z2167,Z2167⟩,⟨(R u116 Z3106 116),Z6965,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4540 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R Z5178 u84 84),Z1393,Z1393⟩,⟨(R u62 Z2354 62),Z6040,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3417,(R Z7259 u31 31),Z3417,Z3417⟩⟩,⟨⟨Z680,(R (R Z4778 u12 12) u76 76),Z680,Z680⟩,⟨Z1724,Z5448,Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6472,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R Z7594 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1926,Z5596,Z1926,Z1926⟩,⟨Z2825,Z6817,Z2825,Z2825⟩,⟨Z3861,(R Z7772 u31 31),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3976 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4909 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1977,(R Z5639 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R (R Z6851 u31 31) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z293,Z4220,Z293,Z293⟩,⟨Z1199,(R Z5030 u109 109),Z1199,Z1199⟩,⟨(R u99 Z2223 99),(R Z5791 u109 109),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7026,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4660 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1585,Z5241,Z1585,Z1585⟩,⟨(R u63 Z2407 63),Z6176,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3501,(R Z7338 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,(R (R Z5513 u93 93) u109 109),Z1761,Z1761⟩,⟨(R u116 (R u99 Z2642 99) 116),(R (R Z6584 u31 31) u104 104),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3735,(R Z7657 u31 31),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4031 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u93 93),Z4935,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2041,Z5674,Z2041,Z2041⟩,⟨(R (R u121 Z2964 121) u122 122),Z6888,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4380 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5094 u84 84) u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2256,(R (R Z5833 u109 109) u117 117),Z2256,Z2256⟩,⟨Z3325,Z7107,Z3325,Z3325⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4744 u12 12) u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1640,Z5266,Z1640,Z1640⟩,⟨Z2455,(R Z6260 u31 31),Z2455,Z2455⟩,⟨Z3545,Z7417,Z3545,Z3545⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4838 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1833,(R (R Z5538 u93 93) u117 117),Z1833,Z1833⟩,⟨(R u116 Z2700 116),(R Z6721 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3776,Z7708,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,⟨(R Z1102 u18 18),Z4979,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2119 121),(R Z5721 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R Z6922 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4484 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,(R Z5143 u84 84),Z1372,Z1372⟩,⟨(R Z2292 u76 76),Z5988,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3376,(R Z7178 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5299 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u104 104),Z6408,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3613,(R Z7474 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z811,(R (R Z4857 u12 12) u76 76),Z811,Z811⟩,⟨Z1885,(R Z5570 u93 93),Z1885,Z1885⟩,⟨(R u62 Z2777 62),Z6780,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3823,(R (R Z7754 u28 28) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4135 u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5003,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,Z5754,Z2175,Z2175⟩,⟨(R Z3120 u122 122),Z6974,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4564,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1433 90),Z5210,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2362 62),Z6057,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,(R Z7278 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z689,(R (R (R Z4799 u12 12) u76 76) u93 93),Z689,Z689⟩,⟨Z1734,Z5457,Z1734,Z1734⟩,⟨Z2566,(R Z6500 u31 31),Z2566,Z2566⟩,⟨Z3689,(R Z7607 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1935,Z5602,Z1935,Z1935⟩,⟨(R u63 Z2842 63),Z6823,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3866,(R Z7783 u31 31),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3983 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R Z4914 u84 84),Z976,Z976⟩,⟨(R u7 Z1992 7),(R Z5655 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6859,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R Z4240 u117 117),Z297,Z297⟩,⟨(R Z1207 u56 56),Z5037,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u99 Z2232 99),Z5797,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3303 126),(R Z7058 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4696 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5247,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u63 Z2415 63),(R Z6196 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3510,Z7347,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1796 99),(R Z5521 u93 93),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 (R u99 Z2647 99) 116),(R Z6600 u31 31),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3741,Z7675,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4041 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4956,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),(R (R Z5683 u109 109) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6892 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4407 u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2270,(R Z5864 u117 117),Z2270,Z2270⟩,⟨Z3337,(R Z7129 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z603,(R (R Z4749 u12 12) u76 76),Z603,Z603⟩,⟨Z1650,(R Z5273 u117 117),Z1650,Z1650⟩,⟨Z2463,Z6292,Z2463,Z2463⟩,⟨Z3550,Z7438,Z3550,Z3550⟩⟩,⟨⟨Z788,(R (R Z4842 u12 12) u76 76),Z788,Z788⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z5544 u93 93),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6732,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3783,Z7722,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4088,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1112,Z4984,Z1112,Z1112⟩,⟨Z2136,(R (R Z5728 u109 109) u117 117),Z2136,Z2136⟩,⟨(R Z3069 u127 127),Z6933,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4500 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1377,(R Z5150 u84 84),Z1377,Z1377⟩,⟨Z2310,Z6008,Z2310,Z2310⟩,⟨Z3384,(R Z7193 u31 31),Z3384,Z3384⟩⟩,⟨⟨Z654,(R (R (R Z4770 u12 12) u76 76) u93 93),Z654,Z654⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5308 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2505 u104 104),Z6428,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3617,Z7572,Z3617,Z3617⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4862 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1897,(R (R Z5577 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u62 Z2790 62),(R Z6788 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3833,(R (R Z7759 u28 28) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4160 u84 84) u109 109),Z247,Z247⟩,⟨(R u71 Z1165 71),Z5010,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2185 u122 122),(R Z5763 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3193 62),Z6986,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4592 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5218 u117 117),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u62 Z2368 62),Z6077,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3443,Z7294,Z3443,Z3443⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4803 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1743,Z5467,Z1743,Z1743⟩,⟨(R (R Z2586 u18 18) u52 52),Z6532,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3694,Z7620,Z3694,Z3694⟩⟩,⟨⟨Z919,(R (R Z4884 u12 12) u76 76),Z919,Z919⟩,⟨Z1948,(R Z5609 u109 109),Z1948,Z1948⟩,⟨(R u120 Z2858 120),Z6833,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3875,Z7804,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34986 ok34986)
