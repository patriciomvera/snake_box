import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s27575 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7527082315773431414812) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 7231844327605877866504) (lf 1400995) (lf 1400995)) (node (lf 6375989323) (lf 1044943978355015748) (lf 6375989323) (lf 6375989323)) (lf 3318163)) (node (node (lf 385055) (lf 11275272232) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 7231916387398939181068) (lf 129205167038635) (lf 129205167038635)) (lf 1794139) (lf 3227975)) (node (node (lf 99516339626131) (lf 131953610063926) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 1044923084546768918) (lf 3959873587) (lf 3959873587)) (lf 15772442787) (lf 774702708119928856)) (node (node (lf 120409073868947) (lf 131957099724906) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844192414) (lf 8191246169420499304480) (lf 105015844192414) (lf 105015844192414)) (lf 7449960527) (lf 15436144742))) (node (node (node (lf 89070240874630) (lf 7822257242551085383708) (lf 89070240874630) (lf 89070240874630)) (node (lf 15369412777) (lf 7674701293364533772296) (lf 15369412777) (lf 15369412777)) (node (lf 1712209) (lf 127557846040656) (lf 1712209) (lf 1712209)) (lf 3326223)) (node (node (lf 1695903) (lf 954857687056285740) (lf 1695903) (lf 1695903)) (node (lf 11879686285) (lf 999917873928060940) (lf 11879686285) (lf 11879686285)) (lf 794709) (lf 3178845)) (node (node (lf 84023517546408279781031942) (lf 128655343566906) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309031) (lf 1044931880639922198) (lf 4228309031) (lf 4228309031)) (lf 128108608643271) (lf 1008892087766876188)) (node (node (lf 720662262378037388) (lf 1008918474770874444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15302557893) (lf 999917875672891430) (lf 15302557893) (lf 15302557893)) (lf 1974385) (lf 1008926172627337306))) (node (node (node (lf 2751668233) (lf 8486421093999130017820) (lf 2751668233) (lf 2751668233)) (node (lf 100617059360931) (lf 6124985642184786214924) (lf 100617059360931) (lf 100617059360931)) (lf 1728595) (lf 3277089)) (node (node (lf 11879456909) (lf 131953475846196) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 7305631310497920057364) (lf 16040468655) (lf 16040468655)) (lf 123710025195679) (lf 3391851)) (node (node (lf 2214797333) (lf 119860995244116) (lf 2214797333) (lf 2214797333)) (node (lf 9076653868811560468630) (lf 8781541974282720559126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8781695141208057757862) (lf 94567329103916)) (node (node (lf 10805829787) (lf 1053958869091172436) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 1044949474168406058) (lf 1663051) (lf 1663051)) (lf 811091) (lf 100065759117336))) (node (node (node (lf 42334217805837) (lf 1080949680529866780) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104984289447) (lf 7674521151578461880332) (lf 128104984289447) (lf 128104984289447)) (lf 118761551708308) (lf 3260721)) (node (node (lf 14161191059) (lf 8634112153373526245428) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526761) (lf 7674737328758622568468) (lf 97318524526761) (lf 97318524526761)) (lf 15101272273) (lf 3408249)) (node (node (lf 972861642219094152) (lf 126458467762266) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1414164371814629402) (lf 6494019613846566944800) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1630363545428901930) (lf 981886982677020730)) (node (node (lf 10625756950164884619280) (lf 5460866824533992112136) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388921869) (lf 999917876343980080) (lf 44535388921869) (lf 44535388921869)) (lf 974935) (lf 8043735262827291246616)))) (node (node (node (node (lf 286731) (lf 8486313007608072929308) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 8191075019440519381000) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 127557845942340) (lf 7449862223) (lf 7449862223)) (lf 3260681)) (node (node (lf 1187979) (lf 8265096200508301541416) (lf 1187979) (lf 1187979)) (node (lf 6862972516324592599178) (lf 972881982512414732) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 52232909840411) (lf 3424585)) (node (node (lf 117108525703317) (lf 8265060179407863906358) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 972868789043773462) (lf 12148170899) (lf 12148170899)) (lf 195719848542276) (lf 10201686040)) (node (node (lf 8043618171440365453450) (lf 8265096220299510841420) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 8781587015776552484896) (lf 4765294659) (lf 4765294659)) (lf 132507192090831) (lf 16107233392))) (node (node (node (lf 1409392645) (lf 116558702215196) (lf 1409392645) (lf 1409392645)) (node (lf 125356406538402) (lf 972885280778911752) (lf 125356406538402) (lf 125356406538402)) (node (lf 101553901350691461298487312) (lf 1071978771601277022) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3211543)) (node (node (lf 1140957193) (lf 1080958476622889004) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 5903633724897170210836) (lf 3288719399) (lf 3288719399)) (lf 696349) (lf 3490145)) (node (node (lf 100615985488019) (lf 102262635151418) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841255) (lf 7674701301061115166742) (lf 105015642841255) (lf 105015642841255)) (lf 131407277777063) (lf 819747500218302504)) (node (node (lf 87971467526284) (lf 1080976068808933452) (lf 87971467526284) (lf 87971467526284)) (node (lf 6912925767) (lf 7010555475006696325162) (lf 6912925767) (lf 6912925767)) (lf 202317723467824) (lf 126452897874022))) (node (node (node (lf 83572548509830) (lf 8265096193911231774748) (lf 83572548509830) (lf 83572548509830)) (node (lf 8486285992611741450374) (lf 7231790286609372577804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14698586323) (lf 3227943)) (node (node (lf 14026940553) (lf 8486421107193269551156) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 7674611227969055965204) (lf 12819226791) (lf 12819226791)) (lf 1008928926708908190) (lf 3309935)) (node (node (lf 84122774184073) (lf 128657088397396) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691323417) (lf 127557845565462) (lf 3691323417) (lf 3691323417)) (lf 132506789404901) (lf 1080962874132037643)) (node (node (lf 10671579287) (lf 128650914381910) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385855918090) (lf 1071975469979385898) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023635) (lf 112160387203096))) (node (node (node (lf 95118293082253) (lf 8264961092519480180776) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637749897) (lf 6272586616372495335436) (lf 15637749897) (lf 15637749897)) (lf 65426780905495) (lf 3473717)) (node (node (lf 12013756563) (lf 1053941276905127988) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833321) (lf 8781587009179482718228) (lf 132503030833321) (lf 132503030833321)) (lf 1013431976446263456) (lf 3506553)) (node (node (lf 50031738724379) (lf 125359358771296) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454634) (lf 972874287273082912) (lf 104466155454634) (lf 104466155454634)) (lf 131407411765419) (lf 13691314252)) (node (node (lf 123705863954585) (lf 972858892499451912) (lf 123705863954585) (lf 123705863954585)) (node (lf 112713566560397) (lf 7305793463174249873470) (lf 112713566560397) (lf 112713566560397)) (lf 16577773750) (lf 8265123213309972791320)))) (node (node (node (node (lf 548899) (lf 819740899860201500) (lf 548899) (lf 548899)) (node (lf 11611218083) (lf 7674611221371986198536) (lf 11611218083) (lf 11611218083)) (node (lf 16040730831) (lf 999917877820375110) (lf 16040730831) (lf 16040730831)) (lf 3244301)) (node (node (lf 1695889) (lf 8634058103580927934504) (lf 1695889) (lf 1695889)) (node (lf 8633913991695749628042) (lf 8781532961585907662860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 122060489244826) (lf 3195211)) (node (node (lf 954848893111279762) (lf 1080963973643943990) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550824099) (lf 7674611229068567592982) (lf 12550824099) (lf 12550824099)) (lf 127558718603460) (lf 1008889888743620632)) (node (node (lf 18143888236557) (lf 954875279242330188) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778560579) (lf 1071984265401319456) (lf 6778560579) (lf 6778560579)) (lf 131407411994831) (lf 954875280517398604))) (node (node (node (lf 319495) (lf 125354795368476) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 972891877848776712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 123709085556881) (lf 3326231)) (node (node (lf 2214731785) (lf 112162266251316) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 7674521155976508391444) (lf 4228243499) (lf 4228243499)) (lf 53332690034775) (lf 3424613)) (node (node (lf 819742003801809030) (lf 116561923440716) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 135802505322663) (lf 8781505945485701529622) (lf 135802505322663) (lf 135802505322663)) (lf 131407143526599) (lf 92368037134376)) (node (node (lf 4228128799) (lf 8412697198885266473044) (lf 4228128799) (lf 4228128799)) (node (lf 15436669062) (lf 1044939578563608618) (lf 15436669062) (lf 15436669062)) (lf 16175194321) (lf 85772107743256))) (node (node (node (lf 221195) (lf 954848890963263516) (lf 221195) (lf 221195)) (node (lf 1384489) (lf 972858892767887372) (lf 1384489) (lf 1384489)) (lf 1744981) (lf 3195179)) (node (node (lf 7674638256168252833928) (lf 1053941275965440052) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 7305703368091958116372) (lf 1450033) (lf 1450033)) (lf 53332689952801) (lf 3441009)) (node (node (lf 119307280507017) (lf 15033172054) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120606761) (lf 1044931880908357658) (lf 8120606761) (lf 8120606761)) (lf 131957033582820) (lf 12214951990)) (node (node (lf 14966579351) (lf 1053962167626055770) (lf 14966579351) (lf 14966579351)) (node (lf 129207314784459) (lf 7305793455477668479024) (lf 129207314784459) (lf 129207314784459)) (lf 1728691) (lf 123155503644696))) (node (node (node (lf 774704907479523466) (lf 116559507521576) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 58827831877675) (lf 7231844329804901122060) (lf 58827831877675) (lf 58827831877675)) (lf 12618104422856248573974) (lf 3391803)) (node (node (lf 46732801122323) (lf 112162400469046) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026328744) (lf 8191048005539336503318) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 6778806339) (lf 3359103)) (node (node (lf 87421711769747) (lf 15033368672) (lf 87421711769747) (lf 87421711769747)) (node (lf 855786745484361882) (lf 7674701306558673305632) (lf 855786745484361882) (lf 855786745484361882)) (lf 130857655943338) (lf 1106006)) (node (node (lf 123705863905425) (lf 7010438362724686807048) (lf 123705863905425) (lf 123705863905425)) (node (lf 112713499443340) (lf 972886383914434622) (lf 112713499443340) (lf 112713499443340)) (lf 210014640652350) (lf 7527028272577902870556)))) (node (node (node (node (lf 1335431) (lf 8486322014807327686684) (lf 1335431) (lf 1335431)) (node (lf 15369347235) (lf 7674638242969750470664) (lf 15369347235) (lf 15369347235)) (node (lf 14966972615) (lf 8781650087062056714310) (lf 14966972615) (lf 14966972615)) (lf 3211535)) (node (node (lf 1302663) (lf 123156845821996) (lf 1302663) (lf 1302663)) (node (lf 164929764409356) (lf 7674755338759085572108) (lf 164929764409356) (lf 164929764409356)) (lf 794715) (lf 3490133)) (node (node (lf 84022336846697872777953286) (lf 116560715481146) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856916) (lf 7231916392896497319958) (lf 169328347856916) (lf 169328347856916)) (lf 13208400242012121219110) (lf 10470121500)) (node (node (lf 88521223397525) (lf 8486484170782192386124) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 7305766428382346068006) (lf 55531042086981) (lf 55531042086981)) (lf 8855513644349823500462) (lf 1008922873824018516))) (node (node (node (lf 1368199) (lf 10469965852) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 1044957168468213768) (lf 100616656707747) (lf 100616656707747)) (lf 1008921229322190992) (lf 3326235)) (node (node (lf 5436088337) (lf 123157382692916) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 7010456383720266088468) (lf 7449600047) (lf 7449600047)) (lf 6376054863) (lf 3408231)) (node (node (lf 1677910037) (lf 126457528238156) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220161190) (lf 972885281718435862) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 135805726941351) (lf 1080956277062172683)) (node (node (lf 6375596059) (lf 1008922872817385556) (lf 6375596059) (lf 6375596059)) (node (lf 5436399625) (lf 7674737340853250474026) (lf 5436399625) (lf 5436399625)) (lf 132506789224625) (lf 8264898033328603856920))) (node (node (node (lf 1269899) (lf 8412724189696705167388) (lf 1269899) (lf 1269899)) (node (lf 3288670217) (lf 6493929530858903093260) (lf 3288670217) (lf 3288670217)) (lf 119311307530389) (lf 3391789)) (node (node (lf 1812127763) (lf 981883682867068980) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 972881983049285652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 123710025179297) (lf 3391859)) (node (node (lf 119307817394313) (lf 16107044950) (lf 119307817394313) (lf 119307817394313)) (node (lf 1405189058061467672) (lf 972886381498515482) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 1925227) (lf 100064618807350)) (node (node (lf 53328528777241) (lf 1053967665184194660) (lf 53328528777241) (lf 53328528777241)) (node (lf 1053962173263995018) (lf 972886382974910512) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 8121147495) (lf 131951596797976))) (node (node (node (lf 253969) (lf 125355600674856) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 6494019602851450667020) (lf 102816082665643) (lf 102816082665643)) (lf 123159866671256) (lf 3309887)) (node (node (lf 83418980732527781374738436) (lf 123157516910646) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961228892078224) (lf 7305631311597431685142) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 15772459235) (lf 3473791)) (node (node (lf 120407060603027) (lf 15301804132) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309487) (lf 8191237162221244547104) (lf 105015911309487) (lf 105015911309487)) (lf 62129856929895) (lf 15033491552)) (node (node (lf 1008894837821472912) (lf 972859992011096072) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436465223) (lf 127557845893182) (lf 5436465223) (lf 5436465223)) (lf 1966304) (lf 8412471988117571960860))))) (node (node (node (node (node (lf 155653) (lf 7822230220953321111580) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 7305631303900850290696) (lf 1466531) (lf 1466531)) (node (lf 7449731147) (lf 8781541999571487998020) (lf 7449731147) (lf 7449731147)) (lf 3482023)) (node (node (lf 647199) (lf 8265060171711282511912) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 7305703363693911605260) (lf 102816082649251) (lf 102816082649251)) (lf 6376087635) (lf 3260743)) (node (node (lf 117108525670547) (lf 12214796342) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 8781370837496880168982) (lf 12282405043) (lf 12282405043)) (lf 1876069) (lf 810731504870522904)) (node (node (lf 6862900449933387776138) (lf 15704457322) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844126878) (lf 8781541979780278698016) (lf 105015844126878) (lf 105015844126878)) (lf 7449960495) (lf 15436177510))) (node (node (node (lf 872488965) (lf 8043618171436002656284) (lf 872488965) (lf 872488965)) (node (lf 15369412781) (lf 972881982243979272) (lf 15369412781) (lf 15369412781)) (node (lf 6510223437) (lf 1071975472529522768) (lf 6510223437) (lf 6510223437)) (lf 3195157)) (node (node (lf 1695919) (lf 94566053756972) (lf 1695919) (lf 1695919)) (node (lf 96768634470540) (lf 127557845483532) (lf 96768634470540) (lf 96768634470540)) (lf 794701) (lf 3195229)) (node (node (lf 87421443301523) (lf 12483231802) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228309015) (lf 8781442895090918227990) (lf 4228309015) (lf 4228309015)) (lf 128108608643239) (lf 1035913685531148316)) (node (node (lf 87971467575444) (lf 1026932873280389196) (lf 87971467575444) (lf 87971467575444)) (node (lf 125358554316997) (lf 127557845696550) (lf 125358554316997) (lf 125358554316997)) (lf 62129856716849) (lf 1035947770391609434))) (node (node (node (lf 79790579942186610048679940) (lf 8855355975473992138780) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 6272559594774731063308) (lf 127005875298467) (lf 127005875298467)) (lf 5839167571) (lf 3293473)) (node (node (lf 14026940557) (lf 12080578612) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 7674566191972782178324) (lf 11745452199) (lf 11745452199)) (lf 123160269373646) (lf 3441003)) (node (node (lf 1677893641) (lf 123159530176596) (lf 1677893641) (lf 1677893641)) (node (lf 3691421737) (lf 7674755344256643710998) (lf 3691421737) (lf 3691421737)) (lf 9076843046387410583718) (lf 12080701492)) (node (node (lf 10805829783) (lf 1080980466855444564) (lf 10805829783) (lf 10805829783)) (node (lf 58829979623499) (lf 8781587021274110623786) (lf 58829979623499) (lf 58829979623499)) (lf 811059) (lf 8264961083723387158552))) (node (node (node (lf 80999653353768227677749252) (lf 94569274638376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104447402121) (lf 972859992279531532) (lf 128104447402121) (lf 128104447402121)) (lf 117112082825364) (lf 3309873)) (node (node (lf 10403111059) (lf 8855473082258443518004) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 972886381095862292) (lf 132503030849709) (lf 132503030849709)) (lf 123709622460577) (lf 3424633)) (node (node (lf 972865490711134344) (lf 128657491050586) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1414162721943142426) (lf 7010555469509138186272) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1630361895557480490) (lf 1008908580441292858)) (node (node (lf 10625756950164750401552) (lf 5534653800828964536328) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 42336231399437) (lf 127557845778480) (lf 42336231399437) (lf 42336231399437)) (lf 974903) (lf 981868287690981400)))) (node (node (node (node (lf 548875) (lf 100066027552796) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 1044923083607244808) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 1071975471724216388) (lf 14027448523) (lf 14027448523)) (lf 3293449)) (node (node (lf 1187975) (lf 8412670153098246389800) (lf 1187975) (lf 1187975)) (node (lf 8633859947400709554314) (lf 1044939576550342668) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 122610245066907) (lf 3457353)) (node (node (lf 117110136316053) (lf 8043735279319965663286) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550856883) (lf 1044926383081701398) (lf 12550856883) (lf 12550856883)) (lf 23891583044) (lf 83571944112152)) (node (node (lf 8043618172539877081226) (lf 8412670172889455689804) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 999917875270238240) (lf 5033730115) (lf 5033730115)) (lf 132507192090799) (lf 983047))) (node (node (node (lf 4630618117) (lf 10469687324) (lf 4630618117) (lf 4630618117)) (node (lf 125356406571170) (lf 1044942874816839688) (lf 125356406571170) (lf 125356406571170)) (node (lf 123709085573325) (lf 130857454731374) (lf 123709085573325) (lf 123709085573325)) (lf 3227927)) (node (node (lf 2214731789) (lf 100067638165556) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 6493929535256949604372) (lf 4228259887) (lf 4228259887)) (lf 630813) (lf 3514795)) (node (node (lf 6715326495144419672198) (lf 981886981401952314) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 972881983183503382) (lf 105015642841239) (lf 105015642841239)) (lf 135805324288199) (lf 11275395112)) (node (node (lf 1302559) (lf 1026937269984608340) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 7231916403891613597738) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175194345) (lf 128652189565034))) (node (node (node (lf 92368641532038) (lf 8412670146501176623132) (lf 92368641532038) (lf 92368641532038)) (node (lf 8486322021408760414342) (lf 7305577262904345001996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14295916691) (lf 3260711)) (node (node (lf 11879587985) (lf 8633995059783214399540) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 972870987932844052) (lf 16040452263) (lf 16040452263)) (lf 123160269275294) (lf 3342703)) (node (node (lf 119307280507029) (lf 131955623329876) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120623145) (lf 1071975468637208598) (lf 8120623145) (lf 8120623145)) (lf 128108608659625) (lf 12214255623)) (node (node (lf 12819095707) (lf 131949449314390) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385788735498) (lf 1071984266072408106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023603) (lf 116558433779736))) (node (node (node (lf 112710479126669) (lf 102265856147496) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104984289417) (lf 7010456379322219577356) (lf 128104984289417) (lf 128104984289417)) (lf 12618104422856248672326) (lf 3227961)) (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 127557845549076) (lf 132503030833297) (lf 132503030833297)) (lf 1859683) (lf 3187075)) (node (node (lf 50031738740763) (lf 126458870415456) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466155454618) (lf 1044931881311010848) (lf 104466155454618) (lf 104466155454618)) (lf 129207851638955) (lf 13691347020)) (node (node (lf 88521223381137) (lf 5903633718300100444168) (lf 88521223381137) (lf 88521223381137)) (node (lf 114912724033677) (lf 7674728344649111994430) (lf 114912724033677) (lf 114912724033677)) (lf 25233924214) (lf 8855446045267516456984)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043600157037493141532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148088995) (lf 7010555456314998652936) (lf 12148088995) (lf 12148088995)) (node (lf 13893198023) (lf 127557845958726) (lf 13893198023) (lf 13893198023)) (lf 3260685)) (node (node (lf 1302667) (lf 98967589650476) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 7674737324360576057356) (lf 1417261) (lf 1417261)) (lf 122060489179290) (lf 3342667)) (node (node (lf 954862087250813074) (lf 100063611895862) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12550824083) (lf 972870988067061782) (lf 12550824083) (lf 12550824083)) (lf 1892455) (lf 1035911486239457304)) (node (node (lf 15944730714125) (lf 112158239801420) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704884293) (lf 7674611237864660615206) (lf 5704884293) (lf 5704884293)) (lf 131407411994799) (lf 981896878281670732))) (node (node (node (lf 581639) (lf 126454307012636) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 999917873659625480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 132505178579089) (lf 3195163)) (node (node (lf 3288473609) (lf 116560312827956) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 972859992816402452) (lf 7449468971) (lf 7449468971)) (lf 6510338139) (lf 3457381)) (node (node (lf 819742003734659206) (lf 119860458373196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322647) (lf 7305793441184017317910) (lf 135802505322647) (lf 135802505322647)) (lf 131407143526567) (lf 1035920282332479528)) (node (node (lf 6375612447) (lf 8486484175180238897236) (lf 6375612447) (lf 6375612447)) (node (lf 126457663250566) (lf 8781505956480817807402) (lf 126457663250566) (lf 126457663250566)) (lf 16175194289) (lf 7822122132363240767512))) (node (node (node (lf 352267) (lf 85769960734748) (lf 352267) (lf 352267)) (node (lf 3288670247) (lf 8191020978444014092300) (lf 3288670247) (lf 3288670247)) (lf 5704818709) (lf 3244331)) (node (node (lf 1204243) (lf 1080962874132316212) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 7674638249566820237332) (lf 62125695688749) (lf 62125695688749)) (lf 1585320401457250336) (lf 3457393)) (node (node (lf 88520954912905) (lf 15301640278) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120606745) (lf 972881983451938842) (lf 8120606745) (lf 8120606745)) (lf 128108541542568) (lf 100064618528822)) (node (node (lf 14966841503) (lf 1080983765390327898) (lf 14966841503) (lf 14966841503)) (node (lf 129207314800843) (lf 7674728336952530599984) (lf 129207314800843) (lf 129207314800843)) (lf 135255098540210) (lf 125354526933016))) (node (node (node (lf 918820095555379338) (lf 11274993704) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 90067113590792198824411146) (lf 7305631306099873546252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 123709622493337) (lf 3473723)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855234388183685070992) (lf 6493974572352735019030) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6778806307) (lf 3383707)) (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 972881983854592032) (lf 1564735) (lf 1564735)) (lf 129207784521898) (lf 1138774)) (node (node (lf 725166411895472272) (lf 7231799291609604079624) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 114362968211596) (lf 1044946176975650878) (lf 114362968211596) (lf 114362968211596)) (lf 210014640521278) (lf 7822176177757792567324)))) (node (node (node (node (lf 1204363) (lf 8855256896282189807644) (lf 1204363) (lf 1204363)) (node (lf 15369412771) (lf 1044931879700398088) (lf 15369412771) (lf 15369412771)) (node (lf 16040714439) (lf 1071984267951456326) (lf 16040714439) (lf 16040714439)) (lf 3244303)) (node (node (lf 1433735) (lf 125355869110316) (lf 1433735) (lf 1433735)) (node (lf 164929965760524) (lf 972891878117212172) (lf 164929965760524) (lf 164929965760524)) (lf 745557) (lf 3359063)) (node (node (lf 84023517438318590189256710) (lf 123157785346106) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170901) (lf 7305703369191469744150) (lf 12148170901) (lf 12148170901)) (lf 13208400238163494748198) (lf 918820095219302428)) (node (node (lf 88521223397517) (lf 8855419052257054507084) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377247941) (lf 972881984257245222) (lf 125908377247941) (lf 125908377247941)) (lf 1080995317913600174) (lf 1008922874092453972))) (node (node (node (lf 1630343) (lf 7822338307344378200092) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 5534689831825006821388) (lf 100617059377319) (lf 100617059377319)) (lf 1080978823360118928) (lf 3178785)) (node (node (lf 5436219409) (lf 125356405981236) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 1044919785877618708) (lf 11879702699) (lf 11879702699)) (lf 6376054815) (lf 3424615)) (node (node (lf 18143619768329) (lf 128656551526476) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 8781532967083465801750) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 131407143297191) (lf 819749699509993516)) (node (node (lf 4228112407) (lf 1026937271326900308) (lf 4228112407) (lf 4228112407)) (node (lf 5436383241) (lf 972886382572257322) (lf 5436383241) (lf 5436383241)) (lf 16174948529) (lf 94568200896536))) (node (node (node (lf 1400971) (lf 1008892086491807772) (lf 1400971) (lf 1400971)) (node (lf 11879653543) (lf 7231799293808627335180) (lf 11879653543) (lf 11879653543)) (lf 117112149942421) (lf 3178801)) (node (node (lf 10134659219) (lf 8486511179185817124916) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 7305793440084505690132) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15101321425) (lf 3424627)) (node (node (lf 720660063086346376) (lf 983126) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531963) (lf 999917874867585050) (lf 1531963) (lf 1531963)) (lf 61030076604459) (lf 12483354682)) (node (node (lf 10625473221738958618640) (lf 1053968764695822438) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1053962173398212746) (lf 8781541988576371720240) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 8121147479) (lf 10201530392))) (node (node (node (lf 385041) (lf 126455112319016) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 7305676342096147333132) (lf 129204361732267) (lf 129204361732267)) (lf 14564360344) (lf 3350935)) (node (node (lf 86321931657363) (lf 125356540198966) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 7674566193072293806102) (lf 1466419) (lf 1466419)) (lf 15369789603) (lf 3506559)) (node (node (lf 120409073885339) (lf 128658296356966) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 8781532972581023940640) (lf 105015911309471) (lf 105015911309471)) (lf 7584211051) (lf 15033524320)) (node (node (lf 1008894837687255184) (lf 8191029983444245594120) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 6376005711) (lf 1071975471321563198) (lf 6376005711) (lf 6376005711)) (lf 3187075) (lf 756690507358601244))))) (node (node (node (node (node (lf 286725) (lf 8043591149838238384156) (lf 286725) (lf 286725)) (node (lf 1859747) (lf 7674566185375712411656) (lf 1859747) (lf 1859747)) (node (lf 6375989319) (lf 972891881875308612) (lf 6375989319) (lf 6375989319)) (lf 3178761)) (node (node (lf 647215) (lf 918826691014000680) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 972874285930905612) (lf 129205167055019) (lf 129205167055019)) (lf 6376087579) (lf 3293511)) (node (node (lf 117110136283283) (lf 7822338321638029361206) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 6494001593950499291158) (lf 12550840499) (lf 12550840499)) (lf 195719848542276) (lf 819738704125280280)) (node (node (lf 8043492070650799079562) (lf 16107110512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015575691422) (lf 972891879459389472) (lf 105015575691422) (lf 105015575691422)) (lf 110620845065368920025317422) (lf 15704580202))) (node (node (node (lf 1409359877) (lf 837755300651417628) (lf 1409359877) (lf 1409359877)) (node (lf 98967590600866) (lf 1044939576281907208) (lf 98967590600866) (lf 98967590600866)) (node (lf 7583965261) (lf 1044957173300052048) (lf 7583965261) (lf 7583965261)) (lf 3227925)) (node (node (lf 7600842271574581133446) (lf 1026915281094344748) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 1071975467966119948) (lf 1433647) (lf 1433647)) (lf 794653) (lf 3318163)) (node (node (lf 100615582834835) (lf 8043735281518988918842) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691307031) (lf 7231979443291280621590) (lf 3691307031) (lf 3691307031)) (lf 135805726957799) (lf 1053928084040663068)) (node (node (lf 87971467575436) (lf 1035940072535146572) (lf 87971467575436) (lf 87971467575436)) (node (lf 125358554316997) (lf 1071975469710950438) (lf 125358554316997) (lf 125358554316997)) (lf 202317723713616) (lf 119855828107354))) (node (node (node (lf 92919001391241) (lf 918820093944234012) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875364007) (lf 6493920523659648335884) (lf 127005875364007) (lf 127005875364007)) (lf 6107603027) (lf 3162407)) (node (node (lf 10805715081) (lf 8043699249423435006004) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 1044923084412551188) (lf 12819226795) (lf 12819226795)) (lf 1008928926708908190) (lf 3457387)) (node (node (lf 2214797321) (lf 125358553464916) (lf 2214797321) (lf 2214797321)) (node (lf 3691421721) (lf 8781587010278994346006) (lf 3691421721) (lf 3691421721)) (lf 9076870068535266164902) (lf 12080734260)) (node (node (lf 12819112095) (lf 123153356161110) (lf 12819112095) (lf 12819112095)) (node (lf 99739700883462732043010058) (lf 999917875941326890) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1666396739890462770) (lf 8486322012608304431128))) (node (node (node (lf 81000833945388945089052676) (lf 98967321215016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879653513) (lf 1044917586317459468) (lf 11879653513) (lf 11879653513)) (lf 118761551593620) (lf 3375413)) (node (node (lf 12013723795) (lf 1035926878395613236) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849705) (lf 8781541973183208931348) (lf 132503030849705) (lf 132503030849705)) (lf 15101272225) (lf 3449251)) (node (node (lf 972865490711117960) (lf 131956025983066) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911276699) (lf 7231916398394055458848) (lf 105015911276699) (lf 105015911276699)) (lf 131407411962059) (lf 1053944576715079738)) (node (node (lf 88521357631641) (lf 5534689829625983565832) (lf 88521357631641) (lf 88521357631641)) (node (lf 44535388872717) (lf 1071975470382039088) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 1008889885857857560)))) (node (node (node (node (lf 286739) (lf 7527091322972686172188) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 7010510420318724866056) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 972891882009526342) (lf 14027448519) (lf 14027448519)) (lf 3178765)) (node (node (lf 1302673) (lf 981877083784003624) (lf 1302673) (lf 1302673)) (node (lf 8633913991695816810634) (lf 7674728317161321299980) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 122610245001371) (lf 3490121)) (node (node (lf 117110136348821) (lf 8265096208204882935862) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 6494019608349008805910) (lf 12282388643) (lf 12282388643)) (lf 15369789637) (lf 981868290710913048)) (node (node (lf 1286173) (lf 8486457149184428113996) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 127557845647392) (lf 5033746499) (lf 5033746499)) (lf 132507192058063) (lf 1106040))) (node (node (node (lf 73735) (lf 119857237147676) (lf 73735) (lf 73735)) (node (lf 125356406571176) (lf 972886380290555912) (lf 125356406571176) (lf 125356406571176)) (node (lf 132505178595533) (lf 1071984269562069086) (lf 132505178595533) (lf 132505178595533)) (lf 3277079)) (node (node (lf 3288473613) (lf 102266661453876) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 7231799298206673846292) (lf 7449485359) (lf 7449485359)) (lf 12839366270349736509468) (lf 3375461)) (node (node (lf 711652314142883974) (lf 1008908579166224442) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 100617327796375) (lf 8191210135125922136086) (lf 100617327796375) (lf 100617327796375)) (lf 135805324288167) (lf 11274616843)) (node (node (lf 2214846491) (lf 116556286312532) (lf 2214846491) (lf 2214846491)) (node (lf 13826056326) (lf 7305703380186586021930) (lf 13826056326) (lf 13826056326)) (lf 132507192074449) (lf 131949449314315))) (node (node (node (lf 92369178402950) (lf 8486457122796149047324) (lf 92369178402950) (lf 92369178402950)) (node (lf 8486322024707362447494) (lf 7453151215494289850380) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14698569875) (lf 3309863)) (node (node (lf 14027071633) (lf 8043735278220454035508) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 7010555462912068419604) (lf 16040583343) (lf 16040583343)) (lf 122610177917086) (lf 3375473)) (node (node (lf 88520954929289) (lf 14228062292) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120623129) (lf 7010483408616565243930) (lf 8120623129) (lf 8120623129)) (lf 132506789404841) (lf 12214919222)) (node (node (lf 14966579355) (lf 1008926171352268890) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 972881984928333872) (lf 120410416455883) (lf 120410416455883)) (lf 1859795) (lf 10201251864))) (node (node (node (lf 112711552868493) (lf 8633913988392851816488) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881915957384) (lf 7674539165976971395084) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 12618104422856248672278) (lf 3309881)) (node (node (lf 7748434236364146507923) (lf 8633913996089433210934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030800529) (lf 1071975468502990868) (lf 132503030800529) (lf 132503030800529)) (lf 6913040483) (lf 3219847)) (node (node (lf 85231410240267290920763402) (lf 128657893703776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155389082) (lf 7231979448788838760480) (lf 104466155389082) (lf 104466155389082)) (lf 130857656139978) (lf 14228185172)) (node (node (lf 123705863938201) (lf 6124994647185017716744) (lf 123705863938201) (lf 123705863938201)) (node (lf 114362968260804) (lf 972885284402790462) (lf 114362968260804) (lf 114362968260804)) (lf 7449862207) (lf 1008889887468552216)))) (node (node (node (node (lf 1138823) (lf 8264961085922410414108) (lf 1138823) (lf 1138823)) (node (lf 15369314467) (lf 7231916385199915925512) (lf 15369314467) (lf 15369314467)) (node (lf 14966972619) (lf 1071975471858434118) (lf 14966972619) (lf 14966972619)) (lf 3293453)) (node (node (lf 1433739) (lf 100067101294636) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 972886380558991372) (lf 26941055131661) (lf 26941055131661)) (lf 120410617757850) (lf 3342673)) (node (node (lf 1237015) (lf 8265123229802647207990) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8781415873493153955862) (lf 1482805) (lf 1482805)) (lf 61029808136231) (lf 83572212826136)) (node (node (lf 18143888187405) (lf 8265123241897275113548) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778626117) (lf 7010555472807673069606) (lf 6778626117) (lf 6778626117)) (lf 1080995317913796814) (lf 1008918476045942860))) (node (node (node (lf 1122439) (lf 128653330300956) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 127557845450760) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 132506252353681) (lf 3277083)) (node (node (lf 5435957257) (lf 12080300084) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 1044917586854330388) (lf 4228243495) (lf 4228243495)) (lf 6510338135) (lf 3506533)) (node (node (lf 1253401) (lf 123158993305676) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 7453367393773962166294) (lf 135801968320663) (lf 135801968320663)) (lf 127008828350631) (lf 1035920282600914984)) (node (node (lf 2080595991) (lf 981901275053113428) (lf 2080595991) (lf 2080595991)) (node (lf 5436399685) (lf 7674728333653995716650) (lf 5436399685) (lf 5436399685)) (lf 16175145169) (lf 8043483061248158040088))) (node (node (node (lf 614411) (lf 8265123215508996046876) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 1044916486805815308) (lf 26940786663433) (lf 26940786663433)) (lf 1531270608053633044) (lf 3260715)) (node (node (lf 1543675923) (lf 8634058110177997701172) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 972874286467776532) (lf 62125695672361) (lf 62125695672361)) (lf 123710025179345) (lf 3482023)) (node (node (lf 119307817394325) (lf 15435874390) (lf 119307817394325) (lf 119307817394325)) (node (lf 8120508441) (lf 8191210137324945391642) (lf 8120508441) (lf 8120508441)) (lf 131957033582760) (lf 1008906381149601846)) (node (node (lf 8191210140627843104918) (lf 1035951067651424352) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 981897982156300426) (lf 972885283463266352) (lf 981897982156300426) (lf 981897982156300426)) (lf 2023543) (lf 126454038577176))) (node (node (node (lf 918828891648401546) (lf 119858042454056) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90068884478223274941366282) (lf 7674566187574735667212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15034163412) (lf 3522875)) (node (node (lf 46732801122309) (lf 12214517814) (lf 46732801122309) (lf 46732801122309)) (node (lf 1080961229026328720) (lf 7010483406417541988374) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7181492323) (lf 3408255)) (node (node (lf 120407194837147) (lf 128658162139236) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341815) (lf 1044939577892519968) (lf 4228341815) (lf 4228341815)) (lf 1071985919098699946) (lf 14630838362)) (node (node (lf 1008894837821505688) (lf 7305586267904576503816) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1695823) (lf 972891881472655422) (lf 1695823) (lf 1695823)) (lf 210014103650366) (lf 8043537106642709839900)))) (node (node (node (node (lf 1335435) (lf 819740902141902876) (lf 1335435) (lf 1335435)) (node (lf 12148121769) (lf 7231979435594699227144) (lf 12148121769) (lf 12148121769)) (node (lf 16040845519) (lf 1071984268219891786) (lf 16040845519) (lf 16040845519)) (lf 3260687)) (node (node (lf 1695879) (lf 126455380754476) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 8191291194421656813580) (lf 11879686315) (lf 11879686315)) (lf 745549) (lf 3424599)) (node (node (lf 84023517546404981246148614) (lf 125356808634426) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148162708) (lf 7674638250666331865110) (lf 12148162708) (lf 12148162708)) (lf 13208400242012120989734) (lf 954848892238331932)) (node (node (lf 86322065875085) (lf 981896877006602316) (lf 86322065875085) (lf 86322065875085)) (node (lf 14228750533) (lf 1044939578295173158) (lf 14228750533) (lf 14228750533)) (lf 1080995317645164718) (lf 116557561659476))) (node (node (node (lf 1122313) (lf 8265060165114212745244) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 5682263784414951669772) (lf 127005338443943) (lf 127005338443943)) (lf 1080987069898670224) (lf 3211553)) (node (node (lf 9731940489) (lf 126455917625396) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 7010483405318030360596) (lf 11879702695) (lf 11879702695)) (lf 105784551419033653416149022) (lf 3457383)) (node (node (lf 2214797335) (lf 13691191372) (lf 2214797335) (lf 2214797335)) (node (lf 1107986125593821334) (lf 7674737329858134196246) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 9076870068535266394310) (lf 11543830572)) (node (node (lf 6375596055) (lf 8634112170965712289876) (lf 6375596055) (lf 6375596055)) (node (lf 180325276237892) (lf 8781541985277836836906) (lf 180325276237892) (lf 180325276237892)) (lf 1085498367650955440) (lf 98966247473176))) (node (node (node (lf 1663115) (lf 1035913684256079900) (lf 1663115) (lf 1663115)) (node (lf 11342766217) (lf 7305586270103599759372) (lf 11342766217) (lf 11342766217)) (lf 119311307415701) (lf 3211569)) (node (node (lf 10403094675) (lf 1008905280631341108) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 8191237155624174780436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 123710025113761) (lf 3252619)) (node (node (lf 7969714099905612644488) (lf 123159932829786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576050203) (lf 127557845598234) (lf 34638576050203) (lf 34638576050203)) (lf 1630363545429098570) (lf 12483387450)) (node (node (lf 87046200935750735069642768) (lf 1080990362460094566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 972891880533131312) (lf 1679437) (lf 1679437)) (lf 8121147447) (lf 8265060162915189489688))) (node (node (node (lf 647185) (lf 128654135607336) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 7453250294686092181516) (lf 102815948431523) (lf 102815948431523)) (lf 15034163352) (lf 3547567)) (node (node (lf 99516071190675) (lf 126456051843126) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 972865490508840982) (lf 3691421747) (lf 3691421747)) (lf 15772475619) (lf 3539327)) (node (node (lf 120407194820755) (lf 131956831289446) (lf 120407194820755) (lf 120407194820755)) (node (lf 860289795624386718) (lf 7674737335355692335136) (lf 860289795624386718) (lf 860289795624386718)) (lf 7584211047) (lf 15301927012)) (node (node (lf 2886000675) (lf 1044917586049024008) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 1071984267414585406) (lf 7449747535) (lf 7449747535)) (lf 3252619) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 155659) (lf 8264952078723155656732) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 972865489569316872) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 999917877686157380) (lf 7449731143) (lf 7449731143)) (lf 3227913)) (node (node (lf 81605370723245044590002182) (lf 8043735271623384268840) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167022243) (lf 1044931879968833548) (lf 129205167022243) (lf 129205167022243)) (lf 6107521051) (lf 3342663)) (node (node (lf 99516339658901) (lf 8043699250522946633782) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 7010510428015306260502) (lf 12148170915) (lf 12148170915)) (lf 23891583074) (lf 10201653272)) (node (node (lf 8043618172539944263818) (lf 8043735291414593568844) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 860289795624386718) (lf 8191291205416773091360) (lf 860289795624386718) (lf 860289795624386718)) (lf 132507192090855) (lf 15704612970))) (node (node (node (lf 4630585349) (lf 112160655638556) (lf 4630585349) (lf 4630585349)) (node (lf 125355869667490) (lf 7674728314962298044424) (lf 125355869667490) (lf 125355869667490)) (node (lf 7584096337) (lf 127558248759390) (lf 7584096337) (lf 7584096337)) (lf 3162391)) (node (node (lf 1187857) (lf 1035922480349102124) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 1071984264059142156) (lf 3288719403) (lf 3288719403)) (lf 696397) (lf 3342687)) (node (node (lf 100615985504407) (lf 954865383637680186) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 7305766419586253045782) (lf 34638307581975) (lf 34638307581975)) (lf 131407277777095) (lf 85771236081692)) (node (node (lf 86321998758028) (lf 1053954471044661324) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 1071984265803972646) (lf 1630279) (lf 1630279)) (lf 202317723713584) (lf 123154362990688))) (node (node (node (lf 756688309946753158) (lf 8043735265026314502172) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 6715398561535624495238) (lf 7010429357724455305228) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6107619411) (lf 3211559)) (node (node (lf 11879456905) (lf 8265060178308352278580) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 7305676346494193844244) (lf 16040452267) (lf 16040452267)) (lf 123160269373598) (lf 3285391)) (node (node (lf 88520954929301) (lf 126458065109076) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120623157) (lf 999917874599149590) (lf 8120623157) (lf 8120623157)) (lf 9076870067985174806694) (lf 918833289090400308)) (node (node (lf 14966595743) (lf 126451891093590) (lf 14966595743) (lf 14966595743)) (node (lf 99740291179273090748661770) (lf 127557845729322) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023651) (lf 102264782405656))) (node (node (node (lf 81000834017446539126980612) (lf 100066832859176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637815465) (lf 8781325796003048243212) (lf 15637815465) (lf 15637815465)) (lf 52232641372183) (lf 3391797)) (node (node (lf 14161207443) (lf 8855491096656953032756) (lf 14161207443) (lf 14161207443)) (node (lf 97318390276241) (lf 972891878654083092) (lf 97318390276241) (lf 97318390276241)) (lf 15101206689) (lf 3473785)) (node (node (lf 1269787) (lf 14630715482) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 7305703374689027883040) (lf 105015911211163) (lf 105015911211163)) (lf 131407411962027) (lf 102263910498362)) (node (node (lf 123705863954589) (lf 5903624711100845686792) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912724082885) (lf 1071984266475061296) (lf 114912724082885) (lf 114912724082885)) (lf 16577781943) (lf 83570937479192)))) (node (node (node (node (lf 548883) (lf 7822239228152575868956) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 1044926382142177288) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 1044949476047454278) (lf 14966989007) (lf 14966989007)) (lf 3195149)) (node (node (lf 1433745) (lf 8486484150990983086120) (lf 1433745) (lf 1433745)) (node (lf 8633913990596238000266) (lf 972885281047347212) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 122060489244874) (lf 3162443)) (node (node (lf 810733705035423890) (lf 1035927976699150390) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12282388627) (lf 7305676347593705472022) (lf 12282388627) (lf 12282388627)) (lf 15638241477) (lf 981868290979348504)) (node (node (lf 18143888236565) (lf 8855392030659290234956) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 1071975469308297248) (lf 1613893) (lf 1613893)) (lf 132507192058031) (lf 1138808))) (node (node (node (lf 188423) (lf 123155772080156) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1044943974328483848) (lf 1368103) (lf 1368103)) (lf 132506252353741) (lf 3293463)) (node (node (lf 5435957261) (lf 837768494790950964) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 7305586274501646270484) (lf 3154468903) (lf 3154468903)) (lf 1826911) (lf 3391845)) (node (node (lf 819738705199775878) (lf 1026922977675739194) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642742935) (lf 1044939577221431318) (lf 105015642742935) (lf 105015642742935)) (lf 128108608413863) (lf 11275427880)) (node (node (lf 2214846487) (lf 8265123246295321624660) (lf 2214846487) (lf 2214846487)) (node (lf 126457663250566) (lf 7674638261661448142890) (lf 126457663250566) (lf 126457663250566)) (lf 132507192074417) (lf 131950724448368))) (node (node (node (lf 106507) (lf 8855392004271011168284) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 7674512144379207122956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 119860996235410) (lf 3326247)) (node (node (lf 14027202705) (lf 8265096207105371308084) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 7231916391796985692180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1843297) (lf 3408241)) (node (node (lf 119307817394327) (lf 14630469718) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557105689) (lf 6494019610548032061466) (lf 3557105689) (lf 3557105689)) (lf 132506789388457) (lf 12214255627)) (node (node (lf 12819095703) (lf 8634112174264247173210) (lf 12819095703) (lf 12819095703)) (node (lf 129206509478091) (lf 1044939578966261808) (lf 129206509478091) (lf 129206509478091)) (lf 1859763) (lf 119856968712216))) (node (node (node (lf 112711552966797) (lf 112161460944936) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 7010483400919983849484) (lf 1400875) (lf 1400875)) (lf 12618104419007622332438) (lf 3359035)) (node (node (lf 1220629) (lf 837769594302578742) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 7010456384819777716246) (lf 797232803100295312) (lf 797232803100295312)) (lf 7181475939) (lf 3416479)) (node (node (lf 85232590957989897410068490) (lf 131956428636256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 7305766425083811184672) (lf 102816283967642) (lf 102816283967642)) (lf 130857656139946) (lf 14228217940)) (node (node (lf 123705863938193) (lf 6493929528659879837704) (lf 123705863938193) (lf 123705863938193)) (node (lf 114362968260748) (lf 7674737351848366751806) (lf 114362968260748) (lf 114362968260748)) (lf 210014640652382) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 8412535038512355262492) (lf 1204359) (lf 1204359)) (node (lf 12148121763) (lf 7305703361494888349704) (lf 12148121763) (lf 12148121763)) (node (lf 16040714443) (lf 1044957172628963398) (lf 16040714443) (lf 16040714443)) (lf 3162383)) (node (node (lf 1695883) (lf 116559775957036) (lf 1695883) (lf 1695883)) (node (lf 164929965760554) (lf 8781541968785162420236) (lf 164929965760554) (lf 164929965760554)) (lf 999919527894007962) (lf 3424597)) (node (node (lf 47832447000599) (lf 8412724203990356328502) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187605) (lf 7010555464011580047382) (lf 3557187605) (lf 3557187605)) (lf 13208400242012121219142) (lf 10470088732)) (node (node (lf 2214830093) (lf 8412697194487219961932) (lf 2214830093) (lf 2214830093)) (node (lf 6778691653) (lf 1044931881713664038) (lf 6778691653) (lf 6778691653)) (lf 1080995317913796782) (lf 981901276328181844))) (node (node (node (lf 1237127) (lf 131951865233436) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1071975467697684488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1080987069898670284) (lf 3293467)) (node (node (lf 3288604689) (lf 119858847760436) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 8781325800401094754324) (lf 7449468967) (lf 7449468967)) (lf 6376087639) (lf 3359079)) (node (node (lf 18143619768341) (lf 125358016593996) (lf 18143619768341) (lf 18143619768341)) (node (lf 855784546461073558) (lf 7674728322658879438870) (lf 855784546461073558) (lf 855784546461073558)) (lf 135805726941383) (lf 1053934681110429736)) (node (node (lf 4228112411) (lf 8412724220483030745172) (lf 4228112411) (lf 4228112411)) (node (lf 4765294601) (lf 972885283060613162) (lf 4765294601) (lf 4765294601)) (lf 16175145137) (lf 92369177608216))) (node (node (node (lf 1155211) (lf 981870488727535644) (lf 1155211) (lf 1155211)) (node (lf 2751782921) (lf 8781316788803793485836) (lf 2751782921) (lf 2751782921)) (lf 119311307530437) (lf 3309867)) (node (node (lf 1812111379) (lf 8855419039062914973748) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 1044931880505704468) (lf 62125695672337) (lf 62125695672337)) (lf 15101321433) (lf 3359091)) (node (node (lf 119307280490633) (lf 15704342614) (lf 119307280490633) (lf 119307280490633)) (node (lf 1405152774043533336) (lf 972885281986871322) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 131957033566376) (lf 1035927978913873974)) (node (node (lf 1318945) (lf 1053965466160939104) (lf 1318945) (lf 1318945)) (node (lf 1053955576194228362) (lf 7674737344151785357360) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 991351) (lf 128653061865496))) (node (node (node (lf 918828892453707914) (lf 123156577386536) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 90068884532267569981440010) (lf 1044923083875680268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 123159866671256) (lf 3244351)) (node (node (lf 83417800140907063963435012) (lf 119858981978166) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026295952) (lf 7231844335302459260950) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 15504023779) (lf 3441023)) (node (node (lf 102814874558611) (lf 131956697071716) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 972885282389524512) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1957999) (lf 14630871130)) (node (node (lf 1008894837821505680) (lf 7674521149379438624776) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436465227) (lf 999917877283504190) (lf 5436465227) (lf 5436465227)) (lf 1974497) (lf 8264898035527627112476)))) (node (node (node (node (lf 1335443) (lf 102265050841116) (lf 1335443) (lf 1335443)) (node (lf 15369347241) (lf 7305766411889671651336) (lf 15369347241) (lf 15369347241)) (node (lf 8781650092566125297862) (lf 999917878491463760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3293455)) (node (node (lf 1433759) (lf 11543707692) (lf 1433759) (lf 1433759)) (node (lf 11611234445) (lf 8781587004781436207116) (lf 11611234445) (lf 11611234445)) (lf 745501) (lf 3490135)) (node (node (lf 84023517546408279848181766) (lf 126456320278586) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 972874286601994262) (lf 1499191) (lf 1499191)) (lf 131407277777123) (lf 981870490002604060)) (node (node (lf 88521223348365) (lf 8412724216084984234060) (lf 88521223348365) (lf 88521223348365)) (node (lf 15302492357) (lf 972885282792177702) (lf 15302492357) (lf 15302492357)) (lf 1076488969238724782) (lf 123154362794070))) (node (node (node (lf 2751602697) (lf 8412634117704157593628) (lf 2751602697) (lf 2751602697)) (node (lf 127005875314855) (lf 5903624713299868942348) (lf 127005875314855) (lf 127005875314855)) (lf 1080987069898653840) (lf 3244321)) (node (node (lf 10805715085) (lf 128654940913716) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 7231844334202947633172) (lf 12819243183) (lf 12819243183)) (lf 123710025195727) (lf 3359083)) (node (node (lf 1677910025) (lf 14227783764) (lf 1677910025) (lf 1677910025)) (node (lf 1107989974220062870) (lf 972886381230080022) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 9076870068535266394278) (lf 11543863340)) (node (node (lf 6375858207) (lf 1035944470581657684) (lf 6375858207) (lf 6375858207)) (node (lf 180325276221448) (lf 972891880130478122) (lf 180325276221448) (lf 180325276221448)) (lf 974947) (lf 8264952076524132401176))) (node (node (node (lf 1155085) (lf 1053928082765594652) (lf 1155085) (lf 1155085)) (node (lf 15637749927) (lf 7453160222693544607756) (lf 15637749927) (lf 15637749927)) (lf 118761551708356) (lf 3244337)) (node (node (lf 12013707411) (lf 1026919679140855860) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 8781532965983954173972) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 15101321377) (lf 3375481)) (node (node (lf 972865490711134356) (lf 125358956118106) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1414164371814629418) (lf 1071984264998666266) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1630363545429098538) (lf 918836587893719098)) (node (node (lf 10625756950164884652056) (lf 1080992561483350122) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 44535388921925) (lf 8781587024572645507120) (lf 44535388921925) (lf 44535388921925)) (lf 974951) (lf 8855355973274968883224))) (node (node (node (lf 253963) (lf 131952670539816) (lf 253963) (lf 253963)) (node (lf 129204227498147) (lf 7010555458514021908492) (lf 129204227498147) (lf 129204227498147)) (lf 123159866671256) (lf 3211591)) (node (node (lf 117108257235091) (lf 128655075131446) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 8191075027137100775446) (lf 3959857203) (lf 3959857203)) (lf 15504007331) (lf 702645114081869848)) (node (node (lf 120409073901723) (lf 15436021862) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015844192430) (lf 972886381901168672) (lf 105015844192430) (lf 105015844192430)) (lf 7449960551) (lf 15301959780)) (node (node (lf 1368227) (lf 7010483398720960593928) (lf 1368227) (lf 1368227)) (node (lf 5302214727) (lf 972886384317087812) (lf 5302214727) (lf 5302214727)) (lf 3293443) (lf 98966515908636))))))
set_option maxRecDepth 524288 in
private def p27575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a36355868c8d7b1b5436246b78daa1af2345c6d50d151ace36a86b28b8b1bcc2e246a78de61afa352c6f30d6d19ee33d86ca8d4719ec35346958cf61a52350c6a50d9119b6352866c8c831b1c32045ff8dda17fa2e2c6d70b8912b635084ac8bff1a8c25640138bfe004a6a7c35d036e0ac41bb4cb7806232da669c0d9005e334a1d9c40d07651bee01c86fa990f016c6434c8980b63222620c03b18810f5602e83d480ef015c03b407580ae01d2123c039048d0f5e02e83d687b301741ec424f8072093a125c0390495092601c8248849b00e4126429180b60a42144c05b05110a2e02d828a851b016c1464c3d80b630f2147c05b051d04ae01b812a826300dc0984133806e04ca039c05700e504be01b812e825b00dc0964c3180b230c20c2c0590309060e02c8182831301640c443b180760ec26a6c0c918a5352e05e80489a930b346804d4783da17e26a2c4f90ae5350e05b82d8875f005c1d74d4189c610f2672c25519c919de66e86768cf31a9433c4ce58166339269fc3250c151a4e33d8692826f035409b81189a7b01640e68cf0809700d40254d3b824a03b269cc1ff044d194632882768c3b0b1c2cf40878c3a021a678c0cf0c57103c052461b99e2019a30bc02d010e00b430b861b0dd61b74302862b00860464128831f048d19fe319867e9a5300b469443b380720eca687cd0f03c134961c68d2499b333640434cb7855e32da69bc0cf1a691a4637686909a6b016c15d80a49a670bac0524cdb810e336c08d43db80ba0f6a698c039057a0292696c1b700a234b2697c3270c1534b606c832719f534ae01180669a53095416f8c71196d32fe65f80869a4f10cc05246218c42021a692c55b0795348e30b80869a4332e41194ce5827e182a36cc6ef0db21712663c5b905ed193609d80b104aa0aa4305c02d0c161a943268231001a0014663460b805a182c3178ce499b3336411a42f38b720bca68fc29305dd195e3528656999b016c6664d1d806e074409646878cf61a1a678ccf1010d346e14f8d198402089230cc619010d345e0ff82248c0f181c308427386ba09ca369c0390da5345615f83829a27014c1394d118dea19c637786709a1f337431f4d0d8cae1a9430a43b38a5e0eca37dc2bd048d011e0468099008d1b4e15e86d28dc71b94371461f8c3e021a34fc69f0d561bea685c23f067134260e7833c9a0f178425a85f29a0b072c1c34d0386020dd41b04cc3817e330a378c6f30de232a20a6c14d0099340620880a4999702f46774071811a024c0384651810e332c3284cff83fa145411b46498dba1922303c6dd0c0d33f609d81da99f700bc0438cdb024119be379866e99f3071432ec0cd09c607e216dc6510cba0b6a307c6ed0c1d33de61986ac99eb141c660c5c519821ab2679c6ed0ca1336666c864899d300c46744cf18c2e1bac3064cef80ae01c2676c61b010d1a0636e868099d710542664ce983fa08ca673c38d08ce0eaa2fec0d919ad17ee01780b304b204fc04386170c3617ec2fe86050c56339602180030231335666a80868cbb1bb432e4ce380ba338620580a499bf336c0434cd799ae021a66ec6dd0c55336e3158cd98dba186a66bc61d18d6046266ac61f0cc70b74300c6010cc5330e02b819f00e1189e3758626996b010c0438cb50c0918d636386348c8b330c3224cd3836a0462024c035009133463758644999f00d402346338dda18ca666c2010521332e3768618997f32fc30f4cc983b6021c65a863a830f01640c3462d8c5a1b1c3254cc78232010c662c62719871bac30246238dda188a660c6f30dad318602e8c60997f08c465ec6010c9932ee37a86c18dde1b0265cc64d010e180430f418b80b2062a65bc1fd0461062e071818a996b1bac30b4cb380720b24369c1ff048d013601a804c8c07180c3694cb18bae17c461acc350bd532be21083ec995b01640c54381883213321bfc381013e0dfa105c2090416174a655c5d90bd532a62eb85f2994f07ac0d446678dde199a652c1071941328e2f283a908d53286181831c993f074c1c180a30995327663280209937178c2f94c99820e325e182831c992b04242304c93860a3246085831c8db71b6c2e246978dca1a5a34dc6f30d35323e1b5836d06220a2a646c06b03de0692645c11708d932261628288990f0b0c1454c8587360fb2641c3d107d932062f785a5087f1bc437986cc886f10dc048843e98ff080c63ec20106dd31ee1b5836f00b60804162828a98f300d40638265008d31de01a8269009931d602e841307b531ce06d810e98e31914375865a875b00ec1d64c6f806a03140a9804898db1a0c635c6c70c5931a61d785210a56174a633c097013a0082632c203040a174a631c03b08260eb2630c41507b5317e20e80a498bb03842274c5b818a00d40ac804898b3036c08841fb811602640fb41f583f602340fa4c57813e07da62ac035018e09940254c53806a09a40254c5181fa085c0104c4f85821672626c05d08260f52621c05d1885312e20684c780760eba261c4c70142130a624c0350192012a623c1c709ba103c2644c45806a03240244c4387ce102c1ea4c41881a0eb261fc21b004130f6103828898771b84357c6ef0d5d30e62e885c90392072c19d4c3781c203ac0d14c358dbe30ce37986f0986303ac0c24c2f889600821dec3a90779) (q (ReplayFast.packedGroup 6 0x8ca733cc67098d39962978e169a1b0284048814f03f13326048808f0b3d195e1f483d48c2706c4664448b891632b20b6c20b048d018e1ae829500c605b4001800d1a19018e31b86350cae184c139800500c5398e244816e9a1b0a9c6864e61836a03640904d898376035409c8d889cbf051c0964e5d855e08da72dc1a5035203746564e5982ce0f042494e57825a0d0272ac039049200740524e53872e380a728c3950a09393e0e28df89c9b157465d85ee9c970f441f84e49879e0fba723c3f309c2117a6eac57b09de37542ae4e458af213d42ae4e4380de0a8a720c4731b9935b602e805b1ad938fe35586d09c7b1a6c2364e3b80ba015c1f743e3884a16921f0c05d00b2124a1efc3e114c20f7c52d43e187c20f8c59b4e39896e12d43d0466d895e124a009c66d0025289e09f8a269c6f30cc2f84e3180ba016c6a280571c6138d63708e338bae17aa718c3a107e138be255849f0f2519a635986689c5b017402b842f07dd38ae27785069c53017402c8b4c9c4f0f0c2b14b4d8892125256cc0230085147e28f85d28ce71af43394abd86ea1d42535c05700b2063e0c78a6a9513024c00d813294df2b640c98a88831f063c55e819314dd29ae5358b4c9c4b10f41f74b7396a62dcc0c88a889c47015c02c81ed0349388602b805903492ae602b8059034d29ae55c819514d5063e0c78191148d1d8625987609c3f0b0c1038248998b331408c4e1d857a07fc12d82489c3716fc2e0846a9c33083410785d29c2f07fc12f82489c2b13642654e1381b2336a708c05508021a3a707c2b5037e33b2706cc0709a22dda705c1cb06ce060a704c5df0be1381e15d829d172f08041444a1b9c0e286c12b8b969c0f094c12c8a0e8de31bc436f4e0598562e8c28a8c129c0713bc2824e019bf2029402c836e9bff169c6fec6030dcd344e06680bf149d343614a80631a1a344a6fdc60700c537e602d82c5014937de06a80d9147937d60748cac99b700bc66d4df38bce174a6f8c06d054537be0e480e3026537b620984c699bf06bc66f811e9bd7157c17cc37304de0da2178c2f9011e0bc25d9c2710af62eca6f4c06f03512c261918b089bcf13b428345198a32379635286ac9bc713b4357850699eb13b467a4de1820e0c726efc0dd030537762bd85f09bb70b141c24dd9897e0f5a6ebc44908bd37562828dd38d561b0a6e8c0c300e9373e1f4839c9b9b11242304dcb82f63726182836e9b8f11242314dc580de05ec0d34dc38aee17ba6e0c4491b7f0e6c2314dbd8b9a36ee1ce85109b7305ec6dbc3d1092936d6140836e9b6715ec2b04db180da0fba6d7c4f90ad936b61e8848e9b57008427d85109b5305ec2484da7858a0e0a6d2c38f0a09368e224848e9a670b8c6994da183de079c0524d9f850215ba6cec28106d1366e182836886c70bfc1b14d0584020a2a371c6e30d852d56207843501492cb6277856295e30b141b38d048d0b00c43428681197a33b4004823295df2bbc0da8b2c95df2bc457781bd16a92bc60dd81b7037e2bc2596c1b9036e2cb253fc2ad057229fa6ccc1c7019a18aa636c02f08ce1b1463681208c4f00a401780ab1b2e04dc306c6270c19365e0ca80629b2b0aac1bb4d9389fa15b26c8c2ab1b1f187c33c83769b1b072407181829b17122c61842f384ce0bca6c4c32302310776031860f03b909ae063826a9b0f143c1cf4d85845a089c183831c830f060c0c380eb091d32fe0288031056a06dc65f4653855e07f41ae83270ca514de28080208a6314c429b85d29b070c9c6a74d81857e0bd2328c05305620d743284d7f838a0e0a135c26b0095194e3298276998f033c6634d7d806e073c0524d7b89f214426bcc251009535de1908cb69aeb13b42824d7387060e14185836e99ff33fc0314d71857e074c6784c5f83a6317a6b7c59d0b3635b627e85729ad716240524d4981b604ca31ec1cf006e3522307c60f0c7935a620e8d5886570ccc19585d298bf0b3462f46258832131a07bc06301ee18943084d67864a334c31682349acb103c2654d6388320eb26b0c32519a5357e17f835e9abb0f940324d5b88ce04826acc2cd0b39355e10980209aab15cc27c85010455354e1ad838698cb31941154d518836131a329c6eb0ca534b62d182de9a57073c06d812a85b70a9c16d82749a530b341c14d25803e039418e822a9a4702f40254d21835a33fe309864103b5339e06183eb00e9336628783a098d3050c02146f38086331466946ef859a0e12376c0cd08711bae3248cb6867f04ec6694337866e172c19f46178072185a30dc04f0c351b960188d208dbb00c466c46db807631a236bc2a91a5109ce02982728dab0aac16f46cb80aa3492364c2b51a591b1e0198cfe8d8b10046734137835e04da326c1af0c991afe0278d2a808700b4021416d80a205b2118c0310461019e027806684eb014c13a416f80a205ba031c04f00c50f1e02a83c6875700cc1d54237806208da119c031046508d60188234824300bc090411b805e046a08ec02f0239047e017811e823300bc08c43c580aa0f121e4c05507910196027806484ef014c13b43cb80aa0f2a35dc6e50db51ac637286ba8d3b1b9434e46898dca1a22355c6e50d61196637786588cd71b7433546258dba1892347c6eb1a4519f6375868e8ceb19f433a46a98d561aa234cc6ab0d31) (ReplayFast.packedGroup 6 0x1741e68dc51ea120ee41e8f571076128c4244f57894a12ac4c4483d894e1284254883c9e6f3cdc7aacf551ead3d6642884ab13213d5e49884ab10513d5625384a9104d3d4e4a68f079e0e22ca7a8c5f7105d3d3e1a888769c2b385445f4f4d80e60a8a7a5c57f11793d262828f47987638ca7a2c34b10c93d0e1a8886e9e8313dc2a48dba9e7f11340c084909e7b102c1eb4f3b88260f5a79ccbf517e20ed45f64f3782f61244322844d04fa319c1eb4f3586d23cce188831300413cc6185837b06d13cbe1b481cb03093cb60758c6707b53cae1f3840b08be11241ed4f298aa23a523e8c3530fa13c9e02e8f25985e1184791c103004134966928cb0983327444ef89c91832276a790c6e31c893c7e07f80209e3b0f6c20583f29e3701740104f1981420e1278bc09107b53c5636186ab1c053c4e3a18f118f1a0d1c3a64f0f858a3c360e58382983315f460c4f0b86a221d2784c3530f953c1e1a388f28f9f0d4c3e74f05868e23da781c3530fad3c0607d80209dff17dc4b44efd8886253a77dc1e501493be604e83da9def3a2c77ac40b07b53bce20b83da9de3028c1ed4eef8bce0ce2776c57d19613bae0e480e303093ba62e183189dcf105c2cd4ee58d823b8e36785a4983312dc60c4ee18bbe15f42f74edf86f60cea60cc3a9183134962bd8d2490fb0d2c43e4edd8a2216d41f948eb90d60d2c4754b5396a6058a76dc01901360a4274dc09f03f13716037827902f609f46e281a5092203843aa85c90ba23a6c1b58e4f038a00e47564ed98752145a76bc57b18693b561d685469da704542364ed18af632c2756c33d07093aa635e86f90be13a6e04580209d2f15f47044cdf805e337a731c7cd07521f5272fce870e0d1c0e01b80351d0e056c38146e38dc632aa70ac9831c1f0d4443e4d9792f2362e1a388fa9abb081c16182909a7f0cdc2f44d258afe238a68bc34711fd018e155806283bb02ac0ee4ce583a204ca328c1b70ca131b606d8d2498d3177c74d4c3d84ae34fa600c0bb1a592f060188e0e977f06f46364bb58552339236bc0b30dad2e4e2108c0096233a5c6094ac98372398a057c0af1ab928460e38e1485e7033c179479f8052365a139c2b104e51b5605b86d48d970ffc36546c785661b1a362c0330d891d6612e8d168b2f07342cb4757839a3aa2032c02900c91d560e18e5e826f00bc09b46bf81521afa245c1cd09151d4e2918eac8e6307346c54729858630f2311c62300e91c1614580a307ad1ba60bd84928d5305ec322c4910ba20dba314c05100a60d8a311c09107ad134e20e82c7014911a60bd8ebc84970c2c19c411d803e08a207cc1ff0495009601d8bb900722e4c01b8b11006a28441db8bb5177e2f040128039172600d45088257013a03e401d8bb907521cc207cc037162200ec5dc803514220edc09f8bbf023a0ea407c870a823b2f0401b8b1100722e4c01a8a11176a00960128ac908ba3362012c325027e095c06a8025023a04640408079046a1914021411d804a095c3178c6b197a182411a807b18d103e601a8a1100762ee45e08bbf076e2ed407c847319b103e601d8bb900722e4c28a8bc30a2600dc588803514220edc5da8257027e2efc5e08469064a134c228845d15921e7c06a8025023a18a431184a501f1134e01c8037066e0e842a78d5888d30c9439487050ea600dc01a83a908ce11a43ab854b0eb20e842f5845d08e61ba40ad87550d52075c2694e5d8ba20cf26a4c30506d51b4e12d86d296a704c46a4816494df07f472e49e994de2d4a3f0caa913f204e44f447b38fc2127c3d94ecf819e032c2744ecd8bce0ec2600c3b918013b2e2f384f70a793b2606382f69d8f0dbc14e8c7a9d2b28d474a8c129bf7008c6fd4ec58a163b0e71f85a6891703ac2454ec184ce0a742878ebf8402089a75ec44909213aee0e68dde9d73174c75bc4ff004130d62eb8c350bdd3ad61b783869d67149c6a84c87840e321a758c2b506421b726fdc0a91bf6010a757c1450162010a2cbc415091a13222cac5950146165a28cc4ed1bce15f428c4ead8b8e1734130820b057a0922559c9e9027e2aca734c5151cd13aae26a848109893aa624681849d4f06bc05b8cda9d4b0c7c5784ea3832a33fe0558cfe9d43027404583eb087217dc21d4c0198020eec6074065832a02ac0324e9f8a2217342314a05940228141da8a0293ef0ed44fb4e9d864e193274dc57d0a2d3a66059825505521a3c66d86050006010a74bc3b718113a561dc8c209d2707f43724ce9855e33a2346c17b1cd51a0e341868118d633b4003811a877f0efc34686e89a5f1a443234545856a34ba2a0c5450b8e1502748c48d07d20682747c5d70bdd3a361e8856c9d1701bc1f94e13836a384a744c6af0a153a1e04c808b026a07e4741c037006a3a0a51cc3b914713a0604d8099007200dc740833686830dcc1a04e858132132a741caa91d0605044f2c13d13c93a0e01b8aa9006a279e4f5813913cd2aa60a28143027e2aa2090c2370c5a0482740c33d06160e0a73fc17b034539f614e82ee8e271c4c1d4870a9cf700e401b8303067939e6383872b069e1d0a73bc037006a39dc4fb813d140939de0a2813f15f539d601d80391ce713dc2a14e718ad215ac29e4d9583623652737c2a90dc934fe09f8d3e9cdb03a406f81a29cd70c2c1b54e69856e))) (q (q (ReplayFast.packedGroup 6 0x8040b981ff06d23ae437780a3075a1502704c70b098623142fc879908ea3c44608c70d1c1230447e54e0980b2024c04a83851fa1304618882011fbe0dbc7f08def02c51c4e2a485b50bd20fbc77a80571f951c3655c8f331f9631ec10a8def1c111c2e46284751fce3fac00b8113007600e401b84c31d0e3d6c385870d0e2612dc6084feb9fce0c2c7f184c3118a17e43cc8c851f96007c08985f906163f4c0b98fef0352352c00f812d089e3e0c1d884c304823fac7f64fef833607e421983ee9fdb11d40d483eb1d293fae2da85ab083e3fa61f7806b01493f9e18584c3118a17e43cc84751fba006401a80371f2a3f940cc81629fcb00dc01a81609fbb3f7462e830b1fc63f2c77a8fdf04023f841b4833302c53f8e02c801d1f293f8663d8059033a3f2c1f7821518913f7e0f28cc303d606641f78fd106de10b46fc4fdd86162ae47e5801f09f6113c2e9830b040208541b483331c1305840ae804a990b130c64285f88507341404d82831f953216462879907e20fb402b85bb0b6a144427d82251f9600d401c826c918b3f5c64288c5089211a40bd8495082a3eaa462ce09190a0e6c46288b89fb713d42bc855e9eff3dfc22f4c859f7e32127ecc41509953f5e1828fd5821a0c7269fcd3f0ba53f4e7e1836b1e5b07140d14c858bf2130c6428e091fa611f4232810d1e593f4e2618c851c12324c796c8b1093a22da462c4a309322312642cc8509060c1410d810d18f63cb42314fd186d60db402d8f329f9f016402d836c9f9b022404981f91c413f2e79980211f9305dc7ca415d83d606a405e815c9f8f17742ed88f49f8b259c24e893c868b3bdc1a289029f87068c0d380bf03f13f062518499120d0d161a287da9e3b3c741f84e099c123efe224817b092a11a420a8e29191e132a7d5c39b07ad3dbe2bd8e8e9ea30d1c7d54ef5862213ec2e945fd805e17f2704cf6f07363bd47a84deb89ea15fc6f58e089f7b179c11f84f70a9614fa7b7cf6f1ea217e46428ef49f4312d44a74c85990a0fc42da85110b9a173c7d08c7a9a17179c6854f519ea217e27ddc4b71d1d3ee62be85a49ea33dbc7a8895c9f6f25c41a388f89f6b090c7d9c5430a7e3ec620d83ac9ea30e6c1f880570ef20e6c6428fb10b6a3d427d8c39b190a16d428885cd0b8e31ec0bb8c9c9edf01747b784150b2e1324647c09f03a6323a7b7c3151edd3ebe25a8c349f5b12dc2f74915922a12744844fab86a61f0a7d4c37304953de61d48c689edf17e4241c5f709063de42fb8f6e9d133a243704f6f8f32120c234896d1877129441a424184820de419b49cd89da177c61d44838bee120a404c809093a12644d04809939a128c4ce4483890620247b74fa78bce13fc2e94fa5870a323a7d1c4b7096627127cdc5cd0b923e6a7d0c19d08c53e561b7836b058a0a2a7bfc463021211f277bc34706a61f02241c80909060f624aecef5126a12744ae4ef58932128c49944839e8e120a778c4ef1877141c417cc3b0bd5120e2fb8f951012120a35dc1091d3d120e3cc84830dc61aec4af849912d11b8e4168499105d1aee1cd8ef689070f04241849912be3bd47bf86e312c1120e1e0896912ba3bd47bf8ef10bae25ac27a87051efa3dd436184830d753bc67788d049f37090c2a34eb9803e0c4475c83690bce0e127cac8090bee3bfa7b1c5cf06d13bfe24f84a512b936ae2248f9a90131e6440484691f29236e7c9897090133bfc3cc8f3f08d201747d1839b101217dc1a88dab094a1c5c46d87ee9b570e6c3bc887711b7153c6d5480987363e4423483c10bee236c25286e31011236e46d8fa11ec61b827d1c79908d217dc7c44fa19956236a7cfccc307e53e4627b85490a213bfe3cc84691dfe20e477f84a51f213bfe3cc84691dfe3d1c4184eff894a3bfc7a3c4ef1e8e141a7cec3530fa53e6e1cf845e9f330d344554f97871e03bc2314f959f223e4e25288389f2317dc4b84f8f86160de41b44f8d88163e2e20b85bc9f0b3e1425184a5107d3e267c38935095620ba7c3c4a3094a209a7c2c99f09562162463c4b51169200640088c70956201a400c4a3094a20027c1c5e71d7126ce4d9849d13193dd62bf870519763822424c2791c85211e4238499093e2122423c9af094a211a3cccf750f3217dc7c0c9410932250a7bfcc751de620f2371c6e30e093df63828cbb1ee121562548854932f126c25389969ef714f42a3854d048d3de64b1849912d93dde077831890ab126c25088549eeb17dc7ba4f718afe177c2f7424b847e092a35dc3731ee21aea7bac7991ee7128424d895c9ee30bec1b44f6f92e23db624c8966932b126c25384a113293dae3558de69ed312d42f74f65894220527b0c6e70d6e145a3ccc7991ec23d947af88289ecf13d42bf8ed89ecb17dc7b084a512853d862fb8f609ec71b043824f618f323d7c79bc4a91e6d3d7e0bd84911ebb174463d4f5b86163d5e2f3833c9ea3173c2884f37894220ba756c0c10b790be617c85f0907b15242a085bd1d961b4a382c4f50afe1572106c7050c46321c02e83d702f6069405180a118ce12440d38c8f041a17243aa8eac8497179c1254705803e1c123ccc7990c8a05ec2fb883d1b8b3d5c4a1483d894212a47a847999e6e0f3402e8dc5107a1e647abc4a510511e6641e85f704fa3cfc02e8799004120f625484a11e6e) (ReplayFast.packedGroup 6 0x8347e281e7850611240bd8dd88033260c1068ea906163b8c7f189a70506259c00c810903da118423281a303521e342e4838f07d605cc0358fcb09d212bc2668381083a3e6c2a88e95009608e419c83730bea380a00ccea906163f244d381e70032068c0d481731a9604b43f087da8033079c141820d1d520c2c7718fc91fc6269c00c8173033a04b43c68fcb04821a742748ceb07dd00661858fc91fc60a0c1b58f9506de32340d2837b06f200646438df9025a1a747ad84e90832352c79441e785060834754830b1f923f8c4d381ef03ce04b476684610b92395c19e878d00920de47e5869d04860ec47944ecd8506079c0f7830b1fc606641b58f9506de0de400c8c870d3a0cf47ad80491d9a3ca2771c28302f611a41b58f9506de323438684bf003237e2754c20d1ebe269c7548ee31bde0d14084815e9dc7401c0d14ea9850607b41a249a7850617dc4d34dd988d2376424a49a79d52269c3c68ffa934f0a0c4d3820d08e63f241b5836902e6321c096833720193aa610682831ebe11cc754830b06893aa6141820d134e0dac081847302e604b41b48c871ebe0cdc1a24c19811e02341c249a79ebe269c10682830616402a4d3c20d0506138426b84e508d240347549011035230644d38967093a264c7ea89a898330de41bd878d00d6380460c8fff08c616541f483b1083d30661bc84690f1a3f8c1b98457185e0fb41e08c751dce3e6c60c8ee312cd4046141820d09ae11a48078fc4934f274424e89a69feb3fd46ee4fff9fc63ffa754c46906e63e541b781a3041e09bc22c85d31f4e175476685951d523062807c45908ba06747234ea99d5215ec2bf89dca01b08341418f5f201711cc1a245f58bea1ab41a089caa00f04241a2500189de15727fdcab91e653f5e024826c9ebf3f5c10643418bc20d022fac57b1c5633dc2fa4ee39eea271c7ea89dc991712dc645420d9ff63d7c1858305041a3b8c80050039dae2302800c49b1c6d3fee1068f5f060a0c2c7834ff3857e0e1268bcd17117d3d7e7af85f705053fbe1b98ed09f4b179c29f4f5f841a3d7c7d2849b1dfb258c4b2857b196238cc1b986e120020da2222c4451df93e967a389489bff15ec6ff8e329917111c645420d841a25347f68ee386161744141817b1b521254260805d1f4a026c7994ed98af23b6234bc6af1dc5083634b894d1fda0a0c2fb898302f60dbc137836b06e6253410684af1fe615ec25389a88e1b05cc38646979306253434b8fed8936259a34bc94d050605ec1b5836f04de0b147ce84c103ce36a437481a308820f040778b2d0d861a5c1cb8454922717842f189129fab15ec2f084b71fea17ba7dfc09109993e767f1828302f63e546468019014a0f3425f86e8933b267424d849d132126764da84a713391a76218842b01490a0e1418ffb12d2400c7fd8283200e1a724d5cf9d11751a768018ffb05063f5424c869d1f7e257a34ec4a11ff60a0c7f689ab02f63fbc2eb84b506d60dbc22085c906e6321c2f986f70d3a11b408a833c9fab400c7fd82831b163f541418ffb201312844a2500786160c146c5cd8b1175400e7fd828312f13fee7fd896d1e8e400a802c5cd1f65400e7fd89709caf3f241b4836b190e05cc72b43418d3630cc22384b708da17cc08a834090d305ec1b547c386960d543e147b98f720d34434469f8d3e11b2800c26f0d823fc27cccf990f793ff608a83369ff712648008fbf1ff63ff2800cffd0bae128477889489fff3e9c7e54e3d9c7a1b7a1a2c34511853ff624c8ff91f7e259a7fdcf4712c53fe64b88f1589422532782ccc11bcd38de78288b68d9b3c547f846659c6e1b322e2c4ef0886171435686651c06114c18c4fc9803e3f227fbc3131f293fd667b8e2a9fe73fc465d85f48fc712cc25a87e29f4312cc7d04ea99d523fc6277855e841b05ec10684929fdf05ec6d484950e1a3f627f6c4a1093226c27afc17b18f538960f580d0969b05ec5a64283850605ec7af870d1c4a3ae42e88feb9fb212527f3c3c11c893f8605084389fbf0d543e44fdd86961f027a2c37304de366a657c3c1195d231616a85a68507231414187791e89231625088c49e8b0c1463d81771fc630fa798c3c1071e0fb277ac4b51dc13ae61b78ddb06d538960bd8e248d4b1a943664e25861631ea4d7c41507ad26567dc8dfd1955261e4ca89869313068c0d380bf00e9261e4c484a30932261a4c4c989093a26ba141c283132a23164628f809be713dc6f94e099e8a22aa647c31106d1321663e834392060d0c4404c7d86a20d1c4334c1186a21eda141c2831ebe05ec38684cb079a1254226809d012e00842e88c7c8e1b024c647470b881e0f341f646f18de238ca381c35110e117a602b805d0112025c71242838986231423a85f90e060a0c26188c50bf21e6438584750e8630442f442838f320c2c7f1828306de05dc0cc81131fba00d401b81628e071c2c4628475190a1c3401a803701160264381816103f11c3646284750e1a17a2642cc851c122ae414184c3118a17e43cc870b08ea0c2c798836f1d723fbc7f28fdc9d73231455c828306160dbc0bb844f06d20de479884c30f321c0c0d48fdd1f963ae41f58d4b07623a52704c50f19091c4e0d18def02bd1c2e3858e09068917a67e684c3118a17e43cc8f331f96007c27d844f0226174c3898fd30bd2)) (q (ReplayFast.packedGroup 6 0x195c02b8b33052611fc083902f01820bbc04d9031a0263782817c05716660a4c673850f0cae373c286821b205e35142de831d0612404c60bcc670136167a32bc50f16660a4c6738d2320620e6c03a80910182131c2de8cc91a3208940ff8e95052601d40488657098e0304691845d131212344658a1b10e621ec25a83a9182d40c62878b330526339c691903101820bbc05184c71a7d40c659982930a1e339c69185bd1aa234fa817c28f203636ba816c4a10e0540ae45a902586a221ca381c7031165407e2f586df18663e842f9501d867a039c2e948e9811e02341c148af915e09c44744b339666339c80e80c100ea0bbc1cd80a3203e17dc8125029a02630fc813c101063928e660b8a39184940962638d231a7d407e2db901d8a1e2ccc67385bd1a46407c10d900d2039408e27c90218ae6080480d501f9a4608940ff901d9436218a80dc5730b160a2280cc1010041346627c8d190ae5404e183830900413f261869012966f00e404d8b369cf307940e8816296670a7c28782a10a1a2ccc6e781ef1f1a3eaa0f7c1ef0add2cce150850f053e0864111806f1a46015c6a285f706860e7473c8109166616f475080211f9204941878c2f01d92cce8068b329cf311f473c8f24966740642cf80a118ce0494599501981360b347e5cfcb0041405e2618449201540566158bf90bda309a809c30f004140462cf85bca01f0dd4435500d85960922805c4c3092a05d4265841d081e16f2803c19b033a0592801c5ef1fff177c4bf4e9980623a627fdc449092a06746e64fef92460dd44814fe3804202940f2817103453f5647f857f11f93d2e7a588be9197232c45c4fcb824a0cda7e4c19b01c6056a7ccc17503ca068a7a7c0d1034a05c40524dd982e203ec0f281a09947111c25b8ca2982337642c381ef04fe09ec32284f91e9e16ac2d88511043e088c14f8d510492016c6088f25006a3a52608c45d0352069c0e08f0d195a038c6084f4f89f23d3c6dd4f5f8352069c0f28cac9e9f16ac6ecc21f1bb13ca603783ee9dfb174419c47e983da13a23f2c42507791f8e3f187e9096e1f92446c4b5096622321a7c8c311020d3c3ed4efb920622041a487da9def24641ba88f29dc73e8c4b34dd983de09fc13d864504460a7c6ec83431dee167412480a11b4e0cdc06d8ee281bf037c07085d29def179c7284ee3834e038c19b49138bae244a766c091014207e2754c30f06713a2602581eb009939b60e384ca9caf07ac77d4e51861e37cc07580e701c20cec6bf81a09bb307bc322822304fe09ec02d8e511bb2008472b8e749cb7069c0898155834a05540d34e578bce0d0a6ecc2230a5237640104d09867234241c14e5183de09fc13d8e0998ce16726f5c14f034534fe23a8e9498fb07e40d041ef8c8a13e42b9805d082e087c111821903de161c2c5824918fa0f542d982a31bb201a401080a502f211342488c5f03a2071c7368d3e9bb32cdc1a14d058f1a1cac1a5874c98fb16cc72141ef83de17e2608c337068523861a98c1091a7132c24848d186a221fa465cf4f12e119460fe865083df13e42b9841700ba19142fb821f043207bc46888d307aa232c2f385931cea2382465c5f7082e0f54465805d0b3a026c01081790922135c7938dba91a713e42b984170bee191410f81ef11a20864469859d0a522cdc1ea805d11c12cde01b809916670e0c19b48e19b4200844708179134f01a40d248e1814a05d4260802111af113424848d38bee087c2c985548e8f1d1c45b41ef80de390c1e882c105ee02340f78e5a91a3087c11183429197105c02e85c9089a008404d8e750b390d0e2fa83428c8b13e4140856f119605ec322836d059a074c6b948cb89f20a042b78573082e232c1ea43438686230a465c4f9050215cc02e856f00de390c16085b3043e086417b808b01962326010817703491f861b7836902e61bba2facc7d1c110fae63083ee841b34146cd41e7966e27cc1dc8b328033083400c81e70ba20c2c1f584610212269a1f5c20d050611cc0f3830b00323d7c77b828306161f8208bc8ff0fae045c4ab41e7850617dc00c820d07d6079c232838f1d1238ca0f3c0191e8e083408481e71e060062120cdef0345079e1f580191ebe08342fa88c903ce090427788cb08ca0e3c7a448cb8212230471986e10d5e380c1c7845f0b923fbc72b45f59ebe22fc1f580191ebe083471986e10d5e380c1c7846502123e621f5c019041a0a0c23988cb07d63c0c0f388d087d70a0c10688cb03ce17d423980191ebe0fac1208e330dbe30cc37086af03ce380c1c785d708c6172472b83731da217cc46b84b711a5232e106828308e6006446588e11e05232e10680191ebe232645f8ee3116e400c3a3c4b7116917d6106828308e600647af84591196079c2fa87471e0623443a3ce330dc21b7c35786c1186609042778deb11923ffc72887469193394446449a79ebe239e77b8f989197083414184730032232c78188cb00320834141847311c33b8c468c3531dfa1f647ea87cc9197006410685f51dc611647af8e330dbe30cc465878511ce23544688fff096e3b8447048cb80320a0c1068f5f0bea1164807836b1f2a0dcc7d38d248fc311cc7cc45f58506083423980191dee0fae106828308e600647af8f9880330a0c2fb8018870305ec24a42419196127446a40198032) (ReplayFast.packedGroup 6 0x352482581a4a09b041c6528ca7034e012c6f7816097430a0c5d0504b838a3ae278ac5f71e293d0e7a188b09e2b232c8168f149e173c2c45b502da05a232a81dc1a9034a040481d50359ada40d481c504984e20a5a823c49b093a24c2822c1091c81410e0868ab9205141062c3856e8caf2f4c15083d50402195a81fc17b034940f624a903b80b2008281cc4f90a92161c5e9856f206f1ca473c50359fd630fa819c05900b60dba4d0c9a11372128c4c849a18942129c4d04c0b98162fb2664ccc90b7940be65681a4a03f0f641eb8ef918cd329e0838ca6a01f13242cb900783a60daa7f5c1770202069a7f0cfbf135e3e366de848f1f1a0f5a7dfc3d907b63e2e2168f8a9133225c25088989e7335942494ef9820205e40d34c0b980e17b46054e7998c6150246bc17911ad397e15d82c10add383e0468fe09bd7072409640af805602ba559c201051d050e5598143027227e26edc1c901c604aa68dc1cb195932a600f8224983f28cc60383bb183d195e0518288854313e42b785730b120f5213ac55b04e90306060865705421e9608684630daf174418e42a18cae03047c887a505421b5c1a1830b00ae346c10c836f06d206741bc84631c2e1724617803706791e962fb87a4982f118c23285c90ba2112c617847303fe2cce19e8339039e04b2470c46302120d3a3d2c65701820d3c08484630ba20d0c59b86570182015c23184650b9211242258c2f08fa07fc19e87a51bd51e9e2eb901e8f4b348c0cd819d195a11940e4815b08f9195e06086570bee238418282a1182e088c18e8283033a16d46a48223063a04046ed819d00ae32a410d8b330f4e12643d24ddb80ae320c03a808b187d32a61b98de10446015c6548075011640a2654cc831c661b7c61984571951305e182819f03363f4c6a4836f194a07946ed42a18bee144415084f905052cce80c81a291c3195c2fb80c10dae0d0c185806f053e0dbc0bd898685431914034806f0bee3e4402b85110b9e13ec14f82a106de05dc70746d78bee1b5c14146578bee195a463c08d1f7d195e59980c100ae195c10d90290136231c14484f90ade16ac28848c78cae015c5998203118e030402b88e10b9e404c288808b1df2305c03a48e18436397a463c65708ea03047c883b11a46015c10188c70436015c73c88e11cbf0c740808d050041238618d8e5f2025080e6508b370405231e10d80c100ae17242e6844d0a2200842da8099013639ec1c1875b1e720dd43a646578182195c36bc4f90a22346c750434f869e23843de835510c9195e1a18b37166603047c880570b42346c7e486d7119611d42618fa10cae2f1444f900f13051b5e11281ff1a36232c69186d708ea39e41a788e1118e195a73cd007092239e47f546d786860c7c46585c906720cf423a8c9f039e0e0c15f86d7096a128449f5021859a167a807c27112453ab627c821b1d59384e2338e1297a713e48108dae91d723ac5e9834b1fab21c4250887697a723fc47888f9112a3f54138842317852e8671986df18662f4c61a8ca91faa0d2c807445788ae0d543f146d794662f145f086d71741405e7198c350dbe3f54619834b201e326a5e9c45706962f4a7fdc12d066d3ab61448ea18b5615ba60bc5b507d92f4e47b84b311f1286650c8bd3076e2f5a599c5f70446305c27c84fb00de015c5994e0f98ce008421c809b202138066258d510b79305e03780570446086414f81ef16670d0c59b8021130e20f62268179107a234e4d78494907b123c24883d702f2319a3f0c1750921195e7198c350dbe3d2c6198e0f06a23dc443d40c180ae03042fb8657073620f42a488d30fc20a0c67380750b0e3ab23f0c5490bee01a410c829f05422ccc2c7858d06de0da43f081731c02179c73a48d38b9639d4799483d8cae0e6c06085f700ae305c141807509f2022c04680911e66234c1ea85731a320a1c0868c3f185e20f479248d382f611244694c17818219140348657073617dc02b850f04320a7c1508c170b7a3a8421c8f33185e3fea60bcc1706de0da43f0817706f2319c2cf4c178626305c7994ffb813a319c7d5cf25020620f60bb80ed0346053c7e94657818217dc6e78657107a0a7c141888d8b0e36ba41ecdcf0bee351480b82828caf373c06085f71a46405c1418ce71b5e195c18285ab1bc211fc8194657818217dc80b82831b9e34620eac17306f6079409381d488af223443b40c18bee0302101c101187d030632b84f70a92015c22b903519ce080c1cd80750116023404880c11e4a16f400f821b0b0e3eac7fd8cad1312116c817420388ae40d467386570a92348c02b82031d2a00ec814420388ae40d467386570a92015c112820303fe0e74035883d05de16f42c683430bce0ce46be833c907b028c2c783ad107940d632b84f70a92015c1118219202e3c9473a85c9205d405e037839c88af195c2a4805708ea0e6c22e845719ce01d4045808d012203042de85871f56262480b822520260c7280bc01f195a405c6d1445788ea115c32b84f700ae088c817c343166e409e2f390239f92174a599c5490b7a10e4051840d0a823b2c12346578bee143c59982930cae086c811902f206a015c06082ef0136404c8138020a06b0a4c6738d230b7a40ce6a88e94a047339c02b839b021a01d44c4808b0122030401085bd02f233241ea9022a05f)))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc01a8039007609b42dd8d3e8e672234799802101f605dc1b781a7034601ac1f48e4f0b1236ba32bc05900b6024c04a8d731f9d0686060821f0bee06820f7c4f708d1068606081ef042a068414182a112ba38a465344698bce08fc7d940bd817a01d2150cb371e25068606081ef0a9e085427c8511054238a422481a108d22f4c59b8f271e360f4c7e4845d11ae05e4265812901d911a62248e29070211a40cc83d31d0906860f780c1054238a410a8f13068a3c940cc802102122f4c46b817907a6284426581a1011a01d2150c54f042a195c150805b033200d401c809d04da0f542d98dae83df3d042fb81ee8c8b411c49984a7128110e61388d5e87b3126c253879283df03042a788c90f5207bc7f08dbd11d507be1ec80c10a9e23243d48733050607bc10a8dbd073a14442e785c70c8a03ec6338987135e167c21c49af9ebe027c11d8cad04da054c0d24987811a07ac817406395422f145f08b5b17ee02b403148eba0163e32470cfb711711ea6060854f11920a0c17283d9073a1ea21ecc0c10a9e23246de82151e26261c1ec883d20792326060854f146d0d16473834487b30f5c1ec883d18cd1ea6288825b1a111e662e785c7067507be0f78ecd011e34ea399c0751ba23322322cb3713122ae464e812502e20cf419d823b070514e62eb8ffe848b00a40d88cfe840714e42e941ef9d9a3a6c69d41999e661cca0aac04501a103060cc8223033203040f7820302aa0e6c10c83f100ba0fcc76e85bb0b9a13e415184631db63c8a0aac39b07e610bc1f8864509063b7479585970b9e06940aa8cf906d5080e0f781990182080c2a484f704320d0c1a785e7021239d47d98ab903521ea47928fc9048a07940a7838306751bb62f38c2f2045080e0f780c10f320d0c1a78b37021217dc10181a70352118c0f28449089632b2101c19903de1e9c060850f04321e640108103034e06a40bc80e31192028c17186ed07aa0a8c2de82030c3923267868249066d1e9e55c81091f991e660f78199018217dc1a1834f0616042481981a7035205ec0bb84c30f321194231814f0b92173419d833d0a220de470b4799869e04241d881a91d12143c10c802111c200e41a18037066e0dcc46587a71dc628e2399cc2f1f5600820f7c19901820d0c399854909ee179c10c8e750f321ea40f788eb11920a8a475cd5d1f1614fa464c2190a92179c73a87a905c63c547288f1a83df179c27b81ef04f635b472880208f530c2c8198df3004203ac07081a68f333d04399c5f7018206641a787a90e660d0c59b8c1f0f320a8c02d8e1f040233341628fca8f331ea40608c551faa3c52399c7a9069e04d41a18199052603040c685f70c8a304418590330f320fbc2168c490b7616c41518e1f040209e450d847511d61ccc72b88c88e671e142bf87328f331e6420a8597034a079426547a9869e04d40cc8293018206344d782a31c3e08043d485f71a0a0a445d2808f013e028c16282c70b6a143c02584750996288a682cd051b5e16ac51b4d05935e066406082a30f5209ec1a785f706862cdc100805b1a0a395c78081a89a0b0f4c4c347a9833203044d782a300b60d3c2fb864504f234143d48dbd1f691ea60608199069e26bc151805b0bee191413c8d0508ea080414985b50b56016c1d88fdd0f5200d4744888d06ce06923d4c8cb069e387c1a1805b026a06344758f4f006e02643c28337099615fc1b9836709261e9c3d44f4f8042395c7a74fdd883e319c41e84c29a0b1e6420a8e851a0926be1a1819905c626bc70e85b7073a1444684c5cf0b8e34227eacded08ea16ec2db8e94935f06642fb86450b6e36f44d78fb58702261a7c5c5870b1e0a4278ac5bb07dd3be60e08cac9d9b06a4756c1a501ba044a69dcecd0dda40424d7c9af0f31307e10c84f903de09ec76e805b1c0e143c0108c1f1bb2349e2168d269a0b10542cb8e570349329e41e8020983f3ca42de8f8b0ad21872608c5b50a1e3a2a5d2ce070522023c05182c7087128de27c8dba9447288c4754439887216f2511cc1f181617b45fa83bb144523ae5f28a37174a2a9412a8dfa91c3022c04e8438911b00840bb8fd088af03ec69d4203982236ba0ccc199040604346508d052085080e0cc80c104060e6c470839b0b9a3b72101c5f70406232c251893c8407080c2fb88ca8407128c7a141998182066422b85f7194e2234141820311d63bea653c0c10332115c2fb888d0506080c65348eb88ea23aa446c5490b0e223481a80391cf1115e27b8549068608942f38fb4833306642fb8ff8833317dc78a80c103323ab422b828304072cdc10d8ca5040640ec044809303f1115e78a8ead194a11fc65081010436030427c8edd0a1e412c6528ef90986115c6134ead9e2a03046534ba19742219c736c34d0f6d329e23a88eb1faa2e861aa8fdc91d7041c6538de11572012c1848161006e30fa0cccf15018211d48268ead050623ac6508b37043604044c38ba11d9a066478d8e6d09252e8610d8283166e40ea475c0c11e2a11d47568283174223ac80f848f095e405a475cdbd0b6a16ac55988eaa03f086c80f4eada09a3ab4650821b0202261c77c904b97a62cdc78d4ef999420404181817b1a9206941b7837b0eaa3b3470f84cb067a17246d44ead89f2261c77c904b17a601746dd8c3f01363ab2825c30502f6) (ReplayFast.packedGroup 6 0x12943c88e2d0f351c6e38e84a709421c6c71687208f43129424f8e2f1c5a1e823cac39b02451e4e7e5879509321e4a7e5c49d09461e827dfc01d1f7e08a23cbc70906a61d121ecc3d90f2e12743c84fc3825a0cea00ace29002a015c00d801d022240ec0894fbf85d208aa0b0c09702c13ede2e585cf0a793ed611f826c9f570bdc1514fa180ae016c1514f8d861640ca7afc05d00b615ca7a7c45d07413bfe11f85430b9e0ce26e4c05b00b2372233fc6c50cfe2b224f2c5db105d249624a89e5091d20be4178e0290b72144250885a90471294250884a9043208c24f849b1041208e41184a9124937561f983ef071e0f046ea46e39dfe1b8a7a0cf3904fa3cd279cc02103023f42795c3cd097e123a6a2c05b00ba3512793c54718c615b235fcd2302b5181e30386be9e47151c2a84f21a04a256a660ccc10a093c4e30280429e0f13f42b74f0185020a1c113416d8a8e05b419485d282db0b240b64efd81be0082772c339067a073c80e812c9dbb11242308edb892a3aec2474ecd84fa0dba761c39b08bd3a6e1e886e89d13107420a8d929d0b0734803469f8bc21a7c2f94e7b88e6119273ac82f1ca50c061ba830106bd396e27e90409ca3037407084909c7f15f42ef8c809c7310bc1f64e198b0e364a702c5c91df937ae12e81ff065e0b241234dd9858e0a42032c0ab032a0194307c60f03c527e609e814513f1374670c82889b9f072c1b381869b7b14a412442d9852a0a9c16c4d91811a028421d4d738782123a1b0c30106c127960e68182828305040eb8aa913c9357e1fe840715251436286822a823306bc08c4d0f835e04f408ccd0f02312bbe1928aee9ab714441144d3f840e0b0c1234d3b81b6011c0954d27857a0bda684c0e31bd5341606281f899ff002c00886e48f9b1f340ec882a99f3036c0974ce191e20d1c4584cd784860892666d013004203f418e4cc9821a3282469c5cd11a61242657c57b0d2e38aa653c425072a169471f8504993f0e5c63ec82f0a1531be2be8ec31bcd319e27e853e98931adc37c4c1f995e3c82608c9871d2d1576772855c98030a1413c8282819b070402c80cd19c12f860e0818297a7089464b8c88978b09745dac1ff048d18ae064803503a618aa146c05b05860292107c28d0512083c2b64ba5837a356a306c0650c1a04da5ccc4f90add2cc627e8d9e804702a401186f2960f1e345838779096a1dc2583c039006e1d0c1a3874d066e0dcc378446b888611aa577c323173128e601d8039006e2cc45838515164d28de2bb8cb09447056c0858474935f179c73d49879bc61bd2464cca1045114662ef851890ab0ab46004847864a2ed23cfc06f07e11d5642a88468e6702ac3cf470b81b61d52341c02f19ad18260d88d90854300bc34141a18c9618240218005046505560668d00818311cc230406381820884060821f0bee03040d0854f042a1ccc031839b0a221734231810302460a84010412380ae01741f840638e660a8403180c103421ccc2a78215024614442e685cf0b8e0554147802111ae1c2c26581d1068a327c19d428f80b2017424a41558342048c7c880c10a9e14440aa84f900c611fc78e8d4b02e32c4451a41559bda312c1f641238a1a03042a782150342018c091847f02aa113446b8179092a0f9c1e6834508d2132c1d8808d00923a520aac0c10a9e018c1a284690e66030410a81a100c611fc0b8828f02460d140aa80db02523f0a0aac47f068a006c1d884c30a9e055447480491d2a10b48108c27135e1f8c19880df0285055626183450a9e0cdc11d81550142167c80a46bb86a622f2147c54f20722f4c6e783e71bda3a5402480c5034905c639980c10a9e08540d080630246038c0b8801b08fe0d1423483b102aa0cdc4748f0d05ca3f5a0aac7590476349c74a41238042044c02c80570112024c63e4063834203042a7806307361aea031c733054203040d0854f042a018c28885cd0b9e0554091802118ce058604984cb07c10556060854f00c614442e785cd042a05540d08f1d00ae008407d816101da0494261847511c23e84613416181f63c74071819b08ea057a091c0fb11ae05e4076849502460f3426540638a1a018a0aec1250679018e0d08733018208540aa828f02ba015c02e83ef012e024c02c805d1e72132404a838300ae006c0c68e5b1ebe06942dd814715de025c04984c9012a0e0c02b805900c638e43b9415d8182085401080fb130e030410a802101f6057423a82cf1f920494475816104ba0cf2167cff91e0e1284470415d818206842a78215004203ec3998155051e038c23a88c902ba05840af825d03360fbc2168c411fc60b3c1bf82cd08d226be23a8e0512c212644b54987889a05e424a8dcf034d23ae2e485cb01d90b3e0b0815f04ba09940cd82ce919303ec2a78dcf1f7e069c13280e302c10b3e1f781a9085a16c41678e5682ab0684060854f09f205543d4c39b0a21055606081a10e66153c10a84f90a222f4c6e783e7079e1ea4150805d1e3637640528e5705da05523d4c2e50b1616f2399c1a10182153c14184f90a22195c1cd873308fe0d143d48035007200ec13685bb1d291ea6185854f09f214441cd8215111a00841bc837b02ee3f4c23483b10f5236bc2c485b11fd11ea66e783e71d9a31bc74a473385060684060854f09f2144432b839b042a)) (q (ReplayFast.packedGroup 6 0x6ac0d08086838710247598a5683430004520809f055e0aa45e2411f8166291c0e58a3d00a2071451f80b103a6294c0e78a3b097a29540008a410356027c20284671d32384c52282af05e6290a059ca55000229040d580a1011a0ad40598a3b039207440e18a3d14a628fc02880b1023e068452285b90daa18ec0f084cf08791b560008a41006206ac34785458812101452b82099d66292a0d0c11f016628ec0e18a3f0162072451e805103a2294c52a8001148206ac050808d04aa06840f084cf087a000452082b5006206ac2d085ad0daa295c53e865a8343047c0598a3b038628fc05881c9147a01440e88a530002290415a8031035618ec320868f0342101428982091495047e83780b3a0e200045208327056a06ac059811f147e02c461e40b3800229043178cbd04ae0004520832714aa06ac04f8545196e02cc5e2ca43148a0bce14e82f2897b07140e78a3f027628ea177ca451c0e290a104c4012079075e050808d0879071e05b80b3038312f451f4129a0aa294a000d06d0001047e0e181c11476334c51e4003898e292a000c001013e026404981ff048e04a40104001a0e628ec0008002808704fc4f0403f827a28fa001ca3f038a291c0e38a53000641dc82a4003947e071452381c1147a00fc104820714860dc41ae886a8003000452b81ff20ed00064f0813b016206ac819906b008600040018683055a0acc0eb8a4520c2290a021c13b007e41ac05881ab023e010c0038cc4823f41c4016803f035602c483586f3196a28f415c81cb148d00fe128811f14760bbc5e2803e85df0944046813505de0f5e66789e085df41bc08fc251023e278409f803e823f0944839403f813e295470b8a550a52295c01f8a3b039e0744832403f94aa14a452b852f1496101c4f09069007e294c0e981c720ce28fa01fca4b08ce295c28981ab0142023418f811f0c621a1c1dc86c50756293c526803f076e002c007868314920ae415682b307ce291c5228a4305de0f5a83bc09f049241d62948a54a0e702340254bc5813e011c0938bc4a0e3051451f81c3027e28ea837ca3b0386051451f5033880e100c819506d84be2952835c31f20d3027c5da506784a2075e52a89e1013e07fc0eb8e6514960edc524850f119141962928a46a0c702841d641d783ae0454523815b06461f02830c6d306f6381a82fc1cf026541763698a44a0b700e419685d301ce30bc227426384c6295282cc32314750316062804aa0af137426550558bda295a81ecded149937de051809f0bda294c81e84ca81770b0c5218053057a29141658a57005e0a94051809f01760ff42d186210c3219ec31985850ab617b45268a53099a12042468a3d1bee04861ae816e8013001c0048120a0a731c45204e6f80a607f4737905184a2095402589e09cc308dc3168e60a09f28ec1978a4698b7119c62d504d83a615a424a84cca09730f452050478ab20a42821c035018e029280ac31f065e405451d50418772293c81ec4d514a108c634780090461060e1ad818d030540ee0ff8f1a9d5f291412c81d7007a03440b280a7011e3abc0028fd50a1e39bc52081ff04be232412342b180a60ac46764fd394a20fd47e98a4f07f240e61d68a4aa06b0eec5244fd387ea049c1d68a4b080a3f4c5294d3785520abc5228d37148540ce525902f98c629323a9c259148a1d4c52a5025829e3472811c03307ee015405c83b5149229441358a451b7a407c347863b0cb631dc7c5842705be0b7412982931482143c7ff501f835606bc0d68a3b147a0544071812ca02f015452a826b148a36f434a8a3f01720fe401981b30d1e405a6dec2a5054e0aa41568a431482295c10382631b79405e34a8a3f09a206cc52a80b90c7631dc7c5c13503c1316e0998a3a8d4707fc12e82488c5710143158a528d2b0ee425ec9e10853316c52842ef9a7e0aec197842905de28ea214c6310d461a5431786a11a7e0cbc51d8e1f0a26081c161808d014206ac1bd81c503a60bdc6ae8a3f14a616847c5855914ae10242c2807b085216ec52784d1097a119c259cc63149510a62d0848109660f541ee84290b76293a177c31f05de0a046d381cb038a28f451f9015827a334a749c0531d253f560d581b31faa294a808c1450342190461e81db147606347898321148e40440298051148628f40718e0aa0231a3c3728605000a3aba789c2350dba33440008f12a017095452a89e118e235345274c7184a629541dc89e104d20adc28a804d14a2054451d832510aa31c411a4f3d87ce3cf2315c3ff07f22934527805d0c55401e2468c74908f211c51d4d879b0e29527ffc25d1a713f760e781311fba27847f4c15114a13f8e5278fe19a9a29527eec1cf077229445278fd5881e3f4e26a84ca9f9717b452345258bda294a28fc5250a3d28c65188a2907723012518c3b5076e28c2717c11119411f263e488b106a624f257ec8fb06ea2472503ca07027e2bf267ec0b119f9319e0a2813f15ed2aa606a868294fb10243474a698b0e319a515c36f03960da24f3c5cf0ace3ad24c6c4a1094a1fca3cdc4c902c202920a0caa90282279a3c8c3b9076a28aa3aecdbb07491cfe25484ab13191c760868ab880c3018439f47198e3605a60838ab880c31c643c387770ed61d74138805d00ae016c02c806114fa29a41e181690ec91c6e38d84a90956) (ReplayFast.packedGroup 6 0xe3413541218252290401880e3147a0144072807b01a6007c1b981b7026212f416f863502420fd420d841d082e18845258a53149a1a4c2448ac9071a0d740aa83ca824304c407380e50242080e28f8a548243006c00b8001014a0b7c31a8131097a038c51e81b706e604a452080e501a6007c21a86510b3e29342f6820318c2290c24081208b3f04c43288d51149612f40718a3d00a201ec0db8129148200c400d80170002029421a86210d260e342cf80010ab20f2c24084cc8ca304c425e80e3147a014403d81b70252290401880e501ce006c00b8001014a10d4310869305be18d41b980d3003e294c3288a4d09122b241ae8a430406156432ac3cb071a1602328ca3d0bda18e624883da8bdb00c42ac85690ca2290a21ac43514a610142c0cd51149510d60008d5114960fe4527859d086a132a16fc131097a038c51e81b702522904018805101ce039403d808705be0fe41fb8a4b149a14c46f642df81ca039c09880e3147a06dc028807b0252290401884bd010e006c00b800107ea02942f68a530cc2192c1b9801f149e33c40648a4513c2095416f85a10b02292c1ff8a4d0b3a144c6748a430ad2080a2f6c405149616062988d50897b005c00d8001014e02d40528411149d04c600b801b0002295c09880a7016a2f0405241558ab2080c521413194ae04c429281291482038c51e8051036e05543128a4b0a2a3ac419ad00b04ae02cc5224155880e100c81e8a4a8263295c0948a410062038c0008513066a179c09881552066295c51e81b700a201ec04386410bda294c7448135036e005c00d8001014a132c26781f103c228fa0aac0e3147a0dcc0948a4101ca01ec00f820314860c840aa433594ae038c51e81b706e604a4520803100a2039c072807b01a6007c2e984fd0406290c0fe835d066a09dc2ad8a4d2066021c31a816f09023184292433580a201ec069865519e618d430c816f080e100c2408a4b18ea2932101c36b052105560db837300620144137835d14de0dc447686490b0233b2094c0e3147a014407380e500f612f418f8335024a0cbc2e98a47036e1b545258033025208fc10184fd14ae18e46ae840714860d740aa83778c3e19e46a741559aba290c00b801b0002029c05a80a5199e293c20589e1149a1d4c2ad886c825312f41978a47002e006c0008155014e02d40528a4f0822103c0944155803e092436a8a4b0066038c51e84bd065e291c0db80e501ce0cd42e9831f00a201ec5e28a5702aa293c1fc861f0cf206dc03d801f1a9e0ddc521835b0ace37620aac0e3147a12f418f832f148e1b54525801f04922f1452b8125002e006c0008155082228fc05280c913c205147314bc584a200cc0db805100f6005c00d801f0002101c30f86790c0229f45278bc1014a344c0678a3f148a350c6ca82931a9e0d6c1448a429783293c207852494fb098c08f46d5897a0cbc52380e501ce0cd42e985351aa2131c52b84190a4912f600f906d048d0a961dc8a4e84d70f2c1ad904680f709ac52b807b20ea01ec1528e1714a909ae25e807b054a007c2bb82ad148a09ac6c982ef8492098452a426b8572291c1528001070a12f41598a430ad60ab452282b9148e15dc1778a4b00f60cc470e853d0daa09ac4f046d5876e3b0452442efa05e01ec36a8a7d14ae0acc15682ee8dab01ec64b83c10daa295c53ec53b1aa11b5625e801f0aee0acc6d78a43050208aa25ec07b097a295c15982ad1486291414e8c86897b12f4208841b083a105c5278a4b0cff294c52683b9202e278231cc30f01c60cbc1b544bd80f60a9400b801b003e000405284bd0522290c1538a4520ea16641768248897b006c152801700f63ccc25e859f040714cc10144bd86b601ec15280d30002039c22680eb14760f6c51e8a4d0b3e144c29d8a4b0cfe10262668a5280f70a9400b801b003e000452082b705520abc52b8a45148601ec204828b1a66166a204ca41055e290c15a8a4708120d9c03d82b714ae000425e8a53209a113426644bd94820abc52182b714ae15a45268559056a291c2048367147a0d6c04280d309122b2431c869307960e347d88a4a8813290400082b5148e0abc6d38a4280f7005c5208409149e0abc52182b5148e0adc52b807b054a034c00f8001083a294c25e83871afe0a4418f830f147e159c268901d0666343c51d44bd856e295c20b8a4d0836292c1c6841d14a6005c1578a430552291415a8a47010a034c00d835b1e660d9c51e8489159218e434983cb0ab23b1a204c2b714ae00042088d3685e70c347cd8fa684eb0adc23385151cc108c61dc8a4a83a30ee45258a550a5e0ec20e1c03103fa014c05a8257064232fc65b8a3d0c922f041588a53036206ec51f8a3b01c6409452841ab858234020d0c14f0cb9031e1598274817310a451f9023149a105402e8001017229140638d310b5e290428a8a568173144c05c8c53011e385c1298a40817336f42d08429147e407c28983f9016a00cc6298c77011e054470b8a3b14820b7c192865f0cb6192411840018002418c52540b5816a02e40e0411f87722782000c001149e0ee44f0808d18a62952059cc5513c1000652a80011a9a2782000c001148202cc52381cf039612f451d8a3d023e31ac6b0411f94aa02cc52381d314a6072c0e28a3f0162047c52581c3147a01440008a410062))) (q (q (ReplayFast.packedGroup 6 0x294527840f0816294c5df8a4c810f007c05d8087038e291415e82ee810f059c05d81ab002228ec04382c30592290c52383230665021e0288011147606d403d802f02ce02ec0d5808718d6010c52580d3003e00041278249063e0c3c53e8ba501da293c529844d14a2103c26a84c48357010c5258011002e006c00f800107ea101c2028a5714a60b2c12780a5061e03b422688c68177059c0218a4b0022005c00d801f000202ec16483710356291416f8247063e0c3c076844d03820fd420280a5118e294a0e0c011147606d4028807b01a61a0c2fd813d03810b7e0b38011008641d412f82de83571b4c0288011147606d403d816701760b241b8802f0086292c0d58a4f07f2021c63580d300020c7c80a8683174a28fc09a8a5314a2032c26c81f88357059c05d82c90086004400b801b0002033c0d582df04c2331a1b8c5130086292c0088a3b01a6005c00d801f0002029c05a81c7097a02945278a4505be103c20582610df6294c526831f177d02ee008816711d6007c52a80bb038e0dc205dca550022059c475801f01760dc652282610df60c3c19d40bb802228ec2898a4714aa14a452b80e30086292c20381b500f601440698cfb017629442338a53003e0ccc521833506b60a246ae82931d12010c5258407002228ec0da8051005e01ec0008cd50b46132c26a8a4e866b004451d8051036a01ec0178d8e8667004451d8051036a01ec0178376817706d405d8df7149d0b7e4758fb70a7a173407641ad80220c9451d40438086004451d81ad024109ae15f82c5148a290c0e382551d2506b60d6852f14a9080e12b8a408373291c6fc8a42836f004451d8017003600040db41ad835a131a0dbcd71019e291c6988327148106b6021831f002228ec00f80a3049e04861928a4080870eb420c8a53002228ec1fa81bd081a293c05a80d300f6104c52680550d0604d404880490085039e3168a6e81c7004482c40b78c6e19e46c14011816e295c0738581002202dc52b82c1148a0b2c5208253059a291c1638a431aee004405b8a570596290401880e3147a0b3452382c714860d740fe82c1148a071c09080a300a201ec06986470c9233cc3198ced04ee05bc1ff85590359039e05b8a5701ce039410140b7802202dc52282bf05760af45238a43148206dc32381b90a260c8453741b9836e191c00880b7148a0af452082bf148e0aec52181b914960c8436341b98022028c1d741b781c628f400880b7148a0afc52382bb14860d7415e8a4103fa0484051807b01a633cc319827702de15642ad81ad89020f6c52640b7816e290483680e3147a004405b8a410592291c1618a4306ba06b44f080e504b20dc443541ad81c628f400880b714820b2452382c314860d740728371011e35e412e886a816f00440479051016d04a66388fe2816f40cc01881c7024200440718a3d00a2039c072807b0c3e32f405b8a470242038c51e80510022028c1d68a4b0a2a3ac205bc0a3058a290c0fe8e69016e292a090c0110146023c0718a3d01ce03940dc81ad14a628fc21489e1016e292c1dc9041149e10f42da8a54816f1b6c52a4011816e40e40db8a5704d6006c00b8001016e02940538121148e04a4520803101c628f4028807b01a6145420383c7147e06b404383870dba1a14372863514a60c7c00883ab096e354c0b741b784d6006c00b8001016e02940538121148e04a4520803101c628f402880e701ca01ec2448559036e293419a8333086a174c2b389e714860c7c0fe8cb70c8e1924679869119da09dc0b582de866700040908a4706660e1219ac00101c603940738121148e12240db8a4d0a2614c419a8a4a836f15942b481b70ba5122605b8121148e039c072820320410cd6135801b002e000405b80a5014e048452381291482038c51e807b01a60ffc19a8a53070e06b451f83c78d2a344a1c3c0510dba0c7c7ee4335806201440dc86dd010e0c7c31a838706b62b2216fc55909fa1952135c0b701ce039452a826b0db6292a135c01b000202dc0948a4104d6295c8058a4520860552135c0e501ce02dc0948a4114aa147c2ce85af04a629120dbc3331d69068633f8a4e816f02dc128812914820244025815584ae278205bc129148202dc1358a4307ea00c40718a3d00a2039c03d81a114961064209841b14a6125c5268a57037212242ad861f0c4206dc65e8693112232dc0aa822111aa0d1c4e841a185be02dc1358a4307ea02440908a47025229040718a3d00f6006c206863d081e292c52b8a530a2a06e474940b78252290407180e7000202d425e8a4f14ae1034207840b1496125c19a80b713c202c451f81a114a102de51e80b5149e102c526840f14a612242068a57016e35342a040b7885228fc05b8a45148202d4527840d14961454132888e84d7038c51e826b037206b45298a3f0832103c525838b8d2a293a135c26b0826102c52582df949e02441dc89e11fd20122135c0e3147a014403d83f50252290401880870c6a188434981310122048452380d3003e29340db829106b62b245298419081e292c52783b913c23f740928048836f293452b83f500a201ec01886210d26187c35085591b5e05542448a530832103c5258a4f0a2a0e342c28425078d05561fa83cb07920e2c1ee839f149104c61fa80d3003e106c20e84171496294c52684891592) (ReplayFast.packedGroup 6 0x28fc06489e1082216b403d8a41016628ec5288009000202dc18f8132816f02145228259028a071c65b864b0c823f540ed84a503c102ce192864c80f7023c03d40318062294203dc5290b3900c62d68411087a29140e3800109aa138c5298a3f0a8a06cc05b8a410062094c0598513019a01ec16682c7148e290c19086eb056101ee2cc807b0149033601a80370177211c4f040b780020b2c294825f1ca902ce0e3800100620aa41298e6f2022290c4f0805b058e00d4052408594aa16b420880cf087a1384528407d89c210f203dcd450aa1010e1978fca808332b451e401793c201f404180850082010c0008017058233c2021c009003a01745268a5507fe292c2938e66808300e48254017947e2784522801107ea000400b8a41008613545aa80410b39010e1fa8001099501062948aea802f01f404180851879004616582cd14823a7452340098002006c00b80111476010c5258041147a00241fa8407080a0ffc1fc8a5714a62934527848d07aa311c2cb8a3f0d3a0b2c16082cd148229145238fe11d3a278201fc2a513c1002605d8a410012294c0218a4b0002294401f80b5038e02cc5278a45014613540db82c10576131452b8a430a2a29bc69780e2807f010c5258011147629440048a53002e006c01f81af147e01ec6cc838a80f7028c508403f802228ec05d8a41064a004451d8a510012294c03d80d301ce03a452b80b7019a00fc34140e981ce02ec520800914a6010451e80431496004451d807b01a6005c28a80e90d061b7409a900b148a34f452783b918f22782074c00914a6010451e80170036000402a8a4d082a123446380a481cf00245298041147a000405180e700aa293424684cc81cf039c522808f017629040088a3b005e01ec0698ced0d06192409a80e914ae0b1c5218cb704a209541eb40e98086292c03d8515201608d2073c0bb1482010c5258011147600bc03d82c10576295c521851500a632e453740bb8012294c05d82c314860b2c52b805300f60af452281c7002228ec01782c9148e06ec310869301c6028c00084cc81c7010451e80431496120424686cb149902ee05d89e1008228f407580170036007c13182470492409c2918a548177010c52583b90175033620e8a108177002452980b3008228f40218a4b002228ec017807b01a6005c00d801f0002293c6cc840f147e02940d780c913c204ec52884d5098a12042468a4d00aa0e3430c86170d22009c1e28a4907ba361a059c0170036000405380b5014a103c52740098012290405d831f0166071c82e40b3808228f405980bb063e007c0048a410592093c5788a4300a6144c1238011147606f40218a4b08ce00bc03d80d3002e336c3108a7d0d0e293c3628a4d027a033451f40bb8012290405982c9002228ec0de80431496119c0208a3d01d603a403d80d3003e2e943188687017633ec02980550016290c52683ab06ce144c6ae824f0ad60cc42e940bb803e071c05d80e7148902ce0048a41003e291c07180b3038e291415e80bb01cf144c17740b3948e010c52580d3002228ec0718ba519ba002452081bd08ce00bc03d8cfb0562290c16180b720a900260d680b3148a010c525812914ae14540738011147606f4233807b01a602ec0048cfa81cf010c52580111476034c15d82bf1486291c19380e7174904a60598a45002228ec0de80431496119c0208a3d00f6034c00082c1097a02dc66d8cfb025204d418f8327147e291c065837d02ee07ca05bc041147a007c0298055148602dc52641298166291416084bd002228ec0de80431496119c03d80d302dd02ce0088a3b037a010c525846700f6034c0e380b313c210a451f813114ae04a40b7c13d19b504a600f805300aa290c52681290ad23762098c1c7002228ec0de80431496119c03d85152016021a094c041147a010c52580111476034c1ad8367148e0c9c5d286771b2902ce0e380b2816f105c2b4829103020f6a059c011147601ec0de8c3c810f1a1467f83aa808302cc0208a57010e29040088a3b036a01ec00d8001058212f405b9043187a278205bc04114ae010c5258417083a10440d040b3802228ec0438a41064a291405980871482010c52580111476005c00d8001016e291c09483f507f218ac0528d1313c2193451f4129948a071c0208a57002228ec0da80510086292c03d80d3000233ec2338a5314a2107426b84ca816f02cc0e3804114ae021c5208011147606d40288043149600bc03d80170036007c00080b70c321b2419983350c661a442338a4306b6294c0988291014a15642b48a4d071a0f2c24088c6816f010c52580111476005c00d800107ea0fe40528a4f0192344c4f08e9d147d02ce0e3804114ae021c5208011147606d40218a4b01a6000405182cd058e291c521832706ba02dc199816f080a12042044041810e29040088a3b036a010c525807b0a2a101c05981ab148a071c094804113c20c9c1358a46835702cc05180431496021c5208011147606d4069800105760afc5218a4703fa0d7419382750d8e01045298a510c8e02d43198a4f1d5605ba059c0431496021c5208515002228ec0598325017502ce0088a3b010e290419280418086292c2038011147606d403d8051010e290428a80d30d061b748058a45008202ca05dc0431496004451d80d3002e006c00080a7016a)) (q (ReplayFast.packedGroup 6 0x1c4f0802d148e06ec0008a45019e032c5278a3f027601045208327001a2952020c001148a010436940018082001c4f0800104aa010c0ff8a408003003c053800713c200b40088a3b148e06ec0428ced19ba1a3c31d8091010e290419386dd00f60002043c1ff001e022c04480b2810b003c045800900a601545218a4d04023c6a021c00f011e001c4f0825104aa091c5204041948e003c045800900822904021805300aa290c52682071e35010e18f8011147606ec00780a7000e2784016868f19da18ec66e80430003004451d81bb001e029c00389e1005a00240008a4f1a26033c51f8a45067e182451e818319f9010e00381d113c100360218ced0d061924006823700f70ee4001c5130005010e00780cf149e001c4f08053016a290a020c011007f08bc19b4011801e022c044800900222904018c1ff004100460088a4b000e27840188087054900c60188a450552001c4f082550022292c0048001026604b47e98135063e003c05383b7046a3c4c52483b919a201fc52a8d130c0a3abc51f40318022292c007800713c2033c1524011801e02441d6400f8012000403d8a4b001e004420c8a53036606f451f8a3b016e2942008c07b2071003e03d8a4b075a001c4f0802d007e071c0218a41055201ec5258413149a095420c8a531c22196c0078a4f083634b452b400f806201ec52580c7010a293452b807b14961034000803b001e02ec6fc8a430ab6010c52081fd002200fc154800713c209540048ce90c8e193c67986910cf609dc2c2835b0b4210ec1ee83c9090205ac020400f810a293402a807b14961034008803b007e010c52082a9000e278412a81c70002034c749800f0371034e03d8a4b018f144c625400f802200fc0218a410552001c4f08255038e00b400480010dca1b74002831f064e32d40078a3a8177291c2068001037e06c45299057147d021603d84b2802329440428a3b07ea01ec525803b007e001c4f080012066295c05d8a5307f610045278a4d19c637b4008858f1a8228fa05dc07b0163358c525408580120004058407b80120004042808300f602c60968fd3026502160428a4f0162294400480011faa28fc05b8a3b037a294c2078a10816f053c09640b1808629040428a4f010e00fc154800713c209540e38009000201ec099812d063e04d478940878a2a00c452b407b807e010c52080070175010e0ff8043012a00e40594043807200fc00389e10002021c5278ce3149a01ec5258259008501ee0438a4f07662952021c087149e00e400083c10086294c207828d014a290c0188a570ab600c452a857104be1cda021c087149e00fc004800114aa00c45288a57008601ec0d981bd147e28ec0a7812a80870ab41c683ff00aa071c00389e1005a00240008ced0d0202c436283ab1476010c62d40b18a26385a043ca551cca292c042c007023d00fe5228a55007e0214520852f1c39021600389e104ae021c5278a45007e00ec042800713c2000405b8a4319d2191c67980c70162293402e80a505820afc52b8a4707fa070a058c0b7148629140428ce90c8e33cc06380b1010e293c01f803b14aa001c4f0800107820fdc0e18a47057e029439a85210a4e15d452b855b0e6d031e0fe80b1148a00fc05184130836293452b8d1f018d02de0438a4f148a295400389e1016b3b0481a40b1816e2912043ca4514aa099c0008a55007e10340438a41007634d452181fd0b7200c452b808505ee0bc415f8293148e02c43238cf3018e09cc5268a3d1bda295c78390070a4902c600380d313c1021e13082bd0a5e395201fca55007e16e40438a4104c2349a043ca55007e16e405a8a4b000e27840438a4d01620edc52440b187ce10ea043c03f14aa16e405a800713c2021c0588a3f087a138c528408780aa00fc0188a57056e292c2038a550b7202d4042800713c2002400080b9087a294482084e314a628fc0d986dd010e0c7c62d403f9496001c01f40d384ae33a2066c2bb1cf902e60038154816b02dc05180b514a902de1338a54810b29541338084816b16dc17b408594aa02d452b8085148214545258513076102d62d782c105ed02162898e1c801f04d4095400b84160922003ca5504d2021452b8209085228fc0668a3b027a35345278429147e408c52680cd14760024003846714a6002c0288a3d03521d5a005cc7718aa29146de80cd147600bc2148a3f035e353452780b507f21a3c31d800708ce294c0428a572046293420b80011f16133c2654007885228fc0668a3b1a9a293c05a8c55148a36f41fc81af0542001c7538cdf001e0c7c1d5804b0a26023c1268120800f31545228dbd019a28ec6a68a4f07f210a451f81af016a0a84528808514ae408c526841700a6001c0058a4302360eac163856919ba144c2cc863f0172013452984d11f15021662a8a4501a629445258d4d149e02dc520900b0109034e6a68a4f07fa31545228dbd016a10a451f80cd147606bc017813d1ac6294c26880d30c8618ec300868f10aa014c003825314860464520831f1a7d034e0e381e0819b29440a88c76816f10a451f9023149a00d4004903a810b292c8298429147e0ab41fc8033016a098c42a8601009a054451d81af0e5a187a03dc1bd037e413a018c08514aa00c4044808b00f6290c10080b38012008203dc085148a108452a80311a26) (ReplayFast.packedGroup 6 0x2a422a2c3b515bd0ae66118b89153e055c3138ae883bb0ab4040803504ba012c04786a3009a02240ff824709c60a4c29185e7063e31540628d2303ba0ae4205854485730974025808903fe00d404786a3009a091c27185230bce0ca429280c90122348c0ab88c9063a143c1f983d50ada160c70a41dd855a0ae453f8b63179a189c0ab8acc810309740268293010231542dc82b9055a07746f581511799077612e804b011e1a8c01a804d011207fc12384e30a46179c09a8c55018a348c58f8b1715e629640ab816d155630bc014819508ea133c0ee45b984ba013462a85b9164605445f245b984ba01341498081018a348c15585b9026a05440ab8b0314ce2adc0148ea28b732d2c6f58bfa8b6f31542d78b15054e2c8a2d7cc5505720acc1568b0d1bd62ea22cfc59f17b60acc5d6459f854e0ab45de45818b0205b22ccc1af03762dc2028c0510bf9162e02e840a8b0b300c1f28a968b03016461c8525024115e642b84b710a515ae0498dc9070515a660685a317b1159661784628a8b2a145b4862715a9150647a895b069621ca29dc40b02bd14c62f38303067514be2ed8ef08a4b174c28fc44d0041146e47d8979069621e228ac7ef10160d2c41c40d78052035a1efc22909ee356a0d6c3df035a297c1f28b428a1b189c56844e383fe3b2c666822889b30d2c48040478292036c023812c89a7065430944d189f213161c581da897b116c62e44b3805a105c6cf40d1808a07c406844978fb20d4c460448981220234265427f8a0209fc2b7443d85020a8a21ac44d01d910a602d84d28837140478f44198906368a123c04b011e091a206c325165d102e01a8efc88130004565829515a9101664b8ca106fd10067ac84a9094e21121ffc8a511523044453419387a6064a104c44904110fde1bf8f331d71064e25f849281ef00a4056829501af035c0c980f687eb174c18e80e100410f5e1818ca10ba6116c1d0405380a6013c53d43cb8b96173c29f43c999de0fba1e3c06f1e390ece2bb832e875f1f3c45b43ab94d61c9a13dc27b0ae10e3641c849f12cd0e2e2c98d9286ef0ddc40f4387842200821bbc375101502a60548ad886e3128440343639e6e37121aec7ff0f620d4c41c435b93aa3dc44eb433f99c224f20ecc1d912d90cd64d5897886673aec5f084e886630dd4683432f8bc23da216cc0ad05b10c9e00f883c8033140c00c42ef853e3afa16fc14918e50b0e102850c833f052469d40bf833e02fa0c5c1c903150af674790028577105480742b7861e407215ac5e119150ac63cb878e855f0c347d342a598c631041f742a19c6e259a0f0c1af027a0782146c3e9073d0a2e2468c6084ef172472e40b9946202e45ff41d98fae076441a42758aee3ef2139c4491efd09ae2be81d08187110476980c284c704240b242619c7a17aa12ac4731929093e63183ec849b0ec460942378bce3bfa05cc0b9181908d62838669038d08ce4608901068e2612118c23113ba15fc4ef42318af615f44ed420b87a23b6c104c44d0221081e2768ee1189231a2101c57b0d2e380a0edc5730ada0b1c2ce41d18cca16920e3c2ff0631002e19d833d0592002a0e1c1cb0709070635786671dd2141a0dfc0170b9a36da0dcc27106c506de29b8572836b0b340e981a5083a0e0c0bd84cc836711241e88edb08c5004627c80171c96080414f80108363179470d851a835b0f7c59a41ab99ee380a0d0c57b1fe1060e2028467075505be044809303ed05ae1388fda82ab0ea47b08caa8277042c23081338896355a098c55f0ce60d7a095c61d20420da2094c3031f05048606e8184817f02fc039411f89821f8208dc501002d03a600f822681cf386472d8c4d1ce1038e093830b1dbd034e2c38b30819f162c6b540c7818e2bfc09f8a08818f051409e89fa818717242e8833a81770ea428e40b994620eec5164031807200c205bc9f9140d02d622485d708c602ce1c7882e816315e42d240438616010a043c27106010216231838f0a15020e07d8de880ff11f4230407b8482056a021cda907023a147ec404183a6132a016c2810ae5009e0108501050e005e1e88572802333bc04780c319060a2a007c85b095212944dc400d87da0fc40618cee8013173c2e38338800f1f041ba87c6800b16542ce84170ae5000e1f480748003000c002800100120ad41578a471486001c51e81a91c15001e0088a3b064a00041578a43001e0aa4522800d000e27840028a3f0276029c379802714923b0452a400d800e27840438202800b003c689800713c2032c522823100020ab452b82a91482003c048853b098d00060088a3b001e029c00389e10002020c00280171a2500160008007005a003c0688005149a00342594005802228ec003840308020012016c0010106004451d800f014e001c4f080cf149e005e825800d14960fec1fe8a5314ae14ec312400d802228ec007800707f2101c2028a4f1a26001652b801714a500060008003810e2902000c00713c2004451d813f017200040208003001e004451d81af147e344c0de8a530d2a02c2001c00d148a02e40088a3b001e029c048800713c200b46768cb51d32192400282330752000a020c0111476003c053800713c2014c028807f148628f4752860a801b004451d800f014e001c4f080cb147e06bc61e4001802228ec00780a70122))))) (q (q (q (ReplayFast.packedGroup 6 0x3f22017c08f0d46179c0008533018a14ec015c32d0a4a416a000c08104ba012c04786a3006a013404481ff048e138c29180c9014e31540628d23006600bc02880550002055c54a8bd916fe305402781af0ad20ff466a8293052a07745dd400180aa0144019825d1a4607fc123804d18aa012c04786a3006a02242718523010204d418f80c9014e03140158a73152e2a0c00081af1abe168c06a81370d0618bc029860103ba0a4c16e402b80aa0144019808104ba012c04786a3006a013404481ff048e138c29185e7026a0c7c05380c5009e00ac5608b8301aa0ff434181bb037a2dbc0b68b80805701540288033005e097469181ff048e013462a804b011e1a8c2f380350112138c29180af010204d418f80a7035e01945728adb15a20ff41f2802b0c360a4c14a81dd158d01960d7804f01aa183434183fd0b090156028803304ba012c04786a3006a013404481ff048e138c291831f019231540628d2317ae2a4c6068b7d02ae2b843138293052a07745dc405184ba012c04786a3006a013404481ff048e138c69180c5014e032418f85e70a460204057803300ca102c289813501ee2a3453a8a9f00020e240d7840701aa04dc0288683023218c45368055099e1a1c54c81830b2e2a7207bc25d0096023c3518035009a02240ff824709c6031405380c9063e179c2918081015e00cc032840b026a013c07b8ac3171203542038683037a16640b68b8681ef013c12e804d026a07fc123831f009603240538c55035e03dc5ef8ad3080e2aa207bc04f022a097402680c502be07fc123831f0096032405380891a4600d407b840705720a4c14a81dd178503de0d7802f0d1e18ec0f084cf0aca11d2057c1ff0a1e0f5c1144065876a05440ff825d1a46091c02680c518aa012c053808f0d460204019806507f204d418f8091011a2a3c5488a71015e055c2d18f9101ee1eb439c835119421d220a8c1ff04ba091c02680c50096029c04786a3010200cc1fc80350112138c29185e7026a0c7c048808d009e0ed40a8815701ee2afc06a8683037606f45b68b7902db0ca429288c681ef0fe401781af19be1a3c34184670c76035407b8adc82a30fe40178135063e2ddc0d78cdf0d1e119c31d8c0701ef132c26781e0815f00cc08a808104ba012c04786a3006a013404481ff048e138c29185e7026a0c7c05380c5045223241818ca50a62055c2c08b7716ae06bc028406580ca055c1da8bd480cb04d418f8065076a2a02032c3f9009e0ed45b28acf035e2aa2019c081006a0974025808f0d46013404481ff048e138c0648c55015e03dc0198b1d163e055c464850f076a2c62019c03504ba012c04786a3009a02240ff824709c6020405780f7019205440ab88c90a1e00cc5a283b5167500ce01a825d0096023c351804d011207fc12384e3010202bc0a881571192143c07b80330a46179c09a80c9014e02440628d23080e091457d8a611562013c0ca861316520ca40b68525185e11d426783f300ca0f540d64245815e101c12e804b011e1a8c01a804d011207fc12384e3010205440ab88c90a1e03dc0198135014e031469185a3048a0ed452d804f15ee296c59284d31559091601a825d0096023c351804d011207fc12384e302ae23242878f91010202bc07b85230bce03240488d23065205b42928c2f07e60f540d6898f0936266a0a8c0f704ba012c04786a30a4607fc12385e70112031429d804c81ef00cc12e804b011e1a8c29181ff048e179c02681350192029c048808d011231540628d23006a37ac0a48151065a2324292850f1f22133427480f705560ab41538a9b048a2a92156c4e915da091457342ab89d22e141228b8e854f013c0198195054e30a45fd8c2307f6184a153c4e90066101c122861317e909162d1896f076a383207bcbe516d22a145ee8bcd15aa0ff402784d2815f315412e804d015e2c6c0a88bd8815f0974025808f0d4600d4026808903fe091c27185230bce04d469180af05261d640ee8315060632942928245029205447758ae3152a2eec07b8b58848b297414a8b0e815f020412e804b0192029c062804d1a4602bc59f8b4115f2297459e81570b462abc39986630c2902be12e804d026a03146918deb029205445718a9517e22dfc0ca824481030974025808f0d4600d4026808903fe091c2718523063e31540628d230102167c0ee8293054e02bc6f5815117e20aac5ec42a7854e0ab454b8c151706189c0ab8ae4854f2f645b38a8302ae1432057cb41055a2c6a040c25d0096023c3518035009a02240ff824709c6148c04080af054e077601a81ff04ba091c025808f0d46179c0448759060614940268ca5011a1ca40ee85d318620daa153cc5504ba01342d785b702a20a9a057c03503fe0974025808f0d460134044824709c6148c2f380810eb20c0c2928ca51ffe143c09a80c9014e023462a80c51a460454298816d186207742a282b3055a2d3c53c8baf16c22eac0c88d21015d1516153815719410a9e5f282a71791077612e804b03fe091c7ff808f0d46179c5e98c870b1636ba040c03504ba012c04786a3009a02240ff824709c60c7c06480c51a460a4c04081dd057215145c781571192143c1da8b7a8a8b0974691804d018a012c06481ff048e0c7c14982b9011e1a8c29185e7011200d477e831f1192143c2a28627076a) (q (ReplayFast.packedGroup 6 0x15c2317c4491db514f63cc853c8c5b08a4203462b829e0cf2313c37906f60292310c33d0c3f0c0c09680db0639186e114861a8c3b13fc30e44cb8996073424a461d8b9a186e23384608c33138c24741e9828632820b1c1e902c5185e1e08da28c2b0abc0104613889231921b8c4a906e1098e0f682628c230414010460f8bce08fc0ae81288c1b12dc2238339067a0dcc08a869e82bb0c3c0ae443582f210d2305c10300411826081851e8c03128c250898a8bfb37744ba45fb904612a442c4247848e32822f6c42f0b730e8474545b78dbe30cc37086c103423d146ee45af81ba04422d6c3051b6a05dc11245a382f60c1401b819503a63ae209dc4730275062e086818a8b3f01bc0d2436186ea30cc3378c9b095e0d840b38ebc8b33042c720418b8a6e11820afc1ed0346062c0af458b8b22164c052458588fa37322c1c10b19411216223848508d90b9e17082e70149160610b83f48ad3023c62b416d82da069a2b2c39f08c9156e51a813f1691151603781a702ee2ae42a1c217004114ee1e88b4c80f709a403d4537821a1b5a299c5cd08d114962e68ed4805f072c7964025804a00ba28fc0250ac910a601284288a1b009429244e3804a147a20dc0250835134e0128c9c826700940994387804a0e1a233c0251e3d0fde01283f68277009409d440d804a3ada094c0250251033e01280ce881700947a04407804a409a1fec0251e710fee0128f3487f3009481843f5804a33321f2c02511190f7e0128e56833300940cc43d7804a3c6a1cec025182d0e26012902886fb0094792432d804a404a194c0250d390b760128fc88573009479942b3804a3f42156c0251c9d0aae0128df8854f00946d04285804a366212ec02518bd091e0128c50848b009461f40a5804a0292114c025185d08960de8d9e830f061c24941fb8bee0102029c0251b6e05fc6d683d11c72320c2198053019e0a142b841b7804a36dc0c083d106ce06da0fcc2811ec600b2013c025004d07de1d08c8283c307841b38db683c7107426541e187a2005c2b884fd1ad1077e6d68e9b0b9a077a06cc02502f603646d441df87a2005c6e784928043009401041dd804a0e7c6db8181004d06f60128536837703f40d7c0251aad065601286a91b5209f428f416d9df206a20a1c025203104de1218fa481ef17ac6fe83e2813b036c096409b89ea3b6204cc5a91bfa17aa045c9fd028a2c0203ec13f027a282a03cc4ed1e9100ee0f1807903bd00e613886cc806f0c14434403589da0ea42828de518d100963c680250e863c4401b8039066e0dcc07b8789166e3bb47ad8780804b03dc012872b02da00d43a6834b0f1900d64d78554804b03dc04d8099011600e401b8035044208743be82f504da00943838137007602dc0f9810d0eda33641cb8b39027e28a201dc1370442009438380f7011608743be809d007600d47a78143032a0e5c3b6810d0e2e33bc0d781bb027e280c1da807d1ced06ee01d8037006a27ac1db8af8835f00dc01a8145027a065c4f14195806e00d463389f3030704f45004143844204dc7a780250e0e060c10e80990cba3e7a09bc0250e0e00dc01a81431d061394743402581ee1e24110877d043a1cf404d8037006a04dc64b815b1fca1d6c5cb8195035e1de40fd84270946378401287690b9e12641388775002e1e120d7c4730ee21e343b681ad8bb6327a0cac09d0116350209bc10b020e04da0c1c77d01ee1e2404e808b007600dc01a876908760e7c1ca8425144e079a0b6c0f70136022c01c80350e560bdc50d415186460c845854119881a2e7207bc78d0136026401d8037006a04643c080f70e9a3c441a687430e0e05443ad837d06ea05b459789f1164e28e42d683b9165105b63c681190f0203dc78887430e9a0d3438381510132026c1be803b00722bbc1d4877082a30c146498de1026f1db4254871681ef03dc74041198136026401c803702321d3419b8f5b0705046607b878d007600e42ee834b0e5615342a18e7309fa1df4778878481ef172c04c808b006e00d42fb8b0701ee1c1c0fc847d016d03de04c808b006e00d46f081f71446058a075ce8d0b9a36b206cc5d10a3e0356143836e815f0a046da836d0b9e0c2c0e986ef1b3d029e1188bfc8103042c64885d108c1019e12f8f2280cb0e5463e405597261e445174053885a10cc3cd405187363a7a027c3a9183500ce5fe8bf30ab62ec2017c0df08b63272014cdd32001000612e804b01220eb40ff825d048e012c04786a30bce022401a80010a6600a418183f48057302460983b5184100a601a81ff04ba091c0258089011e1a8c000853318aa032429483df0dda179c1128d2300520c2c21e8525073a3bcc1f7402983fe0974025808f0d46000429483df006a091c04485e70a6600ac01782250526012c053808d011e03146918033160229dc014804f00ce184466e8d8907062dd2027c3dd0eb900ce02680c501de057c1128293009a04d402580a71a460c7c01984cf08e900ce01980d51a1d00ce53281950c1e1cca017c1ff04ba012c04786a3000214a401a8247009a02242f3853300560c7c05380c5006600bc0ab8475099e2b1455a80d91a1d00be01a81ff04ba091c026804b011200ba019c1ff04ba012c04786a3000214a412380890bce14cc01980350042174c20580eb157500ce0258089006a) (ReplayFast.packedGroup 6 0x12a44a245378a6e13fc36b85448d0b37240304537841a1a1227fc0b306c61b24059854502161c7c36480b30a8a042c351853713ca0e3c27f471f8dc637047c446c787361b1c23146c981660d1c47084a50ffd1a060388cc319962d4a242c36f14560482059c5450d0202cc083831d1c460cb2059c3470696151434081ed0bba0d0c3a2871f01661a1435d86c90bee17ac37386b7090a13dc2a58511042a199407d849b1c6e05e427188d71d221252059ce751ea6042423980b308c91c7e2ee834b19c2045c34286bb094e1b22375c1ed1bd21b1623985648d7707b408484730e251a062ee868106961b142f586e10d5e1aec25086c99ea6088443846c58a8a250c4a888e110ee110c083831d00fe088417d896b12d213d478246bb894238ac4a2468186961a043bd88e10df621da340c3470a8a17742f586e10d760fdc1a187450d020e6c33985608d771abc2a281090d8a1b241c78e030efe1aea364c7a5093238da362ce291b8e0e3c70186bb8d0a1a1e196831c8c3f0fdc34345458c3e1f0430f854506aa219a30fc5450c3d0fde38e8388805f05dc01783f68d4720c4252896887af0f5c7944687821a361230fc34b1cd916de44b894b128e05ac48c43538f760d4c44945ad884e267a2a2cfc70bd61b8435788e700fe151447e82211bce23ea2a2c6af0d9208846f3868681cb039418e4537905612944a844ff9b8e1b8a242c8b5117a026c460440b9036204404d881887fb13b47bc43fb9b9216b21ecc10d0a89098e2398262832b0f840ca411388b6044a09bc4ff026d009e714802686c33f3c1fe43319f9e102a172cfcf07f5026e2f2809a847b152c351420d8bba3bc2099c96d0942252208bc395105d01fe10e807e816b3b9c2a34087851e0f6203fc22100fe121409d407f80fe0ad408b85f7022e153403f837f010e175c1b1810708ea17ac5758bf90dc22bf4357850b1de2114c4a44087822e01fc08580871c521c743d0871f09321c82043c5d70bd61b8435786fb010e1cdc0998084810f175c2f586df010e1b8c1b080b51241021e57e808680ff01fc2fb811680ff01fc10682830dd5083603f81170a9a11e42eb837f0bd62fe43708afd0d5e3bdc2508e5312d901fe08b854d00fe0834172823c80ff045c2a6837f00fe07d4371844908fa2fe45c68461000e04f467c8b48822f045c2428330822f045c39a85eb0dc21abc4bb8e2b13010cc609d81170d7501fe086853700fd045e08b8331090b179c11f8303067212142b5c0950ad512162f3823f02ba06ba198c11702770c0c2f3823f06720cf40e7861e822f045c09d82b59b9206ea09dc753056a12141bf810b027611cc02c80570e3a1d9455e89e90e490ad62eb85eb0dbe30cc1984117822e175c2f585b7056a1ce22dbc8ff0b6e23ea15ac5d70e7e17ac36f869b18661b843608ed10b6e0dcc4a987d31b360ad413786c512bd1d3618e85fd8426184208bc1170ea612162eb874d0bf9045e3a988ff0bae24842f586df0d361b843388d0306c2255c08b848512c50cc647f896d12ae0cc449047538bae3b447788afc8e9b327c4a447399c66175c34380190b6e1ce22fece330dbe30cc2eb85fc8e931d24254849b10251d26485849f101d1b5e08586d701811d0e418849f12bd1cfe1a687d68e7b12a44154739906a1cce25489488bfb2bf42fe472b87ea007c0d741bb8376325a26cc4d910fd18ee395873f0c751a5634a87328e6f245c25288168e6b176c2ee89108e67263c255884e8397072c377472d9a92366c0b98c01014907260e4819d02b505fe0bf872d09261744742472d82fe125236ac997131612744d846cba01225a2319c6d50c6518c62ec86ca8c031804318899e8c6718cc425472b8e7e213238bc6d3068e2002383c8fd068e22f2382c1811fed1bce3798909094e243237dc2130dd91bce25184a112091bb6196814306391b4e36984a509562422375c6e5069a1ec425487ca8dcb202c36ec4a911e51a3e347890d094a203a36dc4a509461fc236ac4a9094e20fa106c305038708340e18c7a8da7203425188148bf7208c2fd89b68d271a4c4c688888d97176c2ee890e8d930d343ea42ad82ee0f940d3836f034603b403484e51a1a0ab2363c44b04891b167b78db3095e185a35dc901069a1f62351c4f70f511a86255849f120d1a7619686110639021e44d897512d2254c48e8d071a22021a34bc5d70be11a5625484a710851a4e25484a10fed1a461a387fe8d1f12a47b2417d89c605f424a4687869a1f4a342c347117508f6047823d1fad1a0e24d895e8a7f103429f46819172128c458467f83fe092233dc0bd0351037e06f81108cf30f7c0d4467789ee3eca1b8c371100612944674673889619922b0c2551efd06e613881b91cb21582247ce05091d19a67b884fb0e09199610a80208cc708a432d44fb895e35ca089c0e1022505260a4827680a315bc1bc80048017144402885c70b9e173400580db025a027c0e784fa8cc313dc316465d9e1222ca32dc4670181008e05b87e3154228cc5a3802316b51956328833683232a845ad81911715194670f900d0add13ee27d82490011193e093837b066d19361aa87ee8c9703f412246438736014428884fb08cd1906219842d014918f635d87d48c77129c420463789120f2231acd09066d18ce255898a8c63129c4db420f841e))) (q (q (ReplayFast.packedGroup 6 0x124044874d002a0124044832c802b01c41828c970ee2087400a813900ee044406e8c7b1d720dac74281c509d202dc2fb8d9103be0d5a09cc07708f5031e0828dc9004101de0388c971b9217f2038c077012602240f98a8900e202dc384407180ee025c00d837f012602240f9813f02220eb422e8a8900ba015c038813907e210ea03bc68704421e041d08015018e139c0638781027a005408884db1ca201da063c0c701721a843c080150bee1544290852b01bd031e3c0847a80ef0dfc063807706ad031e3a48375104101c62fb801583ea01c40448dc90ad6012409f80151512025c04981f50992050403b80c7157a1d843b141418e221264387413f9512015c02c8141000e063c37f40718f0201c4059800e827b0c6c2a24071843a01c203bc077028a04f44f8407795ea04fc4ff40718f02060c23f8077065a0c7408880e101ba36dc2a28221074207d426181d71d7202340388049016e1f8c0c887b083af11fc08880dd03ea1a546a581e6830708843c083a1065a0c7423b811101ba060c75c808d0142075c21141838f0201dc196831d0a8a044407080dd1b6e15640fa86530d2904e61bf83b70306001a03bc22104261e041d08139025e0cb4010831d01ba11fc03b81f503ce3ae404680a11c1e108e024868483cf0dfc21181e7188a02dc0038b730f61108e2a68e5b1c32161c81b41e78846079c05b825f0ef1108e62a82691c0200aa09cc1f504421e0403b83a1086e04bc09c811101ba0c6c23f8559084613f406f865303ce14ac05c46538426094402482690002023c0468c190ca63ae4144413988fe325c2028139000e197a09cc31d0b96174464b814100923154000808f0116374409c8894884710dc2a88c21171a2d2409e8422825f31b4097478184261a723bed01b0ad91de604587c08ca711f4329469586fe11f405b80070d291dd604f808d05e91dc66ed8d2b06d51a5626187e317ed197e21b847f08462fd2324c161004118ce1448004881318cc34a8c110c750d5e3d984a909361ed209cc4090272298c58f829516250b6616c8bc70cbe19243358cb706ae2e8c000875c84d7177c135476d9c121baa20ac4150ae11d6611480de8ca72e8c5e38b4916ba194c5fc4535842e1bb20f3c3a10d41060e0f3818287770c0c06f85450a690ee61668d7c876f0ee43ac83b707762fba1dccbeb143a0ee45f4476987760ee45e846318e3a18c43d247658fc6309a3aeca35028a156c3858b8c8d43302461083bb146905c660481710d4228d23acca1f076a28823a7cb8d027a2d223a5c05d0d39108e21187eb084a1f720c1ca05030604f44fb89f48e7f117c3ca82288847108c21387de8e7b0174395457598c63ec42ba4005800a15ba293cc630a4e36ba379c2c705111bae2b7857100ba06f236ec29f06dd022e045832506422caa045cb09173501f603e808a8d7f175c64f46bb981228d40b883bb18963082350c3bb1882308216ccaa3178e0b645f1468f946a02a45514685875a02e2310c3030bce1882014c0291c551a0e50a83b5142d079e09f868303cd060e0c181e68d070eec1db8b3c8cfb272c25b89d283a315ec0e8463188ba1a1a2ecc27111411586254849b10ad151662c831c8a6b14d419e438189c60e0225dc6851266127c41344b98972201424d8802897312a424f88cc895b1fd424d87f2881720a424f8940878b1cf449f42d78d5e1b047018f3120010b4e3418944859f04243754245910612ac3fb420d895a19f41e241178bb2176c4aa40b3816623fc05982cf048a045c318820d095214542f5807f0dce1adc205420d841a1bca122c2cf041a0914059822100c61b7428a4117859e091408b854503da041c11081a3035237bc35f42cf841a091408b80b3068623d47a985db093617ac37086df0bee19c43608c33043e1d2c3a788ab1202225447b8f6f1bba15ec6ff84af097612e416982d70372363a106c245022e02cc2a286bb041a0fe42cc82ce841b151408b82450d7611cc059820d101612ac19f42cf8d42203424e8812822f02cc2a28117048a158434782cf020e378455c832c8ac30fe41cd879511c20d0c10a84a5045215844054739894223e2379c0b311e509160598e350d5e38ac47d41178166045c37986d30d8e13fc193824511c2128c67046318bb6150403f86308d8f3f0448a4117816623c447d8fc7022d0fe63ca810b0d8d02ce05983f90e72088443e43f9816625d439c854507f21cfc3ac88348eb70dd474b47598bba1d64399473f816615142ee873f0e7200640f681071242068c0b385eb0dc219c46814759821611cc232838f18f90fe6059896d187602cc2a287390f0e0fe23abc057011202547d54753895e1fa239fc0b30e72087443e47398166345a39bc39b0432147a390c4a90e411cd602d80571f7e0a8a392c34b10dd1a16255849d10591a0634089310946250a340c4a1094e24d2339c0630bf100be1f2802f004113fe7148792841b3b0c38f86bb0736112423286811e3902ce05984ff041a19cc342834b0e4a145425488708e4b083411086728e43126c41646858a8a11cc2cc810b04461184232844b07361a141224673816619cc1a38f5309521ffa339c6730be91c7e3ca821904523b0a339c545016613fc10684730ce60d1c67084ab0ffd19ce3ca85378ce63b0a106c0b30a6e0834364c8310d47) (ReplayFast.packedGroup 6 0x84c169810500ea17dc324407585a6084c0c88033011617dc085821d004607d423e807509863b8c5c586111466051438a4191800e075c1694033804600cc169819103e60c6c4a681110412394476d84af0782083c2548f7d10bd064610981911c521a720c8c023071900ce045802305a6096c10580fd00660642105c20b03e5096e00381d78216041415a408b84b611dc045413f9e1a35fc0d2408b85b6001c10e825b1566328407782211992329401183a5027e11ec5db83ab0116075c35a869908aa110c05342db84b6001c652833d19410a2621285ac84b7008c12d840084cb26b41d489be84b7102425d413b847208ec319408b8116276205cc93d00ff129c4a64023843a088409d80230a9a01fc00385e7047e29a2011c13b0bee001c05c8cc9063e094412d81f508fa099402c801b00ae02240498e29009204b401142658bfa328212dc0070b0602e609d85f701721b2c0fec5d70bd61b843578e2b026504f62758da48173084c1328c97018e04ec09e82650bee325c12d8007060611e405c82890eba00040fe837b013a34143a74289992e11dc71785af01c236dc1ab40b99b920c0c12f826903fa0dec1bc864107420ec405c426584b6084c003859d027a096c09d8007060611ec2fb8ca1072607d410585af0a8a130c13281f5063e094412f8269066e008c4748cee84cb1d3c3b241fd8c6a0daa09ec1fd000e33246508105027a12ea0fec1fd04ca04ea0fec47703f909962fb883a83fb04ec10983a305b6096c2ac85a104a2099423d828904da3f5c05e808f03f90a2612d813b000e0b6c10982d305120cf608082b5881606ba144c3030a8a0cdc19e8c890b8e3a82132c26704ca0ad20fec28903f90b6e16d800704b6084c2cecca1020a166e205802085b7000412f825b074a0ad623d86ba84b7001c09d82b50426096c65080fd0e7a00843be856b00110b66067856e84b7084c18f8251062a096c12f8729194203f439e80210efa015c2b5879902960b620fecba315462f1c5f180ad03fa0a5416d45878b8e0572011c4c30045159e1d08122876f0edc7af445b8dd6016c010440b812615ac7af812d0f310b4e65080068277001c181813b05a6179c11f807f09fa160c77242d3800e04ec109840b1992328408285d70bd61b84357874309760b4c010440b82761026714878085a70b4c091838f1ae90b4e391849f0f450a3e28386b30dce045c2f5413b800e1024652813b000e1024147840b0ace116c1694567842638c40f4428f8812001c1098ca1020232942b385c9051e07a22b3c303035e14ae049856b1f85116e2eb85eb1de21b843578de7139e126c4de440b8816273436a440b9366126c25389988813001c181845b081208fc2a28f568813116c00383030816325c717821301c203741b58f9506e61024290cdb703cd102e0f385d70bd61b84360852b0a42102c25488328a4317ac29086c88a5717ac36486e10d5e14ac31d83d10426141c2b0c4eb030514ae2f585219bc61b82273cc1f0161116e15a845a8793076c19684110791132620e81da88b7001c181845b0bce08fc7778f5700fe15ac47481cf09fa162c1c1854701460eb222dc6c908b612a423fc9cd128d116e4e68832881716dc4a443c78b4a0b5e21082d6876f1734147434d9236128448c416784de059c0df420f937e12a442e416f8792023c196820e82db12bc2bb80ea82730da45158384825f129c49e40a79326129c4d6409188c2172480240338a0200ca045c92f04e2229203dcd650c6d01d66658c45009201d41f7808d0122122422d8ddf0c7101d66658c4507e500ce0de816f00b61baa003c3b70bee001a00ac07502d9001e00384770029001e01980070b2a02cc1bf8fef0442029a003c01500f60c7408682211bc200cc37d8e31000e154409740079fde3bdc00384a7069a23c203dc0150b9e3d7c37d407580ea02346564033802a11dc00a837f00f608746f0831d021a022c37d805b00ae022404a80331c620bd41e38fef02721d021e3c05700b60dfc1e381390e020d3439d43c7957a3bdc253875e825f0dfc23d8bf88117005403d831d021a08741108de1025e0dfc12f847b01161d4437d407b80f6005437d8d6d0067025c04a80b30b3600ca03dc5d1002a0edc2a5807b0df6022404a80970e3a0a3c02483ad08f60e8405c843b1c620f1c059859b081501ee08381ed00f511de6e486fa8847028c78c403380ba016c1bf87ab1fde00ca205c05b06fe1eac3a087670f5e3fbc5d943b7872600521d5c9c10bb2249a1c9c6fb02d305a47e6432d811e02442ce416f8b2a06f42b380950ed9020616082f4805702e4134802a802b005415a821d0101050611885950aa22ff2053c551014d04fe0a0816f1375020600a813f01020cb436b839286ef0ddc2548ef6872702cc18d432d8dae38c4395431b8e561e74254872683e715844da849f10a1079e390840a810300540f380811ea9079e09f801508e63d520ebcde71c06276a09fc5f9042604fc00a871b07e906467af872a830715cc379856c82df0e4c1cb89a282830e541cb8990827f0dfc00a810b063a0c2409f8fef035e05bc1d5413f802a042c18e85cf042602cc2fc874b0ef904f671481ae82732ec45e78295151501de7af80cf0dd501c64ea84b5138d005600a80491a960324038822107420fcc7aa4071802a)) (q (ReplayFast.packedGroup 6 0x71e18185e70a8a38bc7ab80e10a46174a09fc69306a20dc2068c5e71eae0ce42a381271a5101e609f8079000e1afc32e4079838e17dc003813f01a2071c03c8e330dce180c37082b10a06154424b85e7047e0f1c1e482210b261644153858a838f04fc0688007056218840e38203894219720e3c47d01ef08441be4079827e001c3e48007027e0e5407b854d00f218f207bc007027e0e542818551092e179c11f84250bae080c07b85fd079104fe35980d10a06097c36585ed0a061acc068825f0ace1b2c0f68de901f603bc03785510bce08fc719813f0dc201b43578667000e08441338e2b07ae390c45f8329038e09e449046cb84be17e42da85b8827f027c3278127027e0cda12fc06f059e04243d38de903ca0b6c1748e430422097c1c38199024a369c19b46b381a2140c35982cf0d7738cc37086af0a160e5c1ca89308d671acc2a685f88d67140c2a885f70d0203442818551000e1cd42fb81090d66097c08b8ef10d2338cc34886de8d6716ac13f828f873e147a068c00701a20a3c2a6823f0d43125c2b48e330dc21b9c30183c70d420f221e3c57b078d1a862f3835d09fa088477285770ba230d42578dad0e8e127c3e7456986ba12ac3e4428f800e034431e84ed051d034628185690d423d542b3858680db08842c9859106520294173806d01a11a8628185510bee0d8c2b4c5690bce153411f858700b601740498095012e3e346b78383075a00242a3469d81460b3476a465b847e342c702830d0cb51a5622486148b0f08fc2f3815d070d15a628185510bee045c2f586df0d36161c281855104be3bc42b486908b0f38a43b9878319461dda2b4c26904be15a42d585868d231a6c619811712da255c4bd8d07096a0ea41b98ffd08e1161e11285871b3d15a6108838708ce04940ad83370ad235fa347c96f0942252a343c1170bd61b8435786870942379c4b546878dc21abc342cde7128d18c623f84a70c611a0e00f830d04722cca33cc1bd1d1919860378ead1bd104f61f6813d0981162e7108de902060e1a2b6c22b04023552260c3ef0ada15cc035842882eb05d4260858a8c93080411544c587a212fc26083ef00d6029426286098b9a06f40bc8db68a3306f41078d5903651326264856c82b30844304838682af055c0ac8de8836f36e42e681b682e33a540b88ce70d1d13ae46b84d885af15ec6ee81d105ae1bd225cc17701f6068a109c3cf08220fb2107c56f050e00820f1c56f0ada300410941b787a23a3474d817f03c505d61e88e8d02ea162c0ed417587a205d424941b38c920f920d7c3d11db9009e01381af000e14540d9834b093e21d20d9c0270cf106be0138e37035e0d1c24f87fe835f009c3308e36811712e41a8808a804f06bc28181b3016606dc27584491b6e060401341b7816617d46e4820f036e046c11344eb800e3d4c71986e109521a44341437784a614620d9c1af01660f441bb81b31b460e3c2578e33186a1b842bb86af1d1a13ac28241cf839e08ca1bbc0b3035e0ddc0b646838d5e12a43fe850b08a7114c0e0416d996205b4378467991ee198624f880a8cbf11240ee8dc688ef0a046ce847706d909ee2d8827b0c81194e140813880a707740294649850e0b92201c44903ba320a106c403041918ee3208db08ac311241e881b3124a0e3c00f85610a0906de1e8802d03f217340db41af8c9218ec00381ae8c93192431d80070c9b1c9447846498c76001c5d086d7094e0ad231dc63719c118e62108cae8c6f175c032463590f20d543e946339fbe21ba318c9cd127118863e888b88c3f19343d8461989fa101a307c8b5068e23d2303cfb9076a31a22fec577044117662c5856e82ab15f40aa45b7819210ea2d6c0070099168e1cd873e80170e6c005406780ce155a2cecab90cf1166e6e485a28a4b022430c41c9833607220bec09302f913661f0802083c307840ef44d181461342256cf4312790cce06e833288ef016415c41558bb6055222ec57d07c5102e4638ece881338a422482af0cc10f2678188be81db0c2c0bb80fb024a30dc07643ab90f60d4445e43a38e8a0d44397439391a223021c6c35111250dee2fb8554855b0ae41be8229004211741564357850e066219ec1771311061e1e88e8d005a076c20e80a1030d02a630380a886370f441e48e8c85b7351c0d442d39a8a02ca15ac871069623ca0a1c2170285005600a8988837706ec44042618bb6098212dc01b089d09166f68d510ae1088627e8f26843b2e8477d41bb83762612109c3cf0149083e0038f00841703f401042098446155a0f9c0070c3d075e51a8dfb1545062e318818a839f001c26c41bb85aa227a0d7c6d30696064207cc00701f1064636d8244828b17342b64105842e1a72063c7c30f71022e256849f0952221a011c2290181001e011808b1b920c14003823f1eae328406d81ae8117008c00383030bce08fc7ab8339039e15ac1c180a3059a022c292860e81170c0c7ab85e70672073c310403394321da434140238066372437d8033000e328410e83050046372463d80dd035d008e01980070046084c6508dc90116031c0dd81110b5e03846db81f280eb2704254885e806700cc0118007043a329465082210202084c2cd80750bee0e4a03ac985113e25e44bf89231306379c1388dd3034100ce03a8033004617dc00740758066) (ReplayFast.packedGroup 6 0x4ea0d6c6af069e05c46f385c90ba2112c31e823f166505c635781c11f2e142a0b2c0190d1a0dcc0b641598bee125a09bc0150c4204dc252835c826f005431082031c661b8436f8c33002a188425184990f920ebc00a862108921614077810303820d3c45a832f0aee04dc24b81470cf23d2a0a3c5e7047e153429f41379dea185431e4111800e34e2073c38d10c502567b98f80802b005404a80e70bae32942f586e10d5e079c1b885eb0dc21abc00385031bce3bc4285894712920e3c27e8110826721c425487ee8223392c177801681cf160c04ac09501ce40ac0d6870281cf025407383c681fb0dc434240e7812a005411f8e330dc21abc28583970bae38cc36f8c330bce24fc7788949044215dc7dd8e8f0d2e2504257837307a2123a054c1b70031025604a80090139025604a85f701cd025607e902b0bb60254281855702220efc05483a9075504462f586e10cce1abc4658c7d0a0e0e3c37184a50b86371c7bb87fe81fb09440048095002a039c239861b0472009410083b10a06154408b8009026a0c7c2f58ba3178e1b8465b86af19a2142c302838f011205c2012c4730c3608e4186801f0bce0efc32d861d0d2a3d5c34e81271dd60ca41008269004a05940f885d901ef31ec1c1402588e600940a383ed19d613a2073c0f7022e17ac37086670d5e141c0738de70b8603bc18c88bc81ef02542f3823f02ba1a5437140958012140c11680950bee042407081170bd61b8435780e79bce142c4b5838f1b8e12644b040e18bce08fc2a6846902ba103204ac009012a0276281822c812b00242fc8003821211cc0f6825504c6411430d84650b9a01140af81a90006006414385728127153453440158d76140c00a84730126042c2b24093802a002403cc503045a0194239839f08be11946eb85d108ce07fc1008e0504ee121409382df0bee117c2e685c900ce154468a826c80cf1a741c1406583da042433d8262802b160c00a80650012140c2f3822d0c26153411f80e702ba08ea00ac06500123e2408485e70a0608b4309823f02ba262400a828304963d6c27e837306ce0cac2998575146e019a032c1170491002603c8009000e0194043c0950126006c2b58ffb0cfe179c04e407980ca016c07b8009000e01e4716875680f301942eb80791ada3bc43c340798012019407b86d70ad60254003867f1c0a021a032c009022203f465080790a0616b423d8a3500ca179c0a183a107762c42032c079022200242d68ca101fa11ec3ae8a3501ee01942fb829301c2063403781d704b21f6463787d481c3044400480070c3e175c07e8ef10e660024088806501fa328471785af01c21482032c11100ca0022088c247001103de00480070222016c02b805d1f421d5c78a800901ee019600385d700ca18ca088c009042e1bb4088800901ee175c03c813303ea11e477881d9171904ce10b86111941044600482170dda156407b8009042e328400381050222038430c813281fb041400440f7801203dc14e8ca101fa04dc37585b30bf104de0048ca1021607f207bc0091f42091a064c471018708bc7fe402b9a46012c06483f28013002403c85030056197423d839707423022015c009069e0ac401585d718fa0e3c0ac402b801201e41a7802b047e179c06186a0805700ac2fb80090c7a13b424b8cab0dc21b9c35786b70c06181c6ba402b80120d3c03c802b0bce08fc2fc80c394d23d1c1e4402b801201e431e84ed19561b84357802b04fe1972015c6210c7a11f4158834f0762304c1d480f703ea1f345c64009887617dc00483a3005601e481585db119612d42f58c350de21b8436f857706e61abc34d813701860e9c38183951c2a380c1c7846708c50e9e2ed85eb0dbe1a6c2f3844308d609841d381150a7910ee004902b0bb60e8c01580790bf20efc64f8702877f179c239861d1f66090c30d43b384fa323a11dce330dc21b7c3578c331c56255c4b68787076614fa0a4c3a10f3d0026015823f00f2161c2348093012a3e341c18008810b179c11f815d0f4e0e1a015c0850bee02140158503059e0f1a091c23b05c209b2015c117005617ac37086af1bce0eaa054c473049900ae08b8085026a01e4149850304a200ac1ee814900ae01742b3812307de11cc1c78421154617ac05483be829305241e3ce330dc21abc23f8371872e142a0a4c085012f0844331408988be0524232402b810a140c1088f5508e60dc40448097073e131c21d802a86e3198c042427f872e1422042c503022e021400e805b003609fc3d387350c6217ac1eb8e430dce1a3c21082d10c0616a213fc27f010a140c39a427f810a17a47c44085810a232c81581170bd61b7c619827f1c2a0cbc2bf83aa84ff0cbc683857706e609fc01081250f321952042c0850d0d099e0848266851f0e7c6e342678a06084414742498bd61b843578de700ca24e2042ce330dc21abc108822908ce021204ec303003614aa03cc079013a140c2fb8556813b099c03c83c7013a14bc65083710286071a099c3031c5e151412486f106e60cdc3cc8651026509262578e510ea9027618182171942024c04a8dc9013a0e0c19b833b0a5a0922297c105078d099e1e38ca10216099c38c8247078f01e4816807907460dc481588cb0a5e12d461a8e150aee0e5627e827f0c590dc628180790aa5099e03c85030aad)))) (q (q (q (ReplayFast.packedGroup 6 0x17dc0048007000601444c184ef0bce08fc4ad85e1130a15ec65387c900ea259c25b84470bde1bd436c82fb0c1901d60018009130626142f3823f12b61784224806d06e60b5a036cea9066e342468e849080a3179c11f84fd1dca174430c404580123fe4004804512fe000c003800912e212644b38449094a0d7425187c908fa3dfc1be838f0d0635d42e386ad024630cc3538669130501160048ff9000e000c23e85e70d0608a4230804506fa043a022c30f01b604da001c003002700243c74003808a004c02880030012253403684a9094e20e449e81ed00de40fa028c0450bee01440098045000600244a684a900da20e40f6801902f603b40c9851880db3fb44a64051808a17dc009830b00a2092c1bc83730bce08fc0ae80e3008a000c0048079042212a4044806d06520f5c430807510a602962f082d681132674200817b070236d44698c63016901e64e189ad0bc201e403682d7138101e64c8899d080210940bd81d11b6a2702028c0450bee002400180450bce08fc009824b129a3d6c1bc80e306160dcc08a80510652126c254896700f2110422181e11f3a214a03cc373022a01442548079014a214c25483730112178434f8ff5095e077c03a40a5803213143f4408990c21d4c34f4079829e052c73f883880a3029c4ce84010886006434f84af01b1004e0038009118600244ad80090006253409a8251063e248c17f85e108860e5c66084f109e6110c28586ad0d6a19bc34c862908aa03d407883590f16004a022c045072e0222022c009000617e403c894d0a0611d4174804500a1024e13d8f2880a3140c4d0800f09421b2c0284045826a094428985e7047e15347da815d008a051c2c6858f014a0e84093864f173e2f5459c83370552359c7868b5681030c2c6ce4079800617e40448007001201e404984a111ba27544e284430bca0202049c5e7047e024a03cc00f09420a0c46e89c513ae01e44964089800600244a640819aea33d435a83170d32115203cc2ff0bc21712028c9d508ea271400ac3a90499000e00a85f7000500c609381628007005404b8015001201e42818003004a11cc30d823900a20b7407f80070aa20804102808104da0114665815305be022419b8277071e0dcc28583ff0d5a19bc060803101460284002812101ed00c61b98d590c4e15bc0c4823107b600c45af84871839030679580fd1ab208c45c88aa7032e20e2040c4730c36000c11c8503004a1544102805105a21dd4060840b1b020bd40408e050146397c22f84cd04620e3c6168ec50cf90306281855108e6112479580fd189e08c46154079802a001c03c405188e639040608003000e140c0b2861b004a154411c82771c0a08040938eeb06e60ffc0d9826d199601442ca8231154e2f2c14a8be680a317340288124836703042e885cd057e34540028c7a82cb140c36241578012236a00ac009002a236a091cdad1d1a005c6db8489039a10a207ec41b063502a6003861280e3264c1d489a4802b0054281807100ef04246f481e500de097c2fc82e91c8608440cc837d02ae048c2ce82910c823922038c267002900c649588d90872274200ac009113e042400a80070a0601c426180310032075405485cd089603f42fc816500d60d5c03b416583520fcc0f585b103c503f608481b30ada0de41e783e90b3902a6084800708c60b0c2fc83570ada0b6462183e905da02a2018c00900e203f422585d10b9204240188465045208e4702862b1a36068a018cee30b9a17241c780310a16381413b86ad06e6049c61985f307061a7429c41258896173411580310ada08047028277079e15bc47483b881fb001c084850308c60e3c161822b1dc6142c00f82010d5a30cc092861501f9049630c856f0aee0af207ecf6d06b502a60228e2480e3042400a80070012371c22480a9071e0b7403880e1024a0084100811b01fa142c0b886ad0dea1a9c4c1813d8cd225fa092c125086903f645f88e5115e03f2038c109001200546e3838f08920f74228800704a2140c18f86130c920b0c115850b0baa179c00b82390d5a15442ca8231174e30cc3538bcb196e191c2f78071090206342ff84b50cd2272200ecdad07a2132200ac0090a062024084828e8013005400e80090a06089c2818009002a0074003822a826f08fc7ab40fd8afe1b3200ac01501fa0c0c00380090a0603a469c8b331c66179c37086af026e0d546f1887a826f379c3ea40fd802a03f41ae8137001212ac254849f0f9219741d785d7089217ac37086af02e21ef409e8ef1079104f622485030ac236b46db84031a12135426e8c45016d04ee7ab80db166503f609b80150276197424d83af094e1f2400485d71c661b8409e81650d8200241a988ad01fa0f2463e84ef04e20e3c2b181a1078238e424b40fd8d5e00241a783d101fa06b62f384fd0d06060a09ec45318f904ee0048015026e0d3c71986e10dbe30cc31b87c9035a04ec00c85f70a76125c3a38ee10de23ea431e413b802a002471986e1035a22d436f869b1866175c1a7813b075e1d1c2238fbb0de211b42bb8373022a1e6419b823f0e5215bc7a5413b802a00241a98e330dc206b445686370f921b0435785d708a2063409b84cf069e1204224813b079231f427782710722158c106855e8277047c0b683d11b5a36dc1b98619027a34243cc8337085e) (ReplayFast.packedGroup 6 0x18c001801d0f9238cc3738603092e00044d5834f08ba0f8c13a863c803b004400180011356018c001800113560d3c00e865d00fa00cc24d83ae8067000c24b8001135638cc36f8c3300220d3c31e802b9dc212bc46b8664803b000c00089ab0026004407b834e802315a4001801302b2000c00089ab00260d742eb834f093e12a41d7865d073611240088f2b07920eb476880a906e618f42a58236800700740018013005600cc032807f095900ce00180130056037c00e80630066011421584310376261444f803b129a256c210849b12ce024c70a85e10b521b3c32c81d106e61a3406c409389ee05d40044045802600ac001895b01be007401d894d00c600cc27b85e7130a17840dd849b12ce0b74203850d04863ecc13b8339024e1a7402283831f3a13dc00485271d3614a416e80d0808b12bc2628e150af6169c21f85ee807704241cd8e7a80671554321894d0aaa06ec178849b12ce024c018c3d11a3100ae001834e803b00ec06f80f1000620e402280030026037c1a7889f130a06ec178803b09ee20e405c802b0066108421584310b521b3c32c84a905360a5c4a6805f04de11cc20483f100620072019c24f006502e61cd80ec8077000c00980df069e20e42fb803b008b12ac256403b9072155432180ec803b17641ed400381c2037c022801d0006004c06f898512fe256c05c84cf01de07b41d8818d026a094418f894d06b20ea4335857d0c7e126c01d8967170600fc2ca40ef929a02ee2548838807f13e41e88017099213443748b96803b230c06f800312b626144a6897f0afa126c4b3847b0752007425387c8803b0ec400e80f30fb5007660a8ae30b2a13e41e8801d03b6044c1094003802617dc06f807d0026037c00184730a6e019449e84ab1071000e009897f01be26142be895b0bc203bc07b893d093a109422e8967000609ac3688449023e12bc1b986b111ae02ec096803e81ef0e6c1ce81030cc903be4bf89850bc20d7424f84ab12ce1f2406489831ece03d435c84af0d823f9c6d140e18bee004a064c4f9063502a62f586e70c06139a009c0a9119602a40008969002625bc0318363000202a40778969002625bc0318621014a3e22054c0ef0bf202a407080f10bae17ac37386df0d6e30cc34d902b0756341c1d484b506e603240d840e1815203bc00080b590f20d4445d40a98bf202a403183630bf202a42a780631f12190c05a40a98bf202a4077800101c226aa054c0012012000405484a3126d02a600080ef0bae17ac37086df186603dc4b984490d8202a4334822b04721a42054c4490152048a07bc0ef0bae17ac36f869b000225cc4a98ca312bd03c62f3854901e2179c2a48cd70ced03d62f080f481df03bc06f806311b503d67b88c491ecd03c611f867681df004c4c240a98b8e02a206fc00112f102d623e8536814f38cc37086c10ce23b5c2bd84af037102961cd82150113119c28f407d8a9607ba022c5e709ee08fc15b8664802716842fc400989f23a32001c57d1901000600980450002091c0538001016a011400180090a0603a465285e706061b5c650811107ea134c20080679eae052c093870b040a179c19c8067040231fc7c78731065213a2000c0a70bce01140018503000232840a18088800303bc05380b5001203c44c18009129a011418185e70a8a0cec1b98ca1013a000406f8523025e17dc4c2807d014a1f9a078c045020a029c02283030006140c6508d39013903be05385e7008a0c0c27e8ee5048607a40228303014e179c27e8ee504860c0c2e987591941029e05a8009000617dc4c280a7110101f62ad84e500f903664919049130502d6022800902ae33247fc40938b2a024a053c0a712fd02762f3813a812708c45f3404580121e3c02285f7008a036404980030012140c04e82cf129a02d4060c4a7095902d6004800301b2024c2818045013a0b3c4a6898500de126c4b380b501823852049c0450bee002400188390a0626142ab809301db12a44a64093808a03640048093014e0efc4bf40938006002444040458012230c00188cb01da011470a809301e203bc79040f18d5a38aa077c0091866341c1b9868d1ed9024e00188cb0012385427785031246141c11a84991ff21ab4077896718661a9c224813d055e2322022c0ed00123fe400188cb008a17e406c80090212128c24c84ad12ce0f447cc809281db000c46580091f250366001834e818715ec72640c18c72375205ac06f0742392a053c57d1ed61b441bb85a681130c0c65081011a722cca03cc3730185011604e8003800e000c158804480eb0c2c6da8177070d01b623e8c26809f13b471f84fb0ab9011602285f7001201b44c2804f12fe25344ad8397006901b60048985009e179c11f807513060024001894d12b6394c356849b1866259c2f0806d1bb901d603a84fd0006179c11f830b1dc901b61b98e0500d901d627e8009000e000c027894d008a129c24d87c90952259c1e88e8d06ba0e2c0d68591054e1982028c57b035617c2027c00912b60114028897f00f217dc004898312fe256c4c2859500ea00240038003130a25fc2bf895b008a140c22480890f923cac2a884c7009d02262bf84ed194d01e600480790bee261203cc00900f201d64b384b700e901e600180070afa13b403c8ca70f9101e62248dad095e01d61d4820680a3)) (q (ReplayFast.packedGroup 6 0x36425080df80023d4c00382b481b322641b1800111c205a429a40d19f1a01bc7f580d1042e0f5a068c42d0866189c39640cb836e0a0a060c73911e502e6211804080b3178c1ba85f10dea19c418081671a0500c605c8de90b3e037402c8030817302e40f680630bd201bc01880fb05b502e6111803e815f02bc35440b5823a16cc11240a9860a05dc36e8fea814f0004211409f84f20a8a04ec1810041025e3298d9d059a0fea049c0010a3502362f0857b1f59011e003804680170c14005408b80023d4a044c0011b15021e000860f12b502160a8811881071204261407d8a9636ea03cc1d3055501de5ca82571425019e000837e80c300042fa404d80020d0a023c001043901160868109007f00041a24033804a06da016c187063500ae6da85cf005900961e88db91d3605fc2e684db0981005608481ed0351004e0848e7a8023027c04682f6801f001c69f81390592366a005c139057e366a001c0cb05ed000600180110ad600043bf878f0ee60c0c02e8059001e002c2988df3022a110412d866d04c1003e00880030002003c3bf82231a8a32946e48e2907f20182008c003002200043bf807d0017003c005801300061e3c02e8057022e1dcc3b785eb0dce1a2c253876b1c760fc4210838f077a1e0a009c00300021dfc71487951c4612ea008c3a30f1d002e00580030ef612843b7400b8006002c3ca84ff0005003e001800f000e021a007c2b10005002e00180010efd000e00585e7001e13dc001830300223e4410d850d1be612f418e400f8022000c0008007001e3294015810b0065004600180130056192c00840138016179c00884f700060c0c015809d0486004c2868df3097a1442009c0030606002c015809d0022090c3088389038d00460088003048e00040018007002200ac0858ca500260bc400583030aae044400a8f5680230044001400b8006002c6528389002100560238a1a8017002c7aa8003004a00ac10d861080170094001821b0056088c005820b0606001c2a2847b009a0d8c2fb82f10aaa00542ad87b68017001c08585a300160dec23e40338bee00042fd402b9942000a012c00300220004650810b0d9100565f182591469004e3fc84a9111500460038001001f18d44bc4003801e00cc0088003004a0004015801500ee03040098030804b0044012801500ee0004008802b09ee000c10c85e705ba143424d8066804b00942fb800e804b004400a8077008a020c01f8443004a02ea00ac001001e00cc008802b00060864331400f802a19cc008800f002a000c10c8078810740ac4ad4079802a00444658079094612b203cc34f0736022203bc7031299019e7858966808b0eac4bf403f87262612019c011069d003e09f800e80630864010402b816a25e200ac011000202d406f4011802217dc001821f002a000c00089ab12d2128425184a5128a24dc03b8830802b000c10f80de8023000c10f8010802707b404140118022004c0008945094e24da008c0150022000c00982cf000224dc2558830802b004c0008601000225dc0098003002200ac21b800112d20a240428014805700040098f84802b254c2a889730752303c6f686251b463094258895e8027004c00880030bf207b46f480fb00de0a940008953059e25dc00a85e10bce08fc20685470aee037c2f58cb10dce0dcc3018d0b0b4a0c3421083d68027000400986c8802b00044bb897312a600044bc894508860092009c0030022025c2fc40118006087c00083348007004c2fb8003002a039c1c9902b0bb6004400985eb0dce180c0158f43084a129c2d4870305aa019425587ee8057000c00a8001016a0044009802b00fe40ac38183930bb617ac36f8c330dce180c37086c10ce2039c00080b509363c2c0188e150af63b5c6ee88c5095e0dcc43281b90d1a21aa015c003002a0e4c81585db0bd6039c00080b50022004c01587030116011427b80330aee15ec7468e1480671b9c30188c5026500ae23986430736186c7618e7b0aaa0c341218066802b004c2fb8015000600ac10a8013002201e403f8e330dc21b7c3608c330c8a138c03e8033007e129c49c8669127500fe10a84e309f213ac264848d0cca0b7422b402b8006004c008801500f201fc719807d0066024c01f802b117e1b9c35b86e10d82045c69283730d1a029c4ac8f6711c5029e45688bd02d6224a015c003002a01f40088079002601fc0198093007e38cc36f8c330dce1adc08b802b12b225f47b38980805700ac44e897b1da2029c1b9868d123d024e24d8965088a2584012894e80ff00ec0324079802a00440098079042a198c7aa4079802a0044001801300fa007401980459c661b9c35b84a903ce032441b8833078a026c41a40339296251c49f81550b82009200ec4730a6d00560088013000225dc00a801d126e01942538944803b0044001800112a6176c2f586df003a00044a989450886126c01289730bce08fc4af80330616092c071837306f205b47ce403392be254c2ed85eb0dce180c44d8033117624740538974806708842bb85a5084207dc4af40258bb617ac36f869b0dce1adc1d48eed0afa11bc03c851c803b0044009800108e6411430d8255061a08e42e4834112bd00560008831002a12ac49b4015800220c4351800112a600440098473004a25cc2a880148023004400180011356) (ReplayFast.packedGroup 6 0x95400a81ed0026388c16785cd051a339c0d18573004613a4143848a819b11cc066861a81130224003809281af13e46a283d10012005c163820109c600846db8dad0202060420e8429030618ec0ed40d5930e3b82068c215045236fc19e8664818b04240af40b5860a031204bc0b501a2025a065c0cb000e004443a40cd8a02007c14383110132005c79740c59bc2011a05dc007110101a603480810616189c6da84b302ee06f2051c57b014502d614080b4815704242ce40a38d861bdc17c81a081330c4406a4085844604ba03bc00d0576120a01ec11d0115004604c834b00ee178c1288001002234fc06c8cb301fe0b2c07c8f071b363fbc4c2803d1306088c7fa897880ef00441288001176900f64c28fef1246227c5d98982802302641a583490fb60364008800106fe32646498099069603ba008c099069604cc4618251002203fc2ab8251007a031407f8251010900f6008803d00ed0216051808480ef02641a5883904a2013403b80ec8147088c178403d807a03fc04c834b069209443ed804d020e056c69182da810b00f404c8125064a0c8c5068259172900f607f85f901320d2c00880d900ee25341a487db007a041c05d403d81320d2c1a487db000200f40f68240807b0364008825101fe082404c834b1072036464b8d8d04a200047f7803d029a332c0c7407781320d2c1a487db0dae02641a583490fb603fc12889710aae0fe41fb8f86807b094407f82f101320d2c0008fef037601da008c0990022094c190803d014631545e7403d8022026401e832504a60944000808514362c840cf80ab01ca32a2055c0850022094c04c83251642000482f408581fe00f412882f0807b0a4c04c8011064a0c84129834902660944000803d053a0a7c50d8bcf16422a1c0a6819f01562b5c06b8af116a100f6128804d01320044192825304a2000401e80cd080a286c0cf8b20807b0264008832104a603fc1a58251000202140518bcf033e3b2418e82c10b9e2ff42b783cb04610046073803d143603fc128800100223fcc073803d1436094407f82f1053a02641a581330002028c461800b1fdd039e128804d141e02641a582510002039c0cf8c9706fe3fbc5ce40e7941e0264128800101ce021207fc0d9018217dc04c834b06921f6c3c7858103e6236a066c37f1832033204cc09901b30944026409981320944000804701fe04d406c81071bc207b418483070352068c69181c91bea049c26c40d980021d4406c821b0cc61b9209ac0470002326464986e48133094407f800101e60264480809311f2018c2528116813304d41288001009a03fc11185d711f2225421382d5013104d6128809301e603fa099c25101d502d60188e4305d202d206ece4709ae037475e41118c5e0442082d045008d010e6e5827d09c6010a074c0011fe5006e003801b020a03a2068c5f701a100ae14081f90056072c2b84115915a001c4354097860a025a079c0950002009c0c58001004e02cc04e80871f5e15dc25181150932032c0b080f282630e7c0ee83d11db5044e044811311bd04be10f804c825b008415c8ecc825730647a6412987660a0a07dc71f007603ea08cc007023103ee1cd8dd701f5049e18e815b06123392092c12504a6095c4f7412593da0964582412382ee06f417281cb0add0476003811d1299036600080d8803b1e5400e41218002193208fcf5f05b1047600082b48237000438341198002150208bc0010a2904560008ce0822700046cb41118f2a1cda087c7950c8504360008ba08203007c0be40eb80023212067c4ff0129032e00082a08147289412b8b9c813f189c040409d80022382047c2e3013d01ee0f6804680a715f41fe86a50b4900e62bd80388097392c2248dc701ba36da020c001067d003600680a30bee032c1e8809d02fe01ea006c00d0082028c2fb8052801b010405185f70196000400683d1009616d404783f28097012c047c30519de023c0e1404b81660c14007800707e610cc2dd804b000e286c44040538196033c0064041814617dc0658161018211241cd805301d6043c02081290166236a020c10f021a17dc0b080c1014611241cd80530572154c0208da3079a3cf409585bd00023afc00540418bee058405182b901960104080410f809a043605185f702c20304224839b00a60ae406580070832033c080ce8500f503ae00f8704819f17dc241804182c20f441e6828b00820ae41b5409d8bee05841e8809d01d605fc1438525019d03062fb8094813b0edc0df811b0139028e2fb810f02c2040408680a300de044439880c08147043c051817f00020e141984111892a174476684e2821f043c086848d00ba31fc010410f821a0f3400f81fb06c104361f08f3f070e150c026410182fe0fbc78a809f0c8103fe000890281fb04d402340c780021fb40638f51000e1efa071c57d194d02b613880e2808f011c01f40ab815602b45b540fb9e3a33bc78b800c81ef000411940f38c123a3206ec0dd033a043a078c3a910a50336066800a81cf306402540d9804e146a060c4cb0985025604a80c1063e02cc7fc40958d020364149836301ce032c04a40e7812a0304340834d00b30f441ba80590aee03ac2b884af04de326c68883008183000406040e38af60d7c09886750b7e1bf46ee40e1801215dc02c40af82f60a0405740d99ff2))) (q (q (ReplayFast.packedGroup 6 0x17dc080801b008a00b400480cb093e040c06a4009805a0074080801b008a003400480f908920ec401580b301e600a41d4807d01ce013c1da803880571124015402d8036003400e8009020203e406380eb093e0ea40658449076200a4015c1af1b5a0f4426a816e805303cc2ca802a8037007400d80f8801b0074008800c804f032c00cc49f0111003600e8101008a00640598027001a0ec4079859500560ea407580d5095e185c01440278196127c08180f500c1006602281010032032c24f80610196127c07c84b701aa00da00cc01d01f238a4006865f0032009c20d802c8013002400e80f90bee031c24f80cb003203da015c55118350026017802b020200240228c1101aa0dcc19880cb093e040a01ac0450202154406a84af1b4636ac6f684730069012606384ab01a500ae015802f805e0124111808909560102024c0f90976040400e80450aa236ac2768473076200d425580e3018d00d608080d301ba01c42be803500a6306c1c78055065a0122017c5f701f100ae07c802f0196127c043802b006f17dc063402b8196127c0808009008a261c3ad802a805f039407c85f7003a00041bf80ef020200bc05980fd1eea0f04088402f80b20292015c00100bd007601e84a90111002600881e70b4204040158009005e02cc2ca84f5003a0ec42ef85170d721ac436086d11c8a02c41e0842107da143c60d401d803a0402017c21f019100262bb800901e500ae00881e70b42035c07985a10aaa04042ca83b11836007607f84a901e1004607c80110037011c087801d06f500461cd80f9047a004402380d108e6127c6eb80ca802f0bfc17e809280170304042802f0bee002c006804d060a0f64515836f00360612005c001002e03042fb80b900161064082400b805e17dc6e4800b006e257200bc0010bee00bc00b8423183202e402e8073015e0f54015405d8bee0304211802f002e023c09c85cf06ca15cc75e83d4802f003405380170056017404b86e2814f0bac6f8400b801604aa02dc011017500be2fb802f1f12029c065802f00b5029e2fb802f010312044ae406780220202017c5f706ce00bc2cf810880b70a041b3805b064e04b2017c1c501d2019c2fb80f91f42029c1628379011e390c05f819b18fe00ba053c0471f42029c1ef404d809a042600686e2809b0434037812f0e6a011c026809d0212084424c81a7004205e4065411384e6032a086c0410946038200cc599008d004e00980188177004c05d410780261f6a082c0131f8903c600980f08207004c2bc4101802625fa07fc01304c901c6009807081fb004c0a040f98026236a079c013046103be0098fee81db004c7d140eb8026272a073c01312510396009892281c3004c4b840df8026261206ec01313250366009893c81a7004c4d440d180261fea063c01310c1031600988c28167004c4c140a58026240a04fc013113d024e00988ee8113004c41c408780262092040c013110901f600988a280c3004c429405f80262072028c3671e1d012e46b80ca8087112406540138002004a00bcf8d01a60a0404f8017048a00fe1e78589085a107a019c05f1bad009e224804b0262197a00cc019062a00fc01382cf0115009e18a801908a2009c01984a7008100ce27085b8804f006402180eb062a00fc71181ed0066167c013806f02e605ec028842b06520b9c424405187d61fa2019c3150bee03dc4bc8041073200cc0208451074a109460240338bee364418a897900820e642fb8001007e114401985b7074a108c2078411181500ce0f68b52804b126c25380cb00b2010200cc043062a00fc4bc803308e6006404584a70936010401280ca80670c54000803303da1c4a019c1090116014406584a7003200cc02040518212126c0454043862a000401f89790bee03dc021806101160dfc7f7805080c34114062405188a225e41cb83a117d9010e0008fef062a11cc0458913094e0e5c02080510936240c065892300b2260a01bc17b1b9600dc2cd819504f2010c25f82a7134e189a02fc44908e63d3c06e40458126001c089402780de10f403a82e10572194a011c119010d005e7c680810502027c12e84148027009c0228013002e153c02385f70046043c03187168047030400bc0b3008a004c6a28061002e017c01184a701bd017e10a8663008d005e03080450026005c00e8046802f004c0308045004e005c455801101be12a424d87ff019600940708114802f03dc04484210bae17ac370821f0cb20d1c44a807d09f20f4400b83ef04de017c14c40898bae17ac37386030b4a15dc004807d802a032a030c0131a8a011401380fd00c20d1c3de807d014a025203ec02700c217741a388b90bd61b9c30181cf084e004c27c80450b4a022403e857d02350226009802700c217741a388b90bd61b9c30181cf084e011410f85a50aee36bc5cc821501fa1ef46a289950236152c73c84670e52034438b4061812a073c0098d45008a03f4030823d014a031c3e28427132901860228013004e085410f87170d8e13ac2578c350aee36bc22d859702062622022c061004f001c01380df00260b4c1c484a9022d009e003810d0022004c10d82d307ee0fe433181908027022407980270026041404486bf0079008e02080070241004e0658013002b126c01e40138112009c022808901e6009c059804708e6) (ReplayFast.packedGroup 5 0x17e4001865705060d5c72d400b812a000c1418081019e002a007c0b5006d002e00d80990c162622002c01b0cae00140058099001e0064010400f8132000c017802b09ae137c01481a5034602f401080db097202dc083400b8006002c7ae802a801700140058003001e00bc38684df034a004415c836e8023188c64682ab0565003e0018f5c8017000c050801d005e00b42e883c1004e104c20b836b1d7202cc7ca837305e63dd4080400580060a0c0028027005a00ac20e8144800b000c141809907ca0ae4010836f0096122403c4003801617dc32b803902e6006c0bb803500a20104059804906f20044007843d00060bdc0d481bd044a00140da86191d9e116401940498cae1bbc1124041807200d40288373003605cc042804500023fcc7218041122603641e1857b1bba32ec8004041801617dc06f40358016010401c801b0cae00d41b48c8f0ba2012403782ad1c8d00d60058039003605cc32b85f7010a01141378281016613bc02680350d7a1be424e80dd011a034a026c27d04f201bc19482ad07e5012624e80d8808300e400a801a8073002c03d8038806b157c71380348073069400580850dba0c1401bc0130189002e01c8085008a01040598037003617e4005812906da39ac1b5826f04f217442e585cf005600bc1e08f3b095e3df459681010d7a02947bd86f90bc6370a020c03700360a041b6800b0bf100de2fc8037010100e601b85f8805b006c016403780de002c047865708ee04a401b80a91a920f5c0b98640806f002c23b81290cae00dc037808f007201dc24183130b2e0f5c142859e807300c40a4403787b2013201ac57b01a500ce240844e805f1244065402d8926032a015c495019500a61e880ca804f0f4c065401d897e032a00dc17b0195006622680ca8023015c034400f9f1a01d2006cf5f041d00260328046800f001c04484ab0082001c04484ab0035001e023800d0166001c00e800901f211cc07d804509de00640658e29089216647208dd71dba198c15783e70782244c1998ebd095e17dc06180f6801b001c00e80f9008e11cc0d78026800f007400480f9000e35b40668046800f03e42fb801d001203e40068007060a0004023800f08e60fe408585570121003600e800d00220112006c0f7003a02cc277850301f2022424f80cb1c520004489800d071e141415c86ab014500360198dc68013002406c800901f200342fb8049003a12ec080857d0bbe12ac030842508ba320436884af0d121ac404d80b300520e3c3f240299c52371c6bd8e510cca0dea00dc00700cd003607c85f70202011427680090976007407c80490afa329c01a400981f2)) (q (ReplayFast.packedGroup 3 0x3840018006801712ac04484a300130014000804700fe0272002c007000a00040c580c4800b004c005802301c2002402280011a0e126437a804302e1000e24c81128003001c0008003000a0c5404580c1000a005c07280ef001a0c5406f80a5013e02b401280b2801b001400684a701b1003601880130129002600080ee800b016c0624003800a0054005800300c617e4004800b00c617e401d80468017003c005800d007a126c002400d801e17e400280030506020c00883b1007e003c00280ed010617e400186570506006400f850101320a1c006817302463e3c08f85ab00d602ac0364019801e195c0cc4011801e) (ReplayFast.packedGroup 0 0x404280048003016c003800100160364002839b0006133c00440038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27575 : (runProg 6 (evenMask 217) (s27575,get4 s27575 0) p27575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h63 h64 h66 h82 h94 h96 h97 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s27575 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4941,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z6785,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u7 Z1992 7),(R Z7801 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3326⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1058,Z6984,Z1058,Z1058⟩,Z2295,Z3645⟩,⟨⟨Z472,(R (R Z5440 u32 32) u96 96),Z472,Z472⟩,⟨(R u57 Z1248 57),(R Z7200 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2551 121),Z3984⟩,⟨⟨Z644,(R (R Z5647 u32 32) u96 96),Z644,Z644⟩,⟨(R (R Z1602 u96 96) u127 127),Z7471,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u63 Z2839 63),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4969,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u82 Z905 82),Z6851,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z2030,(R (R Z7844 u44 44) u52 52),Z2030,Z2030⟩,Z3390⟩,⟨⟨(R u71 Z331 71),(R Z5275 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u82 Z1114 82),(R Z7031 u44 44),(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R u62 (R u46 Z2360 46) 62),Z3742⟩,⟨⟨Z519,(R (R Z5517 u32 32) u96 96),Z519,Z519⟩,⟨(R u28 Z1346 28),(R Z7246 u52 52),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2642,Z4096⟩,⟨⟨(R Z699 u94 94),(R Z5736 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R Z7627 u44 44),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,Z2878,Z4624⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5007,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z954,Z6888,Z954,Z954⟩,Z2083,Z3472⟩,⟨⟨(R u71 Z363 71),(R (R Z5349 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z7075,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2431,Z3803⟩,⟨⟨(R u28 Z558 28),(R (R Z5609 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1393,Z7277,Z1393,Z1393⟩,Z2662,(R Z4248 u124 124)⟩,⟨⟨(R u71 Z733 71),(R Z5784 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,(R Z7680 u52 52),Z1871,Z1871⟩,(R u57 Z2945 57),(R (R Z4800 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,(R Z5054 u124 124),Z267,Z267⟩,⟨Z1003,Z6912,Z1003,Z1003⟩,(R (R Z2185 u110 110) u122 122),Z3548⟩,⟨⟨(R u65 Z422 65),Z5408,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1209,Z7153,Z1209,Z1209⟩,(R u128 Z2497 128),Z3859⟩,⟨⟨(R Z596 u92 92),(R (R Z5627 u32 32) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7423,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2743 u54 54) u61 61),Z4392⟩,⟨⟨(R Z783 u32 32),Z6713,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1928,(R Z7727 u44 44),Z1928,Z1928⟩,(R u63 (R u57 Z3030 57) 63),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4947,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z6790,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R (R Z7813 u44 44) u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355⟩,⟨⟨(R u71 Z318 71),Z5150,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1070,(R Z7005 u44 44),Z1070,Z1070⟩,Z2310,Z3654⟩,⟨⟨Z479,Z5457,Z479,Z479⟩,⟨(R u121 Z1271 121),(R Z7223 u44 44),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R Z4000 u32 32) u96 96)⟩,⟨⟨Z650,Z5710,Z650,Z650⟩,⟨(R u1 Z1663 1),Z7482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2854,(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4981 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 (R Z914 u66 66) 82),(R Z6859 u44 44),(R u82 (R Z914 u66 66) 82),(R u82 (R Z914 u66 66) 82)⟩,⟨Z2054,(R Z7850 u44 44),Z2054,Z2054⟩,Z3424⟩,⟨⟨(R u7 Z335 7),(R Z5310 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z7038,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 (R u46 Z2367 46) 62),Z3762⟩,⟨⟨Z531,(R (R Z5557 u107 107) u124 124),Z531,Z531⟩,⟨Z1378,Z7260,Z1378,Z1378⟩,Z2646,Z4130⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5750 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u36 Z1773 36),Z7634,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z5014,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z966,Z6893,Z966,Z966⟩,(R u121 Z2115 121),Z3501⟩,⟨⟨(R u71 Z367 71),Z5368,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z7113,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2451 u127 127),Z3824⟩,⟨⟨Z574,(R (R Z5613 u32 32) u96 96),Z574,Z574⟩,⟨(R u28 Z1402 28),(R (R Z7288 u44 44) u52 52),(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2693,Z4303⟩,⟨⟨(R u71 Z742 71),(R (R Z5812 u107 107) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1895,(R Z7684 u44 44),Z1895,Z1895⟩,(R u121 Z2956 121),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,Z5095,Z287,Z287⟩,⟨(R u82 Z1012 82),Z6920,(R u82 Z1012 82),(R u82 Z1012 82)⟩,Z2209,Z3568⟩,⟨⟨(R u65 Z430 65),(R Z5413 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1221,Z7166,Z1221,Z1221⟩,(R Z2502 u110 110),Z3863⟩,⟨⟨Z609,(R (R Z5632 u32 32) u96 96),Z609,Z609⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7440 u44 44),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2761,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z791,(R Z6744 u44 44),Z791,Z791⟩,⟨Z1957,Z7769,Z1957,Z1957⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),Z4876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4957 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z891 82),Z6824,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R u71 Z2013 71),(R Z7827 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3375⟩,⟨⟨(R u71 Z322 71),Z5168,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1075,Z7015,Z1075,Z1075⟩,(R (R Z2344 u110 110) u125 125),Z3663⟩,⟨⟨(R Z488 u66 66),(R Z5478 u107 107),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u121 Z1279 121),Z7233,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2607 u118 118) u122 122),Z4024⟩,⟨⟨Z654,(R Z5715 u124 124),Z654,Z654⟩,⟨(R u36 Z1715 36),(R Z7488 u52 52),(R u36 Z1715 36),(R u36 Z1715 36)⟩,Z2863,Z4516⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4985 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R Z6874 u44 44),Z938,Z938⟩,Z2071,Z3430⟩,⟨⟨(R u7 Z339 7),(R (R Z5341 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z7048,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2402,Z3778⟩,⟨⟨(R Z544 u107 107),(R (R Z5598 u32 32) u96 96),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1385,Z7264,Z1385,Z1385⟩,Z2651,(R Z4154 u107 107)⟩,⟨⟨(R u7 Z713 7),Z5762,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1815 u97 97) u100 100) u107 107),(R Z7658 u52 52),(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R (R Z1815 u97 97) u100 100) u107 107)⟩,(R u128 Z2912 128),(R (R Z4738 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5019 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z970,(R Z6897 u44 44),Z970,Z970⟩,Z2136,Z3519⟩,⟨⟨Z386,(R Z5386 u107 107),Z386,Z386⟩,⟨Z1182,Z7121,Z1182,Z1182⟩,Z2463,Z3828⟩,⟨⟨Z581,(R (R (R Z5618 u32 32) u96 96) u107 107),Z581,Z581⟩,⟨(R u28 Z1409 28),(R Z7351 u52 52),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R Z2713 u100 100) u124 124),(R (R Z4320 u32 32) u96 96)⟩,⟨⟨(R u71 Z749 71),(R Z5833 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1905,Z7705,Z1905,Z1905⟩,(R u121 Z2963 121),(R (R Z4831 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z5117 u32 32) u96 96),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1032,Z6938,Z1032,Z1032⟩,(R Z2214 u44 44),Z3591⟩,⟨⟨Z450,(R (R Z5432 u32 32) u96 96),Z450,Z450⟩,⟨(R Z1230 u96 96),Z7185,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u57 Z2515 57),Z3880⟩,⟨⟨Z626,(R (R (R Z5636 u32 32) u96 96) u124 124),Z626,Z626⟩,⟨(R Z1499 u125 125),Z7456,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4434 u32 32) u96 96) u107 107)⟩,⟨⟨Z802,Z6755,Z802,Z802⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7778 u44 44),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4961,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z897 82),Z6834,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u71 Z2021 71),Z7831,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3384⟩,⟨⟨(R u71 Z327 71),(R (R Z5240 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z7022,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,(R u62 (R u46 Z2351 46) 62),Z3713⟩,⟨⟨Z514,(R (R Z5511 u32 32) u96 96),Z514,Z514⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z7240,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,(R Z2635 u52 52),(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z679,Z5727,Z679,Z679⟩,⟨Z1729,Z7598,Z1729,Z1729⟩,Z2874,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,(R Z6881 u52 52),Z945,Z945⟩,(R Z2078 u100 100),Z3449⟩,⟨⟨(R u7 Z343 7),(R (R Z5345 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z7059,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u63 Z2418 63),Z3786⟩,⟨⟨(R u28 Z549 28),(R (R Z5603 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1389 u92 92),(R Z7268 u44 44),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2657,Z4179⟩,⟨⟨(R u7 Z720 7),(R Z5772 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1825 36),Z7668,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2923,Z4761⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5036,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z987 28),Z6906,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2166,Z3528⟩,⟨⟨(R u1 Z398 1),(R Z5395 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R Z7141 u44 44),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2487,Z3835⟩,⟨⟨Z590,(R (R (R Z5622 u32 32) u96 96) u107 107),Z590,Z590⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z7379 u44 44),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,Z2719,(R Z4362 u124 124)⟩,⟨⟨Z771,(R Z5858 u124 124),Z771,Z771⟩,⟨(R Z1922 u97 97),(R Z7714 u44 44),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u57 Z3020 57),(R (R Z4835 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5121 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,Z6971,Z1051,Z1051⟩,(R (R Z2291 u107 107) u124 124),Z3611⟩,⟨⟨Z462,(R (R Z5436 u32 32) u96 96),Z462,Z462⟩,⟨(R Z1234 u96 96),Z7195,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u121 Z2538 121),Z3884⟩,⟨⟨Z632,(R (R (R Z5641 u32 32) u96 96) u124 124),Z632,Z632⟩,⟨Z1590,Z7465,Z1590,Z1590⟩,Z2826,(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R Z809 u96 96),(R Z6760 u44 44),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1984 7),(R (R Z7792 u44 44) u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4942,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z845 65) 82),Z6786,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u7 Z1993 7),Z7802,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3335⟩,⟨⟨(R u7 Z315 7),Z5141,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1060,Z6985,Z1060,Z1060⟩,(R u46 Z2296 46),Z3647⟩,⟨⟨Z473,(R (R (R Z5441 u32 32) u96 96) u124 124),Z473,Z473⟩,⟨(R u121 Z1265 121),Z7201,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2560,Z3986⟩,⟨⟨Z646,(R (R (R Z5648 u32 32) u96 96) u124 124),Z646,Z646⟩,⟨(R (R Z1603 u96 96) u127 127),Z7473,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u63 Z2840 63),(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4971,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z908 82),(R Z6852 u44 44),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u36 Z2041 36),(R Z7845 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3413⟩,⟨⟨(R u71 Z332 71),(R (R Z5283 u107 107) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z7032 u44 44) u52 52),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u62 (R u46 Z2362 46) 62),Z3743⟩,⟨⟨Z520,(R (R (R Z5519 u32 32) u96 96) u124 124),Z520,Z520⟩,⟨(R u28 Z1347 28),Z7247,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2643,Z4104⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5741 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7628 u44 44) u52 52),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2888,Z4632⟩⟩,⟨⟨⟨Z162,Z5009,Z162,Z162⟩,⟨Z958,Z6889,Z958,Z958⟩,(R u57 Z2086 57),Z3473⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z7077,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2448 u107 107) u127 127),Z3805⟩,⟨⟨(R u28 Z560 28),(R (R Z5610 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1396 28),Z7278,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2663,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z5786 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1879,Z7681,Z1879,Z1879⟩,(R u57 Z2946 57),Z4806⟩⟩,⟨⟨⟨Z268,(R (R Z5060 u32 32) u96 96),Z268,Z268⟩,⟨Z1006,(R Z6913 u44 44),Z1006,Z1006⟩,(R (R Z2187 u110 110) u122 122),Z3550⟩,⟨⟨(R u65 Z424 65),Z5409,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z7154 u44 44),Z1212,Z1212⟩,Z2498,Z3860⟩,⟨⟨(R Z597 u92 92),(R (R Z5628 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7435,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2744 u54 54) u61 61),Z4396⟩,⟨⟨(R Z784 u32 32),Z6714,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1931,(R (R Z7728 u44 44) u52 52),Z1931,Z1931⟩,(R u63 (R u57 Z3031 57) 63),(R Z4868 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4953 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z6791 u52 52),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),(R Z7814 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3357⟩,⟨⟨(R u71 Z319 71),Z5151,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1072,(R Z7007 u52 52),Z1072,Z1072⟩,Z2334,Z3656⟩,⟨⟨Z482,Z5465,Z482,Z482⟩,⟨(R u121 Z1274 121),(R Z7225 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R Z4014 u107 107)⟩,⟨⟨Z651,Z5711,Z651,Z651⟩,⟨(R u1 Z1666 1),(R Z7483 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2855,(R (R (R Z4461 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4982 u32 32) u96 96) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 (R Z915 u66 66) 82),(R Z6861 u52 52),(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,⟨Z2058,(R (R Z7851 u44 44) u52 52),Z2058,Z2058⟩,Z3425⟩,⟨⟨(R u7 Z336 7),(R (R Z5314 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z7042,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 (R u46 Z2368 46) 62),Z3763⟩,⟨⟨Z540,(R Z5564 u124 124),Z540,Z540⟩,⟨Z1379,(R Z7261 u44 44),Z1379,Z1379⟩,Z2647,(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z705,(R Z5755 u107 107),Z705,Z705⟩,⟨Z1791,Z7635,Z1791,Z1791⟩,(R u128 Z2909 128),(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z5015,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z967,Z6894,Z967,Z967⟩,(R u121 Z2119 121),Z3503⟩,⟨⟨(R u71 Z368 71),Z5369,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z7114 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2452 u107 107) u127 127),Z3825⟩,⟨⟨Z576,(R (R Z5614 u32 32) u96 96),Z576,Z576⟩,⟨(R u28 Z1403 28),(R Z7289 u44 44),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2696,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R u71 Z745 71),(R (R Z5814 u107 107) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1897,(R Z7687 u52 52),Z1897,Z1897⟩,(R u121 Z2957 121),(R (R Z4828 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,(R (R Z5102 u32 32) u96 96),Z288,Z288⟩,⟨Z1015,Z6923,Z1015,Z1015⟩,(R Z2210 u44 44),Z3583⟩,⟨⟨(R u65 Z431 65),(R (R Z5418 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,(R (R Z7168 u44 44) u52 52),Z1224,Z1224⟩,Z2507,Z3866⟩,⟨⟨Z615,(R (R Z5633 u32 32) u96 96),Z615,Z615⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7442 u52 52),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2764,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨Z795,Z6749,Z795,Z795⟩,⟨Z1963,Z7771,Z1963,Z1963⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4958,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z892 82),Z6830,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u71 Z2016 71),(R (R Z7828 u44 44) u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3376⟩,⟨⟨(R u71 Z324 71),(R (R Z5195 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,Z7017,Z1076,Z1076⟩,(R (R Z2345 u110 110) u125 125),Z3670⟩,⟨⟨(R Z490 u66 66),(R (R Z5479 u107 107) u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u121 Z1280 121),(R Z7234 u44 44),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2613,Z4030⟩,⟨⟨Z657,(R (R Z5723 u107 107) u124 124),Z657,Z657⟩,⟨(R u36 Z1723 36),Z7573,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2864,Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4986 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z6878 u44 44),Z940,Z940⟩,Z2072,Z3443⟩,⟨⟨(R u7 Z340 7),(R (R Z5342 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z7049 u44 44),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u63 Z2404 63),Z3780⟩,⟨⟨(R Z545 u107 107),(R (R Z5600 u32 32) u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1386,Z7265,Z1386,Z1386⟩,Z2652,Z4170⟩,⟨⟨(R u7 Z714 7),Z5763,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7659,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u128 Z2913 128),Z4741⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5027 u107 107) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z975 28),Z6898,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u46 Z2154 46),Z3521⟩,⟨⟨Z387,(R Z5387 u107 107),Z387,Z387⟩,⟨Z1186,Z7123,Z1186,Z1186⟩,(R (R Z2479 u44 44) u64 64),Z3829⟩,⟨⟨Z583,(R (R (R Z5619 u32 32) u96 96) u107 107),Z583,Z583⟩,⟨(R u28 Z1410 28),(R Z7366 u44 44),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R Z2716 u100 100) u124 124),(R Z4334 u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z5835 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1911,Z7707,Z1911,Z1911⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4832 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R (R Z5118 u32 32) u96 96) u107 107),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1044,Z6939,Z1044,Z1044⟩,Z2281,Z3594⟩,⟨⟨Z456,(R (R Z5433 u32 32) u96 96),Z456,Z456⟩,⟨Z1231,Z7191,Z1231,Z1231⟩,(R u57 Z2516 57),Z3881⟩,⟨⟨Z628,(R (R Z5638 u32 32) u96 96),Z628,Z628⟩,⟨Z1553,(R Z7457 u44 44),Z1553,Z1553⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4436 u32 32) u96 96) u107 107)⟩,⟨⟨(R Z805 u96 96),Z6756,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7785 u52 52),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4963,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z899 82),(R Z6837 u52 52),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u71 Z2022 71),(R Z7832 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385⟩,⟨⟨(R u71 Z328 71),(R (R Z5241 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R Z7027 u44 44),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,(R u62 (R u46 Z2354 46) 62),Z3716⟩,⟨⟨Z515,(R (R Z5514 u32 32) u96 96),Z515,Z515⟩,⟨(R u82 Z1322 82),Z7241,(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R Z2637 u52 52),Z4080⟩,⟨⟨Z680,Z5729,Z680,Z680⟩,⟨Z1755,(R Z7601 u44 44),Z1755,Z1755⟩,(R Z2875 u127 127),Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z948,Z6884,Z948,Z948⟩,(R Z2079 u100 100),Z3469⟩,⟨⟨(R u7 Z344 7),(R (R Z5346 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z7066 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u63 Z2420 63),Z3787⟩,⟨⟨Z551,(R (R Z5604 u32 32) u96 96),Z551,Z551⟩,⟨(R Z1390 u92 92),Z7271,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2658,Z4196⟩,⟨⟨(R u7 Z722 7),(R Z5777 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1831 36),(R Z7669 u44 44),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u128 Z2924 128),(R (R Z4771 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5040 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z997 82),Z6909,(R u82 Z997 82),(R u82 Z997 82)⟩,Z2171,Z3545⟩,⟨⟨(R u65 Z415 65),Z5398,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,Z7145,Z1205,Z1205⟩,(R u128 Z2488 128),Z3837⟩,⟨⟨(R Z593 u92 92),(R (R (R (R Z5623 u32 32) u96 96) u107 107) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1447,(R Z7392 u44 44),Z1447,Z1447⟩,Z2735,(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R Z779 u32 32),(R Z5864 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1923 u97 97),Z7717,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u57 Z3021 57),(R (R (R Z4836 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5122 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1053,Z6975,Z1053,Z1053⟩,(R (R (R Z2292 u100 100) u107 107) u124 124),Z3613⟩,⟨⟨Z467,(R (R Z5437 u32 32) u96 96),Z467,Z467⟩,⟨Z1235,Z7197,Z1235,Z1235⟩,(R u121 Z2542 121),Z3885⟩,⟨⟨Z635,(R (R Z5643 u32 32) u96 96),Z635,Z635⟩,⟨Z1591,Z7467,Z1591,Z1591⟩,(R u63 Z2827 63),(R (R Z4444 u32 32) u96 96)⟩,⟨⟨(R Z810 u96 96),Z6761,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u7 Z1986 7),(R Z7793 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3318,(R Z4919 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4944,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z6788,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u7 Z1995 7),(R Z7808 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351⟩,⟨⟨(R u7 Z316 7),(R Z5146 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1064,(R Z6988 u44 44),Z1064,Z1064⟩,(R u46 Z2299 46),Z3649⟩,⟨⟨Z476,Z5454,Z476,Z476⟩,⟨(R u121 Z1268 121),Z7216,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3990⟩,⟨⟨Z647,(R (R (R Z5650 u32 32) u96 96) u124 124),Z647,Z647⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7479 u44 44),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2848,(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4977 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 (R Z911 u66 66) 82),(R Z6854 u52 52),(R u82 (R Z911 u66 66) 82),(R u82 (R Z911 u66 66) 82)⟩,⟨(R u36 Z2042 36),(R Z7846 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3415⟩,⟨⟨(R u71 Z333 71),(R Z5301 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R Z7033 u44 44),Z1129,Z1129⟩,(R u62 (R u46 Z2364 46) 62),Z3756⟩,⟨⟨Z522,Z5543,Z522,Z522⟩,⟨(R u28 Z1349 28),Z7257,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2644,Z4108⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5745 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z7629 u44 44),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4642 u124 124)⟩⟩,⟨⟨⟨Z184,(R Z5010 u124 124),Z184,Z184⟩,⟨Z961,Z6890,Z961,Z961⟩,(R u57 Z2089 57),Z3498⟩,⟨⟨(R u71 Z365 71),Z5365,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R Z7080 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2449 u107 107),Z3806⟩,⟨⟨(R u28 Z563 28),(R (R Z5611 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1397 28),Z7286,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2664,(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R Z5800 u107 107) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1893,(R Z7682 u44 44),Z1893,Z1893⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4808⟩⟩,⟨⟨⟨Z269,(R (R Z5075 u32 32) u96 96),Z269,Z269⟩,⟨(R u82 Z1008 82),(R Z6915 u52 52),(R u82 Z1008 82),(R u82 Z1008 82)⟩,(R (R Z2188 u110 110) u122 122),Z3563⟩,⟨⟨(R u65 Z427 65),(R Z5410 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1215,Z7157,Z1215,Z1215⟩,(R u128 Z2499 128),Z3861⟩,⟨⟨(R Z598 u92 92),(R (R Z5629 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1485,Z7436,Z1485,Z1485⟩,Z2757,Z4408⟩,⟨⟨Z785,Z6731,Z785,Z785⟩,⟨Z1937,(R Z7729 u44 44),Z1937,Z1937⟩,(R u57 Z3032 57),(R Z4869 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4955,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z6809,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),(R Z7823 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3372⟩,⟨⟨(R u71 Z320 71),(R Z5157 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1073,Z7011,Z1073,Z1073⟩,Z2336,Z3658⟩,⟨⟨Z485,Z5466,Z485,Z485⟩,⟨(R u121 Z1276 121),Z7227,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u82 Z2596 82),Z4018⟩,⟨⟨Z652,Z5712,Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z7484 u44 44) u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2857,(R (R (R Z4462 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4983 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z6865 u44 44),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z2059,(R Z7852 u52 52),Z2059,Z2059⟩,Z3427⟩,⟨⟨(R u7 Z337 7),(R (R Z5327 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z7045,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u46 Z2370 46),Z3775⟩,⟨⟨(R Z541 u107 107),(R Z5570 u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1381,Z7262,Z1381,Z1381⟩,Z2648,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u7 Z707 7),(R (R Z5759 u107 107) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u107 107),Z7636,(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107)⟩,Z2910,(R Z4723 u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z5016,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z968,Z6895,Z968,Z968⟩,(R u121 Z2128 121),Z3505⟩,⟨⟨(R u71 Z369 71),Z5374,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z7119,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2453 u107 107) u127 127),Z3826⟩,⟨⟨Z577,(R (R (R Z5615 u32 32) u96 96) u124 124),Z577,Z577⟩,⟨(R u28 Z1404 28),Z7298,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2699,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u71 Z746 71),(R Z5821 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,(R Z7701 u44 44),Z1899,Z1899⟩,(R u121 Z2961 121),(R (R (R Z4829 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨Z289,Z5111,Z289,Z289⟩,⟨(R Z1021 u92 92),Z6927,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z2212 u44 44),Z3586⟩,⟨⟨Z436,Z5427,Z436,Z436⟩,⟨Z1227,(R Z7169 u44 44),Z1227,Z1227⟩,(R u57 Z2509 57),Z3868⟩,⟨⟨Z620,(R (R Z5634 u32 32) u96 96),Z620,Z620⟩,⟨(R (R Z1497 u94 94) u125 125),Z7453,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨Z797,Z6751,Z797,Z797⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7772 u44 44),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u63 Z3231 63),(R Z4887 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4959,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z894 82),Z6831,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u71 Z2018 71),(R Z7829 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3378⟩,⟨⟨(R u71 Z325 71),(R (R Z5209 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,(R Z7018 u44 44),Z1079,Z1079⟩,(R (R Z2346 u110 110) u125 125),Z3696⟩,⟨⟨Z493,Z5481,Z493,Z493⟩,⟨Z1288,Z7237,Z1288,Z1288⟩,Z2632,(R Z4044 u124 124)⟩,⟨⟨Z663,Z5725,Z663,Z663⟩,⟨(R u36 Z1724 36),Z7579,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R Z2872 u127 127),Z4528⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4987 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R (R Z6879 u44 44) u52 52),Z942,Z942⟩,Z2076,Z3446⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z7051 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u63 Z2407 63),Z3782⟩,⟨⟨Z546,(R (R Z5601 u32 32) u96 96),Z546,Z546⟩,⟨Z1387,Z7266,Z1387,Z1387⟩,Z2655,Z4172⟩,⟨⟨(R u7 Z716 7),(R Z5766 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1819 36),Z7662,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u128 Z2921 128),Z4743⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5029,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R Z6899 u52 52),Z976,Z976⟩,(R (R Z2160 u44 44) u58 58),Z3522⟩,⟨⟨(R u1 Z389 1),Z5393,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,(R Z7124 u44 44),Z1195,Z1195⟩,Z2485,Z3830⟩,⟨⟨Z585,(R (R (R Z5620 u32 32) u96 96) u107 107),Z585,Z585⟩,⟨(R u28 Z1414 28),Z7367,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R (R Z2717 u100 100) u124 124),Z4342⟩,⟨⟨Z754,(R Z5845 u124 124),Z754,Z754⟩,⟨(R Z1919 u97 97),(R Z7708 u44 44),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3018,(R (R Z4833 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z5119 u32 32) u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1046,Z6941,Z1046,Z1046⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3596⟩,⟨⟨Z460,(R (R (R Z5434 u32 32) u96 96) u107 107),Z460,Z460⟩,⟨(R Z1232 u96 96),Z7193,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u57 Z2518 57),Z3882⟩,⟨⟨Z629,(R (R Z5639 u32 32) u96 96),Z629,Z629⟩,⟨(R u63 Z1566 63),(R Z7459 u52 52),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2771 u125 125),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨(R Z807 u96 96),Z6757,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1977,(R Z7787 u44 44),Z1977,Z1977⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4964 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z901 82),Z6848,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u71 Z2023 71),(R Z7842 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386⟩,⟨⟨(R u71 Z329 71),(R (R Z5242 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u82 Z1103 82),Z7028,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u62 (R u46 Z2356 46) 62),Z3719⟩,⟨⟨Z517,(R (R Z5515 u32 32) u96 96),Z517,Z517⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7243,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R Z2638 u52 52),Z4084⟩,⟨⟨Z683,(R Z5730 u124 124),Z683,Z683⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R Z7603 u52 52),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,(R Z2876 u127 127),(R Z4584 u124 124)⟩⟩,⟨⟨⟨Z141,Z5005,Z141,Z141⟩,⟨Z950,Z6885,Z950,Z950⟩,(R Z2081 u100 100),Z3470⟩,⟨⟨(R u71 Z361 71),(R (R Z5347 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z7073,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2423,Z3789⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1391 u92 92),Z7273,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2660,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u7 Z723 7),Z5779,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z7672,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R Z2927 u118 118),(R (R Z4786 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5049 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z999 82),Z6910,(R u82 Z999 82),(R u82 Z999 82)⟩,Z2177,Z3546⟩,⟨⟨(R u65 Z418 65),(R Z5401 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u32 32),Z7149,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2489,Z3854⟩,⟨⟨Z594,(R (R Z5625 u32 32) u96 96),Z594,Z594⟩,⟨Z1461,(R (R Z7393 u44 44) u52 52),Z1461,Z1461⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨Z780,(R Z5866 u124 124),Z780,Z780⟩,⟨Z1924,(R Z7723 u44 44),Z1924,Z1924⟩,(R u57 Z3022 57),Z4852⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5123 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,Z6976,Z1054,Z1054⟩,(R (R (R Z2293 u100 100) u107 107) u124 124),Z3620⟩,⟨⟨Z469,(R (R Z5438 u32 32) u96 96),Z469,Z469⟩,⟨(R u57 Z1239 57),(R Z7198 u44 44),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2544 121),Z3886⟩,⟨⟨Z638,(R (R Z5644 u32 32) u96 96),Z638,Z638⟩,⟨(R Z1600 u96 96),Z7469,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u63 Z2830 63),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z6762 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),(R Z7796 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3322,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4945,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z6789 u44 44),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R Z7812 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353⟩,⟨⟨(R u7 Z317 7),Z5149,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1067,(R Z6990 u52 52),Z1067,Z1067⟩,(R u46 Z2304 46),Z3651⟩,⟨⟨Z478,Z5456,Z478,Z478⟩,⟨(R u121 Z1270 121),Z7218,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R Z3998 u32 32) u96 96)⟩,⟨⟨Z649,Z5709,Z649,Z649⟩,⟨(R Z1605 u127 127),Z7480,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2852,(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4980 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 (R Z913 u66 66) 82),Z6858,(R u82 (R Z913 u66 66) 82),(R u82 (R Z913 u66 66) 82)⟩,⟨(R u36 Z2047 36),(R (R Z7849 u44 44) u52 52),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3422⟩,⟨⟨Z334,(R Z5305 u124 124),Z334,Z334⟩,⟨(R u7 Z1132 7),(R Z7036 u52 52),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 (R u46 Z2365 46) 62),Z3757⟩,⟨⟨Z525,(R Z5549 u124 124),Z525,Z525⟩,⟨Z1358,Z7258,Z1358,Z1358⟩,Z2645,(R Z4116 u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5748 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1765,(R Z7632 u52 52),Z1765,Z1765⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5013,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z964,Z6892,Z964,Z964⟩,(R u57 Z2095 57),Z3500⟩,⟨⟨(R u71 Z366 71),Z5366,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z7111,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2450 u107 107) u127 127),Z3823⟩,⟨⟨Z573,(R (R Z5612 u32 32) u96 96),Z573,Z573⟩,⟨(R u28 Z1398 28),(R Z7287 u44 44),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2665,Z4270⟩,⟨⟨(R u71 Z740 71),(R (R Z5809 u107 107) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1894,(R (R Z7683 u44 44) u52 52),Z1894,Z1894⟩,(R u121 Z2955 121),(R (R Z4813 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5089 u32 32) u96 96),Z270,Z270⟩,⟨(R u82 Z1009 82),Z6916,(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z2207,Z3564⟩,⟨⟨(R u65 Z428 65),Z5412,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1220,(R Z7163 u44 44),Z1220,Z1220⟩,(R u128 Z2500 128),Z3862⟩,⟨⟨Z599,(R (R (R Z5630 u32 32) u96 96) u124 124),Z599,Z599⟩,⟨Z1487,Z7437,Z1487,Z1487⟩,Z2758,(R Z4416 u124 124)⟩,⟨⟨Z788,Z6733,Z788,Z788⟩,⟨Z1951,(R Z7732 u52 52),Z1951,Z1951⟩,(R u121 Z3059 121),(R (R Z4874 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4956,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z6816 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),(R Z7825 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373⟩,⟨⟨(R u71 Z321 71),Z5167,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1074,(R Z7012 u44 44),Z1074,Z1074⟩,(R (R Z2342 u110 110) u125 125),Z3661⟩,⟨⟨(R Z487 u66 66),(R Z5476 u107 107),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u121 Z1277 121),Z7231,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u82 Z2602 82),Z4020⟩,⟨⟨Z653,Z5714,Z653,Z653⟩,⟨Z1712,(R Z7485 u44 44),Z1712,Z1712⟩,Z2858,(R (R (R Z4464 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4984 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z6867 u52 52),Z917,Z917⟩,Z2070,Z3428⟩,⟨⟨(R u7 Z338 7),(R Z5338 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z7046,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2401,Z3776⟩,⟨⟨(R Z543 u107 107),(R Z5575 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1384,(R Z7263 u52 52),Z1384,Z1384⟩,Z2649,(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R u7 Z710 7),Z5761,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7638,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2911,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5018,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z6896,Z969,Z969⟩,(R (R Z2131 u97 97) u107 107),Z3506⟩,⟨⟨(R u71 Z370 71),Z5375,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1177,Z7120,Z1177,Z1177⟩,Z2454,Z3827⟩,⟨⟨Z579,(R (R (R Z5617 u32 32) u96 96) u107 107),Z579,Z579⟩,⟨(R u28 Z1408 28),Z7332,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2705,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),Z5828,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1900,(R Z7703 u52 52),Z1900,Z1900⟩,(R u121 Z2962 121),(R (R Z4830 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,(R (R Z5116 u32 32) u96 96),Z293,Z293⟩,⟨Z1023,Z6937,Z1023,Z1023⟩,(R Z2213 u44 44),Z3589⟩,⟨⟨Z440,(R Z5429 u124 124),Z440,Z440⟩,⟨(R Z1229 u96 96),Z7179,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u57 Z2512 57),Z3875⟩,⟨⟨Z625,(R (R Z5635 u32 32) u96 96),Z625,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),Z7454,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4432 u32 32) u96 96)⟩,⟨⟨Z799,Z6753,Z799,Z799⟩,⟨(R (R Z1974 u110 110) u118 118),Z7777,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4908 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4960,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z895 82),Z6832,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u71 Z2019 71),(R Z7830 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382⟩,⟨⟨(R u71 Z326 71),(R (R Z5237 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z7021,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,(R Z2347 u125 125),Z3710⟩,⟨⟨Z503,Z5488,Z503,Z503⟩,⟨(R u28 Z1291 28),Z7239,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2634 u52 52),(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u46 Z667 46),Z5726,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u36 Z1726 36),(R Z7586 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2873 u127 127),Z4560⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4988 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z6880 u44 44),Z943,Z943⟩,(R Z2077 u100 100),Z3447⟩,⟨⟨(R u7 Z342 7),(R (R Z5344 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z7052,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u63 Z2413 63),Z3784⟩,⟨⟨Z547,(R (R Z5602 u32 32) u96 96),Z547,Z547⟩,⟨(R Z1388 u92 92),Z7267,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2656,Z4176⟩,⟨⟨(R u7 Z719 7),Z5768,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1822 36),(R Z7663 u44 44),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u128 Z2922 128),(R (R Z4755 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5034 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z978 28),Z6900,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2164,Z3524⟩,⟨⟨(R u1 Z392 1),Z5394,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,(R Z7126 u52 52),Z1198,Z1198⟩,(R u128 Z2486 128),Z3833⟩,⟨⟨Z587,(R (R (R Z5621 u32 32) u96 96) u107 107),Z587,Z587⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z7373 u44 44),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,(R (R Z2718 u100 100) u124 124),Z4350⟩,⟨⟨Z758,(R Z5848 u124 124),Z758,Z758⟩,⟨(R Z1920 u97 97),Z7713,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4834 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z5120 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1049,(R Z6944 u52 52),Z1049,Z1049⟩,(R (R Z2290 u100 100) u107 107),Z3609⟩,⟨⟨Z461,(R (R Z5435 u32 32) u96 96),Z461,Z461⟩,⟨(R Z1233 u96 96),Z7194,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u121 Z2535 121),Z3883⟩,⟨⟨Z631,(R (R Z5640 u32 32) u96 96),Z631,Z631⟩,⟨(R Z1574 u32 32),(R Z7464 u44 44),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2825,(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R Z808 u96 96),Z6759,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1981 7),(R Z7791 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u128 (R u126 Z3304 126) 128),Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4966 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z903 82),Z6849,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2024,(R Z7843 u44 44),Z2024,Z2024⟩,Z3388⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u82 Z1108 82),Z7030,(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u62 (R u46 Z2358 46) 62),Z3722⟩,⟨⟨Z518,(R (R Z5516 u32 32) u96 96),Z518,Z518⟩,⟨Z1341,(R Z7244 u44 44),Z1341,Z1341⟩,Z2640,Z4092⟩,⟨⟨Z689,Z5732,Z689,Z689⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R Z7608 u44 44),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,(R Z2877 u127 127),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5006,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z952,Z6886,Z952,Z952⟩,(R Z2082 u100 100),Z3471⟩,⟨⟨(R u71 Z362 71),(R (R Z5348 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z7074,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2429,Z3801⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5608 u32 32) u96 96) u107 107),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1392 u92 92),(R Z7274 u44 44),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2661,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u7 Z725 7),(R Z5781 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z7678 u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,(R u57 Z2939 57),Z4792⟩⟩,⟨⟨⟨Z247,(R Z5052 u124 124),Z247,Z247⟩,⟨(R u82 Z1000 82),Z6911,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R (R Z2183 u110 110) u122 122),Z3547⟩,⟨⟨(R u65 Z421 65),(R Z5406 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),Z7151,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u128 Z2490 128),Z3858⟩,⟨⟨(R Z595 u92 92),(R (R Z5626 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7397 u52 52),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2741 u54 54) u61 61),Z4380⟩,⟨⟨(R Z781 u32 32),(R Z5869 u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1925,Z7726,Z1925,Z1925⟩,(R u63 (R u57 Z3029 57) 63),Z4856⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z5124 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1056,Z6983,Z1056,Z1056⟩,(R (R Z2294 u100 100) u124 124),Z3644⟩,⟨⟨Z470,(R (R Z5439 u32 32) u96 96),Z470,Z470⟩,⟨(R u57 Z1242 57),Z7199,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2548 121),Z3976⟩,⟨⟨Z641,(R (R (R Z5645 u32 32) u96 96) u124 124),Z641,Z641⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z7470 u44 44),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u63 Z2836 63),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z6784,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1990 7),(R Z7799 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3325,(R (R Z4939 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27575 ok27575)
