import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s34572 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117009265149542484) (lf 91264834371622) (lf 90117)) (node (lf 123708011454621) (lf 125356808634426) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035937878814244998) (lf 1130493676758532122) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007267) (lf 8781316788803793485836) (lf 2007267) (lf 2007267))) (node (node (lf 106507) (lf 864776896402423836) (lf 127555697705040) (lf 106507)) (node (lf 58827831861283) (lf 13690912844) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465227) (lf 134701315129382) (lf 5436465227) (lf 5436465227)) (node (lf 3285391) (lf 8781415872393642328084) (lf 3285391) (lf 3285391))) (node (node (lf 11879456905) (lf 13422362664) (lf 11879456905) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 15435874394) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107521051) (lf 16844980292) (lf 6107521051) (lf 6107521051)) (node (lf 3473717) (lf 1071957876451164182) (lf 3473717) (lf 3473717))) (node (node (lf 50029859659795) (lf 1035922480751755308) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685107357) (lf 1130493675819008012) (lf 12685107357) (lf 12685107357)) (node (lf 131407277777095) (lf 8560027915313891016712) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359103) (lf 972878685319921696) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597573) (lf 15033491552) (lf 891806190077001770) (lf 1597573)) (node (lf 11476983971) (lf 1008911876090413120) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 1130493677161185312) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023543) (lf 7969732107153134878732) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 954848888681562140) (lf 1044957172092174398) (lf 112711552868493)) (node (lf 24741897609229) (lf 136353133035596) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 1103509463463952426) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3162383) (lf 999907978860085268) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 123151745499176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 15301853284) (lf 1466515) (lf 1466515)) (node (lf 123160269275294) (lf 1130531063107223622) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260741) (lf 891795194960723990) (lf 3260741) (lf 3260741))) (node (node (lf 15944730714125) (lf 116554004594740) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 1103512759985618956) (lf 12819325087) (lf 12819325087)) (node (lf 66527500755045) (lf 7305703361494888349704) (lf 66527500755045) (lf 66527500755045)) (node (lf 94567328481320) (lf 972865486348484640) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1409392645) (lf 1032203) (lf 96762392510512) (lf 1409392645)) (node (lf 125355869642914) (lf 112163608428616) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044953874296258696) (lf 1130534359092019232) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 141303956185273) (lf 909828289194442764) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 647215) (lf 125354795368476) (lf 1071965570347958342) (lf 647215)) (node (lf 8707709976289488486564) (lf 1008922873220038740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098997070630109332) (lf 1103509463866605616) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3326231) (lf 7010483406417541988374) (lf 3326231) (lf 3326231))) (node (node (lf 1252047976952643590) (lf 1032232) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12013854871) (lf 1130491476527284232) (lf 12013854871) (lf 12013854871)) (node (lf 6913040483) (lf 134705074339928) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 7305631313796454940698) (lf 3342673) (lf 3342673))) (node (node (lf 4228128799) (lf 15301640244) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 1130512368053829652) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108541542600) (lf 122054918045704) (lf 128108541542600) (lf 128108541542600)) (node (lf 9060433972) (lf 7010555471708161441828) (lf 9060433972) (lf 9060433972)))) (node (node (node (lf 319495) (lf 774704906270769180) (lf 111063023042628) (lf 319495)) (node (lf 26940786663461) (lf 9150593976835685220424) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263322349706) (lf 1103500666968145956) (lf 113263322349706) (lf 113263322349706)) (node (lf 1941693) (lf 8560262104693537964044) (lf 1941693) (lf 1941693))) (node (node (lf 7600842271574581133446) (lf 11543085096) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 123153758814294) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 138004682702958) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457321) (lf 8781415873493153955862) (lf 3457321) (lf 3457321))) (node (node (lf 14563844233) (lf 116559775957036) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 1130512367248523272) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307766132901) (lf 7305586267904576503816) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309935) (lf 8560027928508030550048) (lf 3309935) (lf 3309935))) (node (node (lf 35736342749213) (lf 918836584605384762) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926090784102505085681668) (lf 134702523662358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826438324303) (lf 5534689831825006821388) (lf 69826438324303) (lf 69826438324303)) (node (lf 1035937874518523976) (lf 8781695104366632828964) (lf 1035937874518523976) (lf 1035937874518523976))))) (node (node (node (node (lf 155655) (lf 1106006) (lf 1044926379995037734) (lf 155655)) (node (lf 123708011454609) (lf 1116994970223198266) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453701) (lf 134702523695130) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023635) (lf 7305586270103599759372) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 7527172387765978988572) (lf 1071975470918910040) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 13690945612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1103509463195516966) (lf 7449731147) (lf 7449731147)) (node (lf 3178761) (lf 8781442893991406600212) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 1026932871938015272) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 1032282) (lf 106114751783085) (lf 106114751783085)) (node (lf 745549) (lf 16846143556) (lf 745549) (lf 745549)) (node (lf 3244351) (lf 7969849206241004863510) (lf 3244351) (lf 3244351))) (node (node (lf 85232590831888008332066826) (lf 136350985551916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1103478675124649996) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 747672309497905160) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539327) (lf 855771895499833376) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1204363) (lf 15301959780) (lf 855785096081817648) (lf 1204363)) (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 134702523744288) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523800679) (lf 828755799320117260) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552966797) (lf 9150539909450900865052) (lf 1044943972181000260) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 1026937269984608340) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5839167571) (lf 138001058758704) (lf 5839167571) (lf 5839167571)) (node (lf 3293455) (lf 972858889278717972) (lf 3293455) (lf 3293455))) (node (node (lf 10182981046450943836164) (lf 8456454184) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 169328347856916) (lf 1117019159881777254) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510223393) (lf 134705074225226) (lf 6510223393) (lf 6510223393)) (node (lf 3227975) (lf 909809593470238742) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 1117009263874179124) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 1130491477332590612) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500754985) (lf 101164197117960) (lf 66527500754985) (lf 66527500754985)) (node (lf 126450682626059) (lf 8781623044573571514400) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 4630683653) (lf 954848888546983964) (lf 891809488611885104) (lf 4630683653)) (node (lf 125355869642884) (lf 8265096218100487585864) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 1103478676735262756) (lf 58829979623499) (lf 58829979623499)) (node (lf 9445854497302812229816) (lf 1044936278015803404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302673) (lf 85770363551772) (lf 1044957172629045318) (lf 1302673)) (node (lf 8707709976289488437388) (lf 1035944470984310868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 138001461477438) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211553) (lf 7969714098252183502870) (lf 3211553) (lf 3211553))) (node (node (lf 10805764245) (lf 1116987273641361452) (lf 10805764245) (lf 10805764245)) (node (lf 855785096216887446) (lf 1130494775062216712) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15369789635) (lf 134705745477736) (lf 15369789635) (lf 15369789635)) (node (lf 3342681) (lf 828753601236353050) (lf 3342681) (lf 3342681))) (node (node (lf 10805829787) (lf 136347495776308) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 138003608666132) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801067) (lf 999907978054778888) (lf 61030076801067) (lf 61030076801067)) (node (lf 102263641784378) (lf 8560081973902582349860) (lf 102263641784378) (lf 102263641784378)))) (node (node (node (lf 1368199) (lf 85767947190300) (lf 127555697705028) (lf 1368199)) (node (lf 57727649128487) (lf 126457259802696) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996997) (lf 1103512761596231716) (lf 5167996997) (lf 5167996997)) (node (lf 210015244697662) (lf 828744804740546580) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 3288473613) (lf 426024) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 126452293746774) (lf 11745452199) (lf 11745452199)) (node (lf 12691900403601495457864) (lf 1130512370872401982) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3260715) (lf 7305703369191469744150) (lf 3260715) (lf 3260715))) (node (node (lf 14564139169) (lf 1116987273641639980) (lf 14564139169) (lf 14564139169)) (node (lf 1414162721943142426) (lf 1103500665089097736) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099008066820260004) (lf 7305604282303086018568) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391859) (lf 6494019613846566944800) (lf 3391859) (lf 3391859))) (node (node (lf 10625756967207516225564) (lf 112162668904506) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630279) (lf 137998776172566) (lf 1630279) (lf 1630279)) (node (lf 16040902862) (lf 6124985642184786214924) (lf 16040902862) (lf 16040902862)) (node (lf 1117002667811340360) (lf 7969786164642314584102) (lf 1117002667811340360) (lf 1117002667811340360))))) (node (node (node (node (lf 286739) (lf 126452897726554) (lf 828759099868315690) (lf 286739)) (node (lf 2885984291) (lf 109964048269376) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 1130512368456482842) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056371) (lf 6272586616372495335436) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 109961632350236) (lf 891817184522174526) (lf 1155085)) (node (lf 6862972516324592599178) (lf 123158993305676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 1130500274902138922) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 1044936278552674324) (lf 3293449) (lf 3293449))) (node (node (lf 10403094675) (lf 1008922871206674472) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 15033253984) (lf 97318457409680) (lf 97318457409680)) (node (lf 794653) (lf 138004682096708) (lf 794653) (lf 794653)) (node (lf 3375425) (lf 891795194289618966) (lf 3375425) (lf 3375425))) (node (node (lf 6862900449933387776138) (lf 105560230330420) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 1130507969470382092) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135805189808295) (lf 999890385868472328) (lf 135805189808295) (lf 135805189808295)) (node (lf 85770967089180) (lf 972865486348386336) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1597587) (lf 868359) (lf 972878686393663536) (lf 1597587)) (node (lf 29140078370853) (lf 12885770304) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906183) (lf 1130512368859136032) (lf 128107668906183) (lf 128107668906183)) (node (lf 2040055) (lf 828759097855049740) (lf 2040055) (lf 2040055))) (node (node (lf 7527046286980976582794) (lf 1026906483659063324) (lf 130849266335812) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 116556688965716) (lf 95119232770189) (lf 95119232770189)) (node (lf 116562394103954) (lf 138000521003056) (lf 116562394103954) (lf 116562394103954)) (node (lf 3227925) (lf 8781623037976501747732) (lf 3227925) (lf 3227925))) (node (node (lf 10537312389) (lf 1117015860944044072) (lf 10537312389) (lf 10537312389)) (node (lf 12416606359) (lf 16644030584) (lf 12416606359) (lf 12416606359)) (node (lf 123710025179297) (lf 134704670638160) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162443) (lf 1071939182068891670) (lf 3162443) (lf 3162443))) (node (node (lf 720662262378037388) (lf 126450683035700) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 1130494775867523092) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500509225) (lf 122058139828232) (lf 66527500509225) (lf 66527500509225)) (node (lf 1105960) (lf 7305658340891777351716) (lf 1105960) (lf 1105960)))) (node (node (node (lf 11074084997) (lf 10469310492) (lf 999917876343930928) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 109957203279944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 1130507971080994852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105595) (lf 1071933684510654476) (lf 2105595) (lf 2105595))) (node (node (lf 1433739) (lf 864785690750451752) (lf 1071975465952673872) (lf 1433739)) (node (lf 4228259887) (lf 14228111444) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 138002266783818) (lf 1777753) (lf 1777753)) (node (lf 3326241) (lf 6493992586751244533782) (lf 3326241) (lf 3326241))) (node (node (lf 12416458903) (lf 102266124582956) (lf 12416458903) (lf 12416458903)) (node (lf 1107989974287171734) (lf 1130500272620437512) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 1044936278955327514) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 7527136375461634375738) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1130488178931875862) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 122054918144008) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1116994971498381370) (lf 1071957877390688292) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 9740205138888510980100) (lf 10469408796) (lf 1044943977549987910) (lf 9740205138888510980100)) (node (lf 57727112224777) (lf 13422805064) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167947789) (lf 1130500274633703462) (lf 5167947789) (lf 5167947789)) (node (lf 17248821441) (lf 6272586620770541846548) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957257) (lf 12482723880) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 1032278) (lf 16040452263) (lf 16040452263)) (node (lf 136903762026697) (lf 1130522266477199422) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178801) (lf 8781442895090918227990) (lf 3178801) (lf 3178801))) (node (node (lf 972878685320429716) (lf 94565114265644) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015911211163) (lf 1103512759717183496) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029942616103) (lf 720650712538939400) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424633) (lf 792721499911225376) (lf 3424633) (lf 3424633))) (node (node (lf 10805829789) (lf 954865384040333370) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 137998776270870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407076245678) (lf 7010429357724455305228) (lf 131407076245678) (lf 131407076245678)) (node (lf 13691347020) (lf 891813892429758502) (lf 13691347020) (lf 13691347020))))) (node (node (node (node (lf 1106053) (lf 737291) (lf 122058140106794) (lf 1106053)) (node (lf 11208532131) (lf 954868681233039424) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 138003608715290) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224480056518695862450) (lf 720652911562194956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 8265060165114212745244) (lf 122058542022718) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 9150611993433217990732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998051014) (lf 1130514568553513002) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3244301) (lf 972858889278619668) (lf 3244301) (lf 3244301))) (node (node (lf 12013723795) (lf 1117009263874179112) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (node (lf 15034212558) (lf 1103500669249847366) (lf 15034212558) (lf 15034212558)) (node (lf 3547567) (lf 122055857569814) (lf 3547567) (lf 3547567))) (node (node (lf 837756402512576650) (lf 13422362676) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575611) (lf 137998105182220) (lf 12953575611) (lf 12953575611)) (node (lf 9076843046387410583718) (lf 765686708812726280) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1116978478555529244) (lf 891800692518862880) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 872488965) (lf 16644104312) (lf 7305766433879904206896) (lf 872488965)) (node (lf 55528894275589) (lf 12885934144) (lf 55528894275589) (lf 55528894275589)) (node (lf 127557845983430) (lf 1103500666699710496) (lf 127557845983430) (lf 127557845983430)) (node (lf 206716307161192) (lf 7969786150348663422988) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 253963) (lf 85770363420700) (lf 8781560015069509140550) (lf 253963)) (node (lf 130304007577741) (lf 14227816532) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973385237) (lf 134701986218032) (lf 5973385237) (lf 5973385237)) (node (lf 3211543) (lf 693636811356061718) (lf 3211543) (lf 3211543))) (node (node (lf 954848892909928580) (lf 15435874344) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577405095) (lf 1103464381204840456) (lf 16577405095) (lf 16577405095)) (node (lf 1153045214564909216) (lf 134705744511056) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211601) (lf 1044957169407819798) (lf 3211601) (lf 3211601))) (node (node (lf 846764701413179532) (lf 123152416636980) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933595545776) (lf 134702523645972) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608659657) (lf 891787497708224520) (lf 128108608659657) (lf 128108608659657)) (node (lf 11543863340) (lf 6494019616045590200356) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 738671712145571973) (lf 8486276978811053899804) (lf 972881985465417790) (lf 738671712145571973)) (node (lf 11745419427) (lf 1117002666804428872) (lf 11745419427) (lf 11745419427)) (node (lf 927853687049044106) (lf 1103492970386636836) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105581) (lf 972854491232206860) (lf 2105581) (lf 2105581))) (node (node (lf 1695879) (lf 1008900880973791272) (lf 1044957173837004888) (lf 1695879)) (node (lf 7449468971) (lf 8456454230) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348809) (lf 16443490488) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260711) (lf 999890386807996438) (lf 3260711) (lf 3260711))) (node (node (lf 14564139159) (lf 900814491930394668) (lf 14564139159) (lf 14564139159)) (node (lf 2039993) (lf 1130507969201946632) (lf 2039993) (lf 2039993)) (node (lf 13134550210374361710628) (lf 666607516205088776) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3228009) (lf 8781541976481743814682) (lf 3228009) (lf 3228009))) (node (node (lf 14966579351) (lf 105565599039546) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 1130494776001740822) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 8560262102494514708488) (lf 1957999) (lf 1957999)) (node (lf 1116998269764829248) (lf 8560199067492894195748) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 13490004101) (lf 8486340029205837201436) (lf 1044946176573243466) (lf 13490004101)) (node (lf 10920940892388331913224) (lf 954875278302806092) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 129756131049612) (lf 134701315031078) (lf 129756131049612) (lf 129756131049612)) (node (lf 3195139) (lf 8560027921910960783380) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 1116998268757737512) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 1117015860944044122) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272265) (lf 134703462531140) (lf 15101272265) (lf 15101272265)) (node (lf 3309873) (lf 101165136740374) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 1130485979237498892) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407277777123) (lf 828752500516749320) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539321) (lf 8781442900588476366880) (lf 3539321) (lf 3539321))) (node (node (lf 10805813393) (lf 12482986042) (lf 10805813393) (lf 10805813393)) (node (lf 127007083520195) (lf 138003608682518) (lf 127007083520195) (lf 127007083520195)) (node (lf 679987) (lf 666609716033650700) (lf 679987) (lf 679987)) (node (lf 1026937272333533268) (lf 122058140074022) (lf 1026937272333533268) (lf 1026937272333533268)))))) (node (node (node (node (node (lf 155653) (lf 116557293273172) (lf 972868784883269670) (lf 155653)) (node (lf 12953329809) (lf 1035930175990972474) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177416278150) (lf 1130494776270176282) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007219) (lf 5903633720499123699724) (lf 2007219) (lf 2007219))) (node (node (lf 221195) (lf 864776897476165660) (lf 130854232637520) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1008918473160212556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 137999850012710) (lf 5436465223) (lf 5436465223)) (node (lf 3318163) (lf 7010555462912068419604) (lf 3318163) (lf 3318163))) (node (node (lf 11879587985) (lf 954875276826345512) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 868442) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1558295504352788506) (lf 134704670638148) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522869) (lf 855766397136388118) (lf 3522869) (lf 3522869))) (node (node (lf 50031738740763) (lf 11543593004) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 1103473177566429196) (lf 12953559213) (lf 12953559213)) (node (lf 131407277777063) (lf 8781388844198808289288) (lf 131407277777063) (lf 131407277777063)) (node (lf 3383707) (lf 122058140024864) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204359) (lf 15033171979) (lf 8781541985277836836906) (lf 1204359)) (node (lf 12013854883) (lf 12885606464) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 1130494776672829472) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523817079) (lf 8560027917512914272268) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293049477) (lf 954848888949997596) (lf 108857020432452) (lf 95118293049477)) (node (lf 26941055082509) (lf 13691240524) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 1130531061228175402) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3211535) (lf 8781541973183208931348) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 126450683035688) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 15435907174) (lf 12550824099) (lf 12550824099)) (node (lf 14966964382) (lf 1103512763877933126) (lf 14966964382) (lf 14966964382)) (node (lf 3342661) (lf 7969885235038023893014) (lf 3342661) (lf 3342661))) (node (node (lf 18143888187405) (lf 116554273030196) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299262110) (lf 1130534357749841932) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273498697) (lf 792708306576998408) (lf 57731273498697) (lf 57731273498697)) (node (lf 109960223064104) (lf 122056528756768) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 2483134469) (lf 774704900767809564) (lf 972874282441408560) (lf 2483134469)) (node (lf 1026915284114751620) (lf 9150503904843137646664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127557845983368) (lf 1103473179177041956) (lf 127557845983368) (lf 127557845983368)) (node (lf 136904835801273) (lf 101164465651724) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 81605370723245044590002182) (lf 1035913683316555804) (lf 999917877820325958) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 125358553464916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098997070630109332) (lf 1130531061630828592) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195163) (lf 720658408315027478) (lf 3195163) (lf 3195163))) (node (node (lf 1252047977422446598) (lf 1008900880973856812) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12819161239) (lf 1103472077786349576) (lf 12819161239) (lf 12819161239)) (node (lf 7181475939) (lf 1103509466550960216) (lf 7181475939) (lf 7181475939)) (node (lf 3359063) (lf 720660608143589402) (lf 3359063) (lf 3359063))) (node (node (lf 2080595991) (lf 1117018059967332404) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1130514567077117972) (lf 1597507) (lf 1597507)) (node (lf 1117020816129425608) (lf 1044909887320522760) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 1105972) (lf 7305703376888051138596) (lf 1105972) (lf 1105972)))) (node (node (node (lf 581639) (lf 918820090991247388) (lf 12348686404) (lf 581639)) (node (lf 22542605918217) (lf 8486529204579442917448) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 134705073913892) (lf 1679437) (lf 1679437)) (node (lf 1153058959936815292) (lf 1044957168736731148) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1187857) (lf 1116987273641295912) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 15301640278) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 134702925643838) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522857) (lf 828759098526138390) (lf 3522857) (lf 3522857))) (node (node (lf 14564139157) (lf 9150539918246993887276) (lf 14564139157) (lf 14564139157)) (node (lf 32439015923739) (lf 1130514566271811592) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008067021611234) (lf 675614716265152520) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3342703) (lf 828753601639006240) (lf 3342703) (lf 3342703))) (node (node (lf 53330676293661) (lf 8265060181606887161914) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 138001058545686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438291535) (lf 5682263784414951669772) (lf 69826438291535) (lf 69826438291535)) (node (lf 13422362631) (lf 828755801064947750) (lf 13422362631) (lf 13422362631))))) (node (node (node (node (lf 155659) (lf 704523) (lf 1071947978161913894) (lf 155659)) (node (lf 8265006124671624773776) (lf 102263037968442) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166964805) (lf 138001058578458) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 7453160222693544607756) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 7822320292945868685340) (lf 127558248497256) (lf 1269899)) (node (lf 102816082665643) (lf 1117004865827717196) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 1103512761730449446) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 101165002424340) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 13690830888) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 125359358771296) (lf 106114751766673) (lf 106114751766673)) (node (lf 745501) (lf 134705744511044) (lf 745501) (lf 745501)) (node (lf 3277119) (lf 999903580947726358) (lf 3277119) (lf 3277119))) (node (node (lf 85232590957989897477251082) (lf 11543756844) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956091) (lf 1130500272888872972) (lf 69823350956091) (lf 69823350956091)) (node (lf 127008828350631) (lf 7305658325498614562824) (lf 127008828350631) (lf 127008828350631)) (node (lf 9060024331) (lf 999903581618815008) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1335435) (lf 15436144742) (lf 101166881472560) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1026926275271098432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 138001058627616) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523800663) (lf 7453250294686092181516) (lf 8523800663) (lf 8523800663))) (node (node (lf 6346382602072256233604) (lf 85767947468828) (lf 1071965570347876420) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 116555346788436) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1103486374122078256) (lf 6107619411) (lf 6107619411)) (node (lf 3326223) (lf 1071938082557263892) (lf 3326223) (lf 3326223))) (node (node (lf 10182981059645083369476) (lf 1026943867054456872) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387137825643986964) (lf 16643981418) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287299617) (lf 138003609108554) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 8781559988681230073878) (lf 3260743) (lf 3260743))) (node (node (lf 86322065875085) (lf 116556688949300) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 1103472078591655956) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500738633) (lf 891813890416492552) (lf 66527500738633) (lf 66527500738633)) (node (lf 126453166161960) (lf 1044957170078908448) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 4630814725) (lf 85767678656540) (lf 7969885249331675054128) (lf 4630814725)) (node (lf 1368103) (lf 954873079279550536) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1130500274499485732) (lf 58829979639883) (lf 58829979639883)) (node (lf 9187586568371679461560) (lf 891789696731480076) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1433745) (lf 136349911810076) (lf 1071967769371213898) (lf 1433745)) (node (lf 1433647) (lf 14227947604) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 16443179076) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244321) (lf 999887088273063958) (lf 3244321) (lf 3244321))) (node (node (lf 10134659209) (lf 7084387488397454164012) (lf 10134659209) (lf 10134659209)) (node (lf 1107989974287270054) (lf 1103475376321282056) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15369789603) (lf 138004683014254) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 999892586099720218) (lf 3391835) (lf 3391835))) (node (node (lf 10805829783) (lf 8456585268) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1103509461987557396) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 8560181037701221892104) (lf 61030076604459) (lf 61030076604459)) (node (lf 102263641817146) (lf 909828290805055524) (lf 102263641817146) (lf 102263641817146)))) (node (node (node (lf 1630343) (lf 1008892084880834588) (lf 108863999836230) (lf 1630343)) (node (lf 57727112241161) (lf 13422641224) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 1130534359360454692) (lf 42336231399437) (lf 42336231399437)) (node (lf 210015244632126) (lf 7010438369321756573716) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 5435957261) (lf 136347495333928) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 868438) (lf 12819226795) (lf 12819226795)) (node (lf 12691900407449987481672) (lf 1130514569895690302) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3309867) (lf 792716003158392854) (lf 3309867) (lf 3309867))) (node (node (lf 14564139145) (lf 94566456410156) (lf 14564139145) (lf 14564139145)) (node (lf 105016045559979) (lf 138003608567816) (lf 105016045559979) (lf 105016045559979)) (node (lf 1099008067021611172) (lf 693629114774667272) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3252619) (lf 8781415878990712094752) (lf 3252619) (lf 3252619))) (node (node (lf 87046201075363972919820304) (lf 918836587021303866) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 47834058006599) (lf 1103490770423824406) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040902830) (lf 6272559594774731063308) (lf 16040902830) (lf 16040902830)) (node (lf 109960223506504) (lf 8560081975002093977638) (lf 109960223506504) (lf 109960223506504))))) (node (node (node (node (lf 548883) (lf 9060565082) (lf 7010555475006696325162) (lf 548883)) (node (lf 2886000675) (lf 112163071557696) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 1130514567479771162) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859795) (lf 6272613637970259607564) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 7822338307344378200092) (lf 1071961172301348926) (lf 42334217805837)) (node (lf 783720904639398026) (lf 9150593979034708475980) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 138001058709546) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 8781505944386189901844) (lf 3326217) (lf 3326217))) (node (node (lf 12013707411) (lf 1026937269984591912) (lf 12013707411) (lf 12013707411)) (node (lf 105564995960976) (lf 123153758896224) (lf 105564995960976) (lf 105564995960976)) (node (lf 696397) (lf 1130514570432561222) (lf 696397) (lf 696397)) (node (lf 3408193) (lf 909809593067536406) (lf 3408193) (lf 3408193))) (node (node (lf 711654513434574986) (lf 12885426228) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251527134608856825886) (lf 1103490769752735756) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076870068535266394310) (lf 8560036922513145774088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 85771235967004) (lf 122056528658464) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1597603) (lf 1106026) (lf 122058140155952) (lf 1597603)) (node (lf 55528357437477) (lf 1116998268758081600) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125705) (lf 1130514567882424352) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023655) (lf 7010555458514021908492) (lf 2023655) (lf 2023655))) (node (node (lf 7527046286980775231620) (lf 85769021243420) (lf 122060286918724) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 1008922871206723668) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 1103490772168654896) (lf 1744981) (lf 1744981)) (node (lf 3277077) (lf 1044957169273602068) (lf 3277077) (lf 3277077))) (node (node (lf 14295474325) (lf 15301640232) (lf 14295474325) (lf 14295474325)) (node (lf 12819308711) (lf 1103458883646619656) (lf 12819308711) (lf 12819308711)) (node (lf 141302345490593) (lf 138003205521488) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195211) (lf 999917874599100438) (lf 3195211) (lf 3195211))) (node (node (lf 846764701413228692) (lf 737332) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691323553) (lf 1130496974890811412) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282196222757368004680) (lf 1044936277747367944) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 327691) (lf 7969741127546529169444) (lf 327691) (lf 327691)))) (node (node (node (lf 10000375941) (lf 774704901304713244) (lf 8560262124484747264048) (lf 10000375941)) (node (lf 10847144904496058220550) (lf 1008916274136924232) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291233317385855918090) (lf 134701180813348) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056429) (lf 891789697402585100) (lf 2056429) (lf 2056429))) (node (node (lf 1695883) (lf 954857684640038952) (lf 127558247841872) (lf 1695883)) (node (lf 7449485359) (lf 125351037190230) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 16443179088) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 828752501456273430) (lf 3162407) (lf 3162407))) (node (node (lf 14563942551) (lf 864785693569187884) (lf 14563942551) (lf 14563942551)) (node (lf 1107989973884518550) (lf 134702523547656) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 57731139018789) (lf 630578719186059272) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391845) (lf 999903581216161818) (lf 3391845) (lf 3391845))) (node (node (lf 12819095707) (lf 7822284280641524072506) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1130491477466808342) (lf 15235375299) (lf 15235375299)) (node (lf 15906676941) (lf 1044909887320621064) (lf 15906676941) (lf 15906676941)) (node (lf 918839882200645639) (lf 891802890871013412) (lf 918839882200645639) (lf 918839882200645639)))) (node (node (node (lf 79791760605864921497911300) (lf 7527109337371195686940) (lf 1071965575314260038) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 954875277229064268) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 134702523793446) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303889002688) (lf 6272613642368306118676) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3288604689) (lf 1116994970222805032) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1026943867054456922) (lf 16040583343) (lf 16040583343)) (node (lf 14564368585) (lf 138003609010238) (lf 14564368585) (lf 14564368585)) (node (lf 3211569) (lf 855785094336987158) (lf 3211569) (lf 3211569))) (node (node (lf 972878684649324680) (lf 11543461932) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 102816351084699) (lf 1130534357481406472) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273252903) (lf 7969714090555602108424) (lf 57731273252903) (lf 57731273252903)) (node (lf 3449251) (lf 7305703374689027883040) (lf 3449251) (lf 3449251))) (node (node (lf 106113677910173) (lf 1008908577555562554) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821732469624815622) (lf 1103500666028621846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974947) (lf 666609715228344332) (lf 974947) (lf 974947)) (node (lf 1117004867103031372) (lf 909828290939273254) (lf 1117004867103031372) (lf 1117004867103031372))))) (node (node (node (node (lf 1138821) (lf 1138778) (lf 1044936280029069354) (lf 1138821)) (node (lf 11476967587) (lf 116561118134336) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 1130531060154433562) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040053) (lf 999887087601975308) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017453136196747268) (lf 8412634117704157593628) (lf 999917877283455038) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 138000118448170) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260685) (lf 1071938082557165588) (lf 3260685) (lf 3260685))) (node (node (lf 14161207443) (lf 6040502312) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 15301689444) (lf 3557187603) (lf 3557187603)) (node (lf 123160269275294) (lf 134705074192454) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178821) (lf 1044917583901917206) (lf 3178821) (lf 3178821))) (node (node (lf 1286173) (lf 112156226453556) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 1103500665357533196) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266164902) (lf 999892584891760648) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1116978478823964700) (lf 7969885240535582031904) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1409359877) (lf 16643981323) (lf 855780691592855600) (lf 1409359877)) (node (lf 125905692565667) (lf 7822338331533634011208) (lf 125905692565667) (lf 125905692565667)) (node (lf 118760746303624) (lf 134705073881120) (lf 118760746303624) (lf 118760746303624)) (node (lf 206716307161176) (lf 8781442889593360089100) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 253959) (lf 123155772080156) (lf 972886377069412422) (lf 253959)) (node (lf 103915460010125) (lf 8412724220483030745172) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 138000521101360) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227927) (lf 999883789738131478) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 868392) (lf 1237015) (lf 1237015)) (node (lf 16577405079) (lf 1130485978969063432) (lf 16577405079) (lf 16577405079)) (node (lf 140752589668512) (lf 138004279394384) (lf 140752589668512) (lf 140752589668512)) (node (lf 3244369) (lf 1071978767172091926) (lf 3244369) (lf 3244369))) (node (node (lf 1302559) (lf 15033172020) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545760) (lf 138001058529300) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835915977) (lf 909801896486141960) (lf 136904835915977) (lf 136904835915977)) (node (lf 1116987274916986924) (lf 828755800930730020) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1105927) (lf 774704904928591900) (lf 122058542874686) (lf 1105927)) (node (lf 15503515811) (lf 109958277054536) (lf 15503515811) (lf 15503515811)) (node (lf 927853687049044106) (lf 1130514568150859812) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105533) (lf 122055186579468) (lf 2105533) (lf 2105533))) (node (node (lf 1433759) (lf 1026915279751708712) (lf 1071978771601277016) (lf 1433759)) (node (lf 4228243495) (lf 1026943867054456918) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 16846143672) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 6494019608349008805910) (lf 3309863) (lf 3309863))) (node (node (lf 10805747849) (lf 918828889097732140) (lf 10805747849) (lf 10805747849)) (node (lf 16711688377) (lf 134699301765128) (lf 16711688377) (lf 16711688377)) (node (lf 1603336999258325028) (lf 7305577260705321746440) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309929) (lf 999917874867535898) (lf 3309929) (lf 3309929))) (node (node (lf 14966841503) (lf 864793391492759610) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 1130496975025029142) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438324327) (lf 1044957168468295688) (lf 69826438324327) (lf 69826438324327)) (node (lf 918844280247222279) (lf 1044925280483409956) (lf 918844280247222279) (lf 918844280247222279)))) (node (node (node (lf 13490069641) (lf 837755299711893532) (lf 1071967774337515594) (lf 13490069641)) (node (lf 1400875) (lf 116561923440716) (lf 1400875) (lf 1400875)) (node (lf 129756131049612) (lf 1103490771497566246) (lf 129756131049612) (lf 129756131049612)) (node (lf 3219847) (lf 828753600833699860) (lf 3219847) (lf 3219847))) (node (node (lf 10805715085) (lf 918844280247222312) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622121) (lf 123153758814298) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950553) (lf 138001997414468) (lf 16711950553) (lf 16711950553)) (node (lf 3375413) (lf 972878684648833046) (lf 3375413) (lf 3375413))) (node (node (lf 32437539397651) (lf 125355869110316) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227823600260169882) (lf 1130488178260787212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108608643271) (lf 738665110243147784) (lf 128108608643271) (lf 128108608643271)) (node (lf 3187075) (lf 101165807730720) (lf 3187075) (lf 3187075))) (node (node (lf 12953329821) (lf 102263037837370) (lf 12953329821) (lf 12953329821)) (node (lf 127007486189767) (lf 1103509462121775126) (lf 127007486189767) (lf 127007486189767)) (node (lf 1666396739890462770) (lf 7969660049559096819724) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1035944471588290644) (lf 1044936279760633894) (lf 1035944471588290644) (lf 1035944471588290644)))))) (node (node (node (node (node (lf 286725) (lf 123154362794070) (lf 891803991053746214) (lf 286725)) (node (lf 15100813457) (lf 126456320278586) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 1130496975293464602) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 6493929530858903093260) (lf 2056439) (lf 2056439))) (node (node (lf 352267) (lf 105563585773596) (lf 122060287705176) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1026932871938129996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 1103500667102363686) (lf 7449747535) (lf 7449747535)) (node (lf 3350935) (lf 792714902841458708) (lf 3350935) (lf 3350935))) (node (node (lf 792721505079361672) (lf 112156226453544) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11215908654132681342992) (lf 8456585306) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 794715) (lf 138003205521476) (lf 794715) (lf 794715)) (node (lf 3359035) (lf 7305766419586253045782) (lf 3359035) (lf 3359035))) (node (node (lf 50031738707987) (lf 1116987273641803820) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559197) (lf 1130494775330652172) (lf 12953559197) (lf 12953559197)) (node (lf 135805324288199) (lf 6494001586253917896712) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408255) (lf 1044936279357980704) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1335431) (lf 1117015861950873696) (lf 909820588586516522) (lf 1335431)) (node (lf 15235080355) (lf 1116998268757917760) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1130496975696117792) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147495) (lf 828753600296828940) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 8265096193911231774748) (lf 972886377069330500) (lf 112710479093893)) (node (lf 1351106279510458404) (lf 116554273046612) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396644407632368042000) (lf 1130534359763107882) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3244303) (lf 909808493958610964) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 7114276904) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 136354877866086) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 1130534361642156102) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 999907978994302998) (lf 3162439) (lf 3162439))) (node (node (lf 2214830093) (lf 1008922871206674484) (lf 2214830093) (lf 2214830093)) (node (lf 1581121) (lf 1130485979774369812) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 7969786148149640167432) (lf 57731273498665) (lf 57731273498665)) (node (lf 116557292929064) (lf 1071944679627030560) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 4630618117) (lf 85765396955164) (lf 1044931877553078320) (lf 4630618117)) (node (lf 125355399856260) (lf 954873077937373256) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 1130494776941264932) (lf 1663051) (lf 1663051)) (node (lf 9445854497302812360920) (lf 972878683977744396) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1187979) (lf 126454307012636) (lf 8560262136579375169606) (lf 1187979)) (node (lf 8707709976289488486540) (lf 9150611997831264501844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134154714497172) (lf 1103512762401538096) (lf 134154714497172) (lf 134154714497172)) (node (lf 3244315) (lf 7305631311597431685142) (lf 3244315) (lf 3244315))) (node (node (lf 10256777031044682629126) (lf 94565113954348) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577454231) (lf 1130493675550572552) (lf 16577454231) (lf 16577454231)) (node (lf 7181492323) (lf 1103512765085892696) (lf 7181492323) (lf 7181492323)) (node (lf 3178841) (lf 8781370839695903424538) (lf 3178841) (lf 3178841))) (node (node (lf 4228112411) (lf 15435874356) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 137998642053140) (lf 4765294659) (lf 4765294659)) (node (lf 136355080093896) (lf 891787498379329544) (lf 136355080093896) (lf 136355080093896)) (node (lf 136348502523956) (lf 7453277329477995986980) (lf 136348502523956) (lf 136348502523956)))) (node (node (node (lf 1122439) (lf 954848888547082268) (lf 118759604551748) (lf 1122439)) (node (lf 57727112241189) (lf 125357748158536) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921925) (lf 138003608797220) (lf 44535388921925) (lf 44535388921925)) (node (lf 210015244697710) (lf 5903633724897170210836) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1140957193) (lf 94566456066088) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 1117018059967332438) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769417) (lf 138001460527166) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 7010555464011580047382) (lf 3195179) (lf 3195179))) (node (node (lf 12416458889) (lf 1035922479141011500) (lf 12416458889) (lf 12416458889)) (node (lf 1414164371814629418) (lf 134699301863432) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003074085041039229092) (lf 999881589775319048) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3482023) (lf 747685504442744864) (lf 3482023) (lf 3482023))) (node (node (lf 10625612834976808796176) (lf 8486421110491804434490) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681115941660810297348) (lf 1130507970141470742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13503516619794991923246) (lf 5903624713299868942348) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 13422878792) (lf 828759099599880230) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 286731) (lf 136348502523990) (lf 999917875672842278) (lf 286731)) (node (lf 1335331) (lf 12483280954) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1130507970409906202) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056419) (lf 675616915288408076) (lf 2056419) (lf 2056419))) (node (node (lf 1400971) (lf 900805693421453340) (lf 130856783380590) (lf 1400971)) (node (lf 102815948431523) (lf 112158642487372) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 1130534359494672422) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 101165002522644) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 116554004594728) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 9150612004428334268512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 794709) (lf 138004279394372) (lf 794709) (lf 794709)) (node (lf 3309887) (lf 8560145016600784257046) (lf 3309887) (lf 3309887))) (node (node (lf 85232590957989897410068490) (lf 102261695397940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 134702523580428) (lf 69823350956063) (lf 69823350956063)) (node (lf 135805726941383) (lf 747672310303211528) (lf 135805726941383) (lf 135805726941383)) (node (lf 105562176487435) (lf 891800691847757856) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 1597579) (lf 15435874315) (lf 909828291610361904) (lf 1597579)) (node (lf 1351717) (lf 125357211287616) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1130507970812559392) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798679) (lf 7969759128750899150860) (lf 7986798679) (lf 7986798679))) (node (node (lf 7526974222789667537028) (lf 1026906483659030556) (lf 118753162035268) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 14227783764) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1130507971886301232) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 999917874464882708) (lf 3178773) (lf 3178773))) (node (node (lf 14295408787) (lf 123152416636968) (lf 14295408787) (lf 14295408787)) (node (lf 169328347742228) (lf 1032298) (lf 169328347742228) (lf 169328347742228)) (node (lf 1585320401054597152) (lf 1103509465611436106) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293511) (lf 972859988790345750) (lf 3293511) (lf 3293511))) (node (node (lf 88521223348365) (lf 704564) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 1130493676355878932) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500738601) (lf 101164197216264) (lf 66527500738601) (lf 66527500738601)) (node (lf 9329000488) (lf 6494001601647080685604) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 9463472261) (lf 85767947091996) (lf 999907980739133488) (lf 9463472261)) (node (lf 56628003282983) (lf 116561655005256) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979607107) (lf 134702523777060) (lf 58829979607107) (lf 58829979607107)) (node (lf 9445854496202495295672) (lf 972854491232108556) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1695889) (lf 10470015004) (lf 8560262138778398425162) (lf 1695889)) (node (lf 3288719403) (lf 1117009263874359380) (lf 3288719403) (lf 3288719403)) (node (lf 12618104419557713788998) (lf 134703463465030) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3277089) (lf 8560009908611962896406) (lf 3277089) (lf 3277089))) (node (node (lf 12416376981) (lf 837764094731173932) (lf 12416376981) (lf 12416376981)) (node (lf 1107989974287270038) (lf 1130496974085505032) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15504007363) (lf 1103512766159634536) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 8781415875692177211418) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 16643981364) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 1130531059751780372) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 999910177078067208) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 102263910383674) (lf 122058140057636) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 1122313) (lf 1026906483658752028) (lf 972886383511928902) (lf 1122313)) (node (lf 26940786647049) (lf 1117002666804592712) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436448837) (lf 1130496976098770982) (lf 5436448837) (lf 5436448837)) (node (lf 17249018081) (lf 999881590580625428) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214731785) (lf 102260621656104) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 136347495776342) (lf 16040452267) (lf 16040452267)) (node (lf 123709622493385) (lf 138001460625470) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391789) (lf 7969786155846221561878) (lf 3391789) (lf 3391789))) (node (node (lf 828750302433935496) (lf 1008900880974168108) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276715) (lf 1103509461182251016) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892455) (lf 720650711733633032) (lf 1892455) (lf 1892455)) (node (lf 3375481) (lf 828759099197227040) (lf 3375481) (lf 3375481))) (node (node (lf 10625756967207516225552) (lf 954865381355978810) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 1130512368188047382) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040706222) (lf 6493920523659648335884) (lf 16040706222) (lf 16040706222)) (node (lf 112159514902604) (lf 855785095410728998) (lf 112159514902604) (lf 112159514902604))))) (node (node (node (node (lf 548899) (lf 737287) (lf 7305703380186586021930) (lf 548899)) (node (lf 3422871587) (lf 954868679890862144) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 137999044706330) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859763) (lf 6493974566855176880140) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 918820091662532636) (lf 7969885257028256448574) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 1008918475173527628) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714439) (lf 1130507971483648042) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 891794094777991188) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 116555346772008) (lf 14161191059) (lf 14161191059)) (node (lf 105564995944592) (lf 136354475212896) (lf 105564995944592) (lf 105564995944592)) (node (lf 696349) (lf 134703462613062) (lf 696349) (lf 696349)) (node (lf 3440961) (lf 82468741349398) (lf 3440961) (lf 3440961))) (node (node (lf 837756402579759242) (lf 105561572507700) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 11732696719620923834398) (lf 1130512367516958732) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9076870068535266394278) (lf 8781397851398063046664) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 10469212171) (lf 1044923081460056096) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 7158066364012550996100) (lf 1138794) (lf 1044936280431722544) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 105561572851776) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 134700912476192) (lf 128106595147913) (lf 128106595147913)) (node (lf 2039929) (lf 792710504794947596) (lf 2039929) (lf 2039929))) (node (node (lf 253969) (lf 10469720092) (lf 1044953867785797700) (lf 253969)) (node (lf 97318390243469) (lf 1026937269984641108) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933397) (lf 1130512369932877872) (lf 5704933397) (lf 5704933397)) (node (lf 3326229) (lf 5903651740395191353366) (lf 3326229) (lf 3326229))) (node (node (lf 14295408773) (lf 1117018059967332392) (lf 14295408773) (lf 14295408773)) (node (lf 12819308695) (lf 1130480481410842632) (lf 12819308695) (lf 12819308695)) (node (lf 140752589668568) (lf 16443490384) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244363) (lf 8560262110191096102934) (lf 3244363) (lf 3244363))) (node (node (lf 846764701413228684) (lf 8456454196) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115288670369) (lf 1103478675661520916) (lf 106115288670369) (lf 106115288670369)) (node (lf 13282196222757367775272) (lf 855758700554993672) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 1138728) (lf 8560036937906308562980) (lf 1138728) (lf 1138728)))) (node (node (node (lf 11074117765) (lf 7822194192156302082076) (lf 8781623053369664536624) (lf 11074117765)) (node (lf 10847144907794660253702) (lf 109958277021768) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291233317385788735498) (lf 1103490771363348516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056381) (lf 7969885229540465754124) (lf 2056381) (lf 2056381))) (node (node (lf 1302663) (lf 94563771711528) (lf 130856782774352) (lf 1302663)) (node (lf 3154468903) (lf 7114276950) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 16845832272) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211559) (lf 8560027923010472411158) (lf 3211559) (lf 3211559))) (node (node (lf 12416376969) (lf 900814489514475564) (lf 12416376969) (lf 12416376969)) (node (lf 1581241) (lf 138001058430984) (lf 1581241) (lf 1581241)) (node (lf 1603338648727339076) (lf 7305541231908302716936) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457381) (lf 891797393312874522) (lf 3457381) (lf 3457381))) (node (node (lf 14966579355) (lf 864793389076840506) (lf 14966579355) (lf 14966579355)) (node (lf 1017928978064261315) (lf 1103472078725873686) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15906676909) (lf 1071931485487497224) (lf 15906676909) (lf 15906676909)) (node (lf 105562176667712) (lf 1044925280483311652) (lf 105562176667712) (lf 105562176667712)))) (node (node (node (lf 9740205152082650513412) (lf 837755298638151708) (lf 111063023091786) (lf 9740205152082650513412)) (node (lf 10920940892388331929636) (lf 8265096220299510841420) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15839371466) (lf 138001058676774) (lf 15839371466) (lf 15839371466)) (node (lf 3162371) (lf 8781370836397368541204) (lf 3162371) (lf 3162371))) (node (node (lf 5436088337) (lf 102263037575208) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 123152416637018) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711885013) (lf 1103509464806129726) (lf 16711885013) (lf 16711885013)) (node (lf 3244337) (lf 101165136642070) (lf 3244337) (lf 3244337))) (node (node (lf 972878685320429704) (lf 8412724198492798189612) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224227824150620029098) (lf 1103463281961631756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029808136231) (lf 6125057697579801018376) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473785) (lf 7969786161343779700768) (lf 3473785) (lf 3473785))) (node (node (lf 123705863954589) (lf 1035930175722438714) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768226848774) (lf 1130522263792844822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974899) (lf 7305577262904345001996) (lf 974899) (lf 974899)) (node (lf 116557292945492) (lf 101166210482214) (lf 116557292945492) (lf 116557292945492))))) (node (node (node (node (lf 1204357) (lf 136348770959450) (lf 8781505956480817807402) (lf 1204357)) (node (lf 12013838499) (lf 9150539929242110165056) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 1130534358689366042) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007269) (lf 8781370831999322030092) (lf 2007269) (lf 2007269))) (node (node (lf 95118293082253) (lf 918820093004709916) (lf 8560262132181328658494) (lf 95118293082253)) (node (lf 26941055131685) (lf 13691076684) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 1130522265135022122) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293453) (lf 891794095449096212) (lf 3293453) (lf 3293453))) (node (node (lf 12013756563) (lf 123151745466408) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 125352782151780) (lf 1532083) (lf 1532083)) (node (lf 15034212510) (lf 138003609075782) (lf 15034212510) (lf 15034212510)) (node (lf 3195205) (lf 1071939182068793366) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236565) (lf 1008918473160097844) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 138003608600588) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 828759097586614280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 94560953106439) (lf 999907979665391648) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 2483101701) (lf 16644137080) (lf 7969849220534656024624) (lf 2483101701)) (node (lf 125905692565637) (lf 918844281186779208) (lf 125905692565637) (lf 125905692565637)) (node (lf 127556839325832) (lf 138003608764448) (lf 127556839325832) (lf 127556839325832)) (node (lf 206716307046488) (lf 101164465553420) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 385055) (lf 9150593952646429409308) (lf 122059078893638) (lf 385055)) (node (lf 130303739076749) (lf 123159530176596) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704818709) (lf 1103500667773452336) (lf 5704818709) (lf 5704818709)) (node (lf 3277079) (lf 6493974572352735019030) (lf 3277079) (lf 3277079))) (node (node (lf 1252017190627065862) (lf 136347495776296) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819259559) (lf 1130488177992351752) (lf 12819259559) (lf 12819259559)) (node (lf 140752589619360) (lf 134706147213392) (lf 140752589619360) (lf 140752589619360)) (node (lf 3260753) (lf 6272613645666841002010) (lf 3260753) (lf 3260753))) (node (node (lf 2214846491) (lf 1117015860944044084) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 1130507970007253012) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835899593) (lf 74772159954952) (lf 136904835899593) (lf 136904835899593)) (node (lf 102263641554996) (lf 7969759141945038684196) (lf 102263641554996) (lf 102263641554996)))) (node (node (node (lf 73735) (lf 94568469331996) (lf 1071961177267748926) (lf 73735)) (node (lf 15503581351) (lf 13422510152) (lf 15503581351) (lf 15503581351)) (node (lf 113263389532298) (lf 134701180911652) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007277) (lf 1071933684510752780) (lf 2007277) (lf 2007277))) (node (node (lf 1695903) (lf 1035922479140667432) (lf 8781695132953935151192) (lf 1695903)) (node (lf 7449468967) (lf 15033172054) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 134705745166440) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326247) (lf 7010528442413815775254) (lf 3326247) (lf 3326247))) (node (node (lf 12416458901) (lf 112161729380396) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 137997836648456) (lf 1531963) (lf 1531963)) (node (lf 1603338648727093284) (lf 666607517010395144) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391851) (lf 1071978767440527386) (lf 3391851) (lf 3391851))) (node (node (lf 8191210140627843104918) (lf 8486403096093294919738) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 1103478675795738646) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076833871) (lf 1071978766232567816) (lf 61030076833871) (lf 61030076833871)) (node (lf 109960223178824) (lf 999917875538624548) (lf 109960223178824) (lf 109960223178824)))) (node (node (node (lf 900799099506311300) (lf 102265050841116) (lf 118759604551760) (lf 900799099506311300)) (node (lf 58827831877675) (lf 9150539935839179931724) (lf 58827831877675) (lf 58827831877675)) (node (lf 15839371404) (lf 1130512369261789222) (lf 15839371404) (lf 15839371404)) (node (lf 3227907) (lf 999890386673778708) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 954873077803057192) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 15301640282) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885001) (lf 134703730999364) (lf 16711885001) (lf 16711885001)) (node (lf 3391797) (lf 122058139942934) (lf 3391797) (lf 3391797))) (node (node (lf 50029725442067) (lf 9150611975841031946284) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559227) (lf 1130491476795719692) (lf 12953559227) (lf 12953559227)) (node (lf 128108608643239) (lf 7305649318299359805448) (lf 128108608643239) (lf 128108608643239)) (node (lf 3219847) (lf 909828290536620064) (lf 3219847) (lf 3219847))) (node (node (lf 15100813469) (lf 123157785346106) (lf 15100813469) (lf 15100813469)) (node (lf 927851487757353094) (lf 1130534358420930582) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023669) (lf 999880490532110348) (lf 2023669) (lf 2023669)) (node (lf 14228185172) (lf 1071957877524906022) (lf 14228185172) (lf 14228185172)))))) (node (node (node (node (node (lf 548869) (lf 126452897726550) (lf 7969885243834116915238) (lf 548869)) (node (lf 15101075617) (lf 12483117114) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 1130500273828397082) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 675616914483101708) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 864776898818342940) (lf 1044953873154637912) (lf 614411)) (node (lf 90068884532267570048622602) (lf 112157300310092) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 138003608813606) (lf 5302214727) (lf 5302214727)) (node (lf 3383707) (lf 7305703368091958116372) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 1008918473160097832) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681310224) (lf 16643981402) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 745557) (lf 16443490372) (lf 745557) (lf 745557)) (node (lf 3391803) (lf 855766397941694486) (lf 3391803) (lf 3391803))) (node (node (lf 85231410240267290920763402) (lf 94566456573996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 1130496974353940492) (lf 12684992669) (lf 12684992669)) (node (lf 128108608413863) (lf 828753600028393480) (lf 128108608413863) (lf 128108608413863)) (node (lf 3441023) (lf 7305766425083811184672) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597575) (lf 15301927012) (lf 8781623050071129653290) (lf 1597575)) (node (lf 12013887651) (lf 12885639232) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 1130500274231050272) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147479) (lf 6494019602851450667020) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552835717) (lf 116558702215196) (lf 122059078811716) (lf 112711552835717)) (node (lf 1351106279510458380) (lf 1008922871206690900) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728595) (lf 134702523875376) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 8781559987581718446100) (lf 3260687) (lf 3260687))) (node (node (lf 10182836931262867980292) (lf 737320) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 169328347856932) (lf 15436071014) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510288977) (lf 138002265931850) (lf 6510288977) (lf 6510288977)) (node (lf 3211591) (lf 8781541974282720559126) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 14227767348) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 1130488178797658132) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755017) (lf 8560081958509419560968) (lf 66527500755017) (lf 66527500755017)) (node (lf 9060401192) (lf 999917875270189088) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 2483200005) (lf 918820090991149084) (lf 1071953475719954480) (lf 2483200005)) (node (lf 1026915284114751620) (lf 954873078205808712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 1130496975964553252) (lf 50032947060803) (lf 50032947060803)) (node (lf 9445854497302812360888) (lf 122058139861004) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187975) (lf 10469851164) (lf 8781623065464292442182) (lf 1187975)) (node (lf 8707709974640019669132) (lf 126458065109076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134154915848340) (lf 1130534360165761072) (lf 134154915848340) (lf 134154915848340)) (node (lf 3178785) (lf 720658409120333846) (lf 3178785) (lf 3178785))) (node (node (lf 1237139) (lf 11543150636) (lf 1237139) (lf 1237139)) (node (lf 16577257623) (lf 1103473177297993736) (lf 16577257623) (lf 16577257623)) (node (lf 15504023779) (lf 1130534362850115672) (lf 15504023779) (lf 15504023779)) (node (lf 3277145) (lf 6493992588950267789338) (lf 3277145) (lf 3277145))) (node (node (lf 4228112407) (lf 868404) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1103500665894404116) (lf 5033730115) (lf 5033730115)) (node (lf 136355080077512) (lf 7969885227341442498568) (lf 136355080077512) (lf 136355080077512)) (node (lf 136348770959412) (lf 7969786163542802956324) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 1237127) (lf 85767678754844) (lf 14899675204) (lf 1237127)) (node (lf 26940786663433) (lf 9150611991234194735176) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 1103509463061299236) (lf 44535388921869) (lf 44535388921869)) (node (lf 1720444884563640382) (lf 6493929535256949604372) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214731789) (lf 123151745187880) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 15435874390) (lf 16040468655) (lf 16040468655)) (node (lf 12691792317210438565960) (lf 1103490773108179006) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244331) (lf 792716002353086486) (lf 3244331) (lf 3244331))) (node (node (lf 14563942537) (lf 11543429164) (lf 14563942537) (lf 14563942537)) (node (lf 1414164371814629402) (lf 137997836746760) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1099005867797004452) (lf 693629113969360904) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359091) (lf 999890387479085088) (lf 3359091) (lf 3359091))) (node (node (lf 10625756950164884652048) (lf 918836585679126586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926681115943860034904068) (lf 134700241289238) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13503584176538181550126) (lf 6051198665889813790732) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 13422911560) (lf 7305703377987562766374) (lf 13422911560) (lf 13422911560))))) (node (node (node (node (lf 548875) (lf 123154631229530) (lf 8781695105466144456742) (lf 548875)) (node (lf 2617548835) (lf 7527172407557188288576) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 137999044608026) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056403) (lf 8781325796003048243212) (lf 2056403) (lf 2056403))) (node (node (lf 1663115) (lf 900805694495195164) (lf 1071984267011932264) (lf 1663115)) (node (lf 102816082649251) (lf 8412724216084984234060) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 1103478677137915946) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 122058139926548) (lf 3260681) (lf 3260681))) (node (node (lf 10134659219) (lf 116554273030184) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 126458870415456) (lf 105564995961004) (lf 105564995961004)) (node (lf 794701) (lf 134706147213380) (lf 794701) (lf 794701)) (node (lf 3350935) (lf 8781505945485701529622) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 12482723892) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705567) (lf 138001058463756) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407143297191) (lf 7969741112153366380552) (lf 131407143297191) (lf 131407143297191)) (node (lf 1105931) (lf 87966299488288) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1335443) (lf 15436177510) (lf 101166881570864) (lf 1335443)) (node (lf 29140078338083) (lf 126456722931776) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333745161) (lf 137999447261216) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712130791) (lf 8781415867995595816972) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046280383705464964) (lf 1008892084881145884) (lf 127550328799300) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 1117009263874195540) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 134701986119728) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 8560262109091584475156) (lf 3195157) (lf 3195157))) (node (node (lf 117108525670547) (lf 15033172008) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416606375) (lf 136347898544234) (lf 12416606375) (lf 12416606375)) (node (lf 141302345490649) (lf 1130534361910591562) (lf 141302345490649) (lf 141302345490649)) (node (lf 3342663) (lf 122055857668118) (lf 3342663) (lf 3342663))) (node (node (lf 103914654638221) (lf 136347495612468) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 1103473178103300116) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139051561) (lf 972878683709308936) (lf 57731139051561) (lf 57731139051561)) (node (lf 327687) (lf 828753601907441700) (lf 327687) (lf 327687)))) (node (node (node (lf 10000343173) (lf 1026906483658653724) (lf 8781541988576371720240) (lf 10000343173)) (node (lf 10846892702916925472774) (lf 9150539933640156676168) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99739700883462732043010058) (lf 138001058660388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056379) (lf 1044912086343778316) (lf 2056379) (lf 2056379))) (node (node (lf 1302667) (lf 837764092583575592) (lf 1044953867785797712) (lf 1302667)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (node (lf 12618104419557713788950) (lf 138001998348358) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293473) (lf 8781370837496880168982) (lf 3293473) (lf 3293473))) (node (node (lf 10805764233) (lf 837764095804915756) (lf 10805764233) (lf 10805764233)) (node (lf 1107986675349635222) (lf 1103478674856214536) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15504007331) (lf 1130534363923857512) (lf 15504007331) (lf 15504007331)) (node (lf 3490145) (lf 7305703371390492999706) (lf 3490145) (lf 3490145))) (node (node (lf 14966595743) (lf 1032244) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 1130534358286712852) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098538) (lf 972852292208951304) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 12483387450) (lf 1044936279626416164) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 9740061023700435124228) (lf 85769020932124) (lf 122059079745606) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 136352864600136) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 1103478676869480486) (lf 44535388872717) (lf 44535388872717)) (node (lf 17249018049) (lf 8559964871516177481748) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288473609) (lf 102261695397928) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 16643981398) (lf 12819226791) (lf 12819226791)) (node (lf 15101272277) (lf 1103500668712976446) (lf 15101272277) (lf 15101272277)) (node (lf 3440941) (lf 8560081966206000955414) (lf 3440941) (lf 3440941))) (node (node (lf 972865490509791368) (lf 1035922479141044268) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911276699) (lf 1130531058946473992) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029942616135) (lf 7305631303900850290696) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408249) (lf 7010555469509138186272) (lf 3408249) (lf 3408249))) (node (node (lf 10625756967207516209168) (lf 116560715481146) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 98530627489893313900199942) (lf 1130514567211335702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407076245678) (lf 828743704692031500) (lf 131407076245678) (lf 131407076245678)) (node (lf 1008918476045942860) (lf 101166210383910) (lf 1008918476045942860) (lf 1008918476045942860))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1106010) (lf 7969786166841337839658) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 954868680159297600) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745223) (lf 1130522264061280282) (lf 57730333745223) (lf 57730333745223)) (node (lf 1728691) (lf 7305631306099873546252) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 918820091930968092) (lf 8781541996272953114686) (lf 81000833945388945089052676)) (node (lf 837764100167843978) (lf 125358016593996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040845519) (lf 1130512369530224682) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 81369229721620) (lf 3195149) (lf 3195149))) (node (node (lf 10403111059) (lf 14227767336) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 15033417824) (lf 1466419) (lf 1466419)) (node (lf 630813) (lf 138001997496390) (lf 630813) (lf 630813)) (node (lf 3522881) (lf 972859988790247446) (lf 3522881) (lf 3522881))) (node (node (lf 837755303000948874) (lf 109957203165236) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11732696719070832476190) (lf 1130514566540247052) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 8781695141208057757862) (lf 765686708007419912) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 10470121500) (lf 1071944679626932256) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1089541) (lf 136348770959466) (lf 1071957878195994672) (lf 1089541)) (node (lf 55528894341157) (lf 136352327729216) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107668906121) (lf 137999447359520) (lf 128107668906121) (lf 128107668906121)) (node (lf 1693419988264484952) (lf 7305703363693911605260) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 647185) (lf 1116978477548650524) (lf 127558247841860) (lf 647185)) (node (lf 130304007577765) (lf 116555346821204) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973385285) (lf 1130514568956166192) (lf 5973385285) (lf 5973385285)) (node (lf 3162391) (lf 7010456384819777716246) (lf 3162391) (lf 3162391))) (node (node (lf 117108525670533) (lf 125352782102568) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416508055) (lf 1130484879457419272) (lf 12416508055) (lf 12416508055)) (node (lf 123709958062240) (lf 16846143568) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178833) (lf 8781623039076013375510) (lf 3178833) (lf 3178833))) (node (node (lf 846763051944411276) (lf 1026943867054456884) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7121298999747529801888) (lf 1130500273425743892) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136904835916005) (lf 855758701360300040) (lf 136904835916005) (lf 136904835916005)) (node (lf 94567328989228) (lf 8781397866791225835556) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 11074183301) (lf 8412490002516081475612) (lf 1044957171152650288) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 13422477384) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 1130512369127571492) (lf 113813212455107) (lf 113813212455107)) (node (lf 2105589) (lf 8781541968785162420236) (lf 2105589) (lf 2105589))) (node (node (lf 1433735) (lf 94564040146984) (lf 1071984262045827152) (lf 1433735)) (node (lf 4228243499) (lf 737366) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 134704671424600) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943))) (node (node (lf 14563860617) (lf 109962706092076) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 1103486371437723656) (lf 16711688377) (lf 16711688377)) (node (lf 1603338648727339044) (lf 630578719991365640) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359079) (lf 891797393983979546) (lf 3359079) (lf 3359079))) (node (node (lf 12819095703) (lf 864793390150582330) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150531) (lf 1130493676490096662) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906480301) (lf 999917873659576328) (lf 15906480301) (lf 15906480301)) (node (lf 105560230330375) (lf 891802891542118436) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 9740205152083120300038) (lf 8264979100320919928860) (lf 122059348181066) (lf 9740205152083120300038)) (node (lf 10920940888539839889416) (lf 8412670172889455689804) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13758972044) (lf 1130507971215212582) (lf 13758972044) (lf 13758972044)) (node (lf 3187075) (lf 828752501322055700) (lf 3187075) (lf 3187075))) (node (node (lf 5436219409) (lf 12885426216) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 15033172058) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 1130534361105285182) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260721) (lf 891813891356016662) (lf 3260721) (lf 3260721))) (node (node (lf 972878685320413320) (lf 1008900881645305900) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9224227824150620029082) (lf 1130484879725854732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798918) (lf 6493992579054663139336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506553) (lf 999895885037305888) (lf 3506553) (lf 3506553))) (node (node (lf 12953329823) (lf 102261695660090) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768159698950) (lf 134705073799190) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 7453151215494289850380) (lf 811059) (lf 811059)) (node (lf 1008922873824018516) (lf 972878685722574886) (lf 1008922873824018516) (lf 1008922873824018516))))) (node (node (node (node (lf 1335429) (lf 9060728922) (lf 1071950177185071146) (lf 1335429)) (node (lf 15235063971) (lf 954868682575216704) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 1103472079396962336) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007253) (lf 6493992581253686394892) (lf 2007253) (lf 2007253))) (node (node (lf 112710479126669) (lf 112160655638556) (lf 8781623061066245931070) (lf 112710479126669)) (node (lf 26941055131661) (lf 1117004865827848268) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 138003608846378) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326221) (lf 7969885233938512265236) (lf 3326221) (lf 3326221))) (node (node (lf 14161240211) (lf 704552) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 136354743648356) (lf 1466531) (lf 1466531)) (node (lf 123160269275294) (lf 1103509465343000646) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227973) (lf 7453376400973216923670) (lf 3227973) (lf 3227973))) (node (node (lf 18143888236557) (lf 13690830900) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 1103509461450686476) (lf 12819325103) (lf 12819325103)) (node (lf 1908841) (lf 792708305771692040) (lf 1908841) (lf 1908841)) (node (lf 94560953106443) (lf 8781541979780278698016) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 4630585349) (lf 1106046) (lf 891809487940780080) (lf 4630585349)) (node (lf 94569074278532) (lf 8412634141893413404744) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874296258696) (lf 1103509462792863776) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 141303956185305) (lf 891813890684928012) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 647199) (lf 1008892086894460956) (lf 1044943972181082182) (lf 647199)) (node (lf 6936768500368374268044) (lf 9150593983432754987092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134154915848402) (lf 138003608895536) (lf 134154915848402) (lf 134154915848402)) (node (lf 3293463) (lf 828750302432985110) (lf 3293463) (lf 3293463))) (node (node (lf 10256777031044682629126) (lf 16643981352) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819259543) (lf 1103469878763061256) (lf 12819259543) (lf 12819259543)) (node (lf 1859683) (lf 138004682096720) (lf 1859683) (lf 1859683)) (node (lf 3293521) (lf 7010483408616565243930) (lf 3293521) (lf 3293521))) (node (node (lf 2214846487) (lf 123153758814260) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933327044768) (lf 1103490770289606676) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136355080093924) (lf 972852292208853000) (lf 136355080093924) (lf 136355080093924)) (node (lf 105562176487476) (lf 828759099465662500) (lf 105562176487476) (lf 105562176487476)))) (node (node (node (lf 188423) (lf 9150359765465805717532) (lf 108863999754308) (lf 188423)) (node (lf 1035923583015338118) (lf 123158724870216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112163810721930) (lf 137999715794980) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007229) (lf 999917873928011788) (lf 2007229) (lf 2007229))) (node (node (lf 1695919) (lf 94565113888808) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1117015860944044118) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332425) (lf 138004280049768) (lf 53332287332425) (lf 53332287332425)) (node (lf 3408169) (lf 765694405394120726) (lf 3408169) (lf 3408169))) (node (node (lf 12416360585) (lf 954857686116761644) (lf 12416360585) (lf 12416360585)) (node (lf 34638576115755) (lf 1103490769484300296) (lf 34638576115755) (lf 34638576115755)) (node (lf 128108474425509) (lf 675614715459846152) (lf 128108474425509) (lf 128108474425509)) (node (lf 3285391) (lf 828752502127362080) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 109963645616186) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1130500273559961622) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076833839) (lf 8781695088973470040072) (lf 61030076833839) (lf 61030076833839)) (node (lf 1026930675263766600) (lf 1044957170347343908) (lf 1026930675263766600) (lf 1026930675263766600)))) (node (node (node (lf 1138699) (lf 837755301054070812) (lf 14899675216) (lf 1138699)) (node (lf 58827831894059) (lf 112156226535500) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 1130514568285077542) (lf 1695823) (lf 1695823)) (node (lf 3252619) (lf 6494019607249497178132) (lf 3252619) (lf 3252619))) (node (node (lf 10805715081) (lf 1026930672914726952) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 126450951569498) (lf 35737416605713) (lf 35737416605713)) (node (lf 1117015867454554312) (lf 16442327108) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424565) (lf 1044936278686892054) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 126455380754476) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 1103472078054785036) (lf 12685107373) (lf 12685107373)) (node (lf 135805726957799) (lf 7969732104954111623176) (lf 135805726957799) (lf 135805726957799)) (node (lf 3416479) (lf 101165807829024) (lf 3416479) (lf 3416479))) (node (node (lf 123705863938193) (lf 1026922976736215098) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 1130491477735243802) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056437) (lf 8559955859918876213260) (lf 2056437) (lf 2056437)) (node (lf 1117009264881107028) (lf 891803990382641190) (lf 1117009264881107028) (lf 1117009264881107028)))))))
set_option maxRecDepth 524288 in
private def p34572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46dc180803b074a2f3c1d1815d05de0d3a8dcc1a9232146de02e814900de00ec5e751b3a2fa31040b28ce0a31f16e4122517d919e092415a8cc7230603cc8d980df05de32340308ce1066a2ff43ce813d0d6e19dc36381e70a4a45f28bacc8d119e092415a8cc704ce0ac46528213059a463c8ba51278602449c12751b58ef61b4a8d9c1df119e092415a86550ca2193c1d18355078146c63be86c2919f09248d782e50c9e233c13f83a2919f092446791af8caa194c32782c50592023417591aaa353092432a86530c9e031406480cb07460c2c8d482c5235b0b248d5c21b053146a6124864f0192032c1d1830b198e0e9406680c50536195432880a101f603e422e8d3f18820f045b98d2f23060ccc02e8087191a0b3c133916aa34f123c29151a58ef61c928d1c6c30efa1a8a8d0c1cd0c9e0b941d983a284930924670519f8cee1b1c0f351638caa19443279162a33b193c1d180e1074a11fc8cdc1e52333030c8cbd16d0d8d4646327918b811606528b4d169033e02245d1517b8c2218140338069069d0926327917b0762092466383af0746032418643b18c9e07341d883a284931e846528249053a31ac14f8ba300aa0224166917b0c9e31048c1919516e646440cd80ab0192065419a8333183a2ff4646810d0426462a8c8c27f059a193c1d18333074a4644646519580aa022432a80f9047e02ac017815f0366464e0e988d4a323099c079918303ca1b3434086f7060d45ee06580d10f42329412482e5198e0a74635829f1746015405582ef191a084c16580db066a45ec5fe518f80c2093c36986770d1203bc8c1918b000601ba8bdc055047e00bc46a8c1d038604348bd918b02be2dca8c5c06104ce04f412791858d7a1d7c36c517b983a04340e180610caa2f3c0d9816516e600ec13380ef22b304f4037910f8d6e26063bd86888d5f1b242bbc77d0d5d09264c08ce1075e331c1248577048231ac13083331919260613f864f074609242bb82ef05ca32346638261048231aa467c3af19c11e86327808d22f51e76083810d130119ae047910e85031a0c36d4249849209fe0ed8d4a8493456446f864f119e1e848c28ca504fe0a042bb897b0a861e743cf88d711ca092430886050712462c1d182ef05ca32341a78cc7049e1b5c33f86a50cd6030c07980ef188205945b9466b889619ac2e6918d8f0a1d763bf875ca31733841d288df0c9e233c3d09185194a09fc3ce879f04920ebc6639189a2d634fa8c3c6db01861a0c35451738c9e45ca8c2c64f22f70bac14a4249a2f630740e191748483090400f8248a2f7460c62081bb017202d42bb897b0c9e022c0ca8199034e066c0d4801d005e041c5e78ba30082025434b86990cf619fc37986b122f6090c6358235024d45ee8c18c41037602f405a864f22f60e8c1d283b30602331a8c1c1bb0c9e06f40df8c1d17fa46060459172817702f405d917f8426093a8bec51f1a9545ee0dd917981be45de2918d4aa2eb45645fe5173822e06628b8c30122df030c378916d8ef61a828b5c0f706021bc433b86a1018612042419164a2d3066c0ce819f179e2e8c8b3c05301554596692912b1a5d457603291648aef457432886050bfe15dc1ac86468aef45742bb864319c145764b2915d1311459632a86510c9e01f40b581670192458e065810122bf0f041d1515d871215dc268859f1316188c333896ba1ce18da2bbc6530c1a17fc2b1915d0aee25ac2db89571a8e194c30685ff22be349403584010ad245860108033047d457e2058d10a2bb15dc4c4498191aa30724b5c9650b7a26224b2c6530c1a17fc2b14577a2b215da4acc60f0bfe12fa46ac64f0d0f022c0cc4577a2b6351c306860507122ff42bb8d4f0b2a1a1c2648d4b1a4a076c3abc4930a451a1e4b285a911a915de5fe8d470b3e43ac4c3915d12b216e44c085450c4a18e43b686870eae15dc264896aa2bb351c26e896aa1d7188c875515b866633828acc33519c1455e30f84bea283450438242238446089430c51558c3613c42dd8644a2a7027c23e51518c4619a289fd13f0e09453e3b7914d8efe1bf28a5c6770e6e127a8a4c6310c3619bc1ab8648a28f087c01a51458d0e1c428a1c78122831e0c37d513f8f061db23a1c7830e8544f63b986fea2770e14331513985d60a4289bc2e9052544d62e98474a267187425f421d843a086c892513186ee4494046821b05d60a4a897c21b055e0a42896c493221111661e58458a257023c24683cb08c11936336864ca2530c0c893c6d30ef61bc21bcc64f06fe0de2892c64f06f1448e06480cd0a35448603586190b16101288fc3830cc5447603583fca2371cac88cc75f0d79445e1ff857b8af6161430c511581a6036401a421f843a087c30c511380d612341fe5111811e2dac887c48f08c1443603586450c5e1012885c49701c139b67568e6d09923a82884c1cf0a35441e337864ca20b18bc3255103818e0354105510180ca040403e50ff82060ed418950fd85ce17ba22cc08f091a116228ec6510a79146628e80dd0a3143ee1c38662a1f30bb414a50f784420a4287ac63921e7155c878c76f0ea71dfc3a950ef8c2e18240e881d3069943b631185990b3a167c2ec90eb8c7243a633390e78eda43963c18780a1c7047c0c950e1a1c22b7655e84d715b9438626d84e11559437e25684af0069) (ReplayFast.packedGroup 6 0x497664c912b192d496e03082d3236d45d604682eb0c9e0a641069174a4b3084c92bc57504ad49563b586d6a4a704f45ed525181de03a459a524f81de48dc2e58b62a49b09841338b44a4970a8c14f8c46a493195400e804d00a2013c8c991af16fa06d46108ba917fe068415182611085490e365923d8ed61a32918cb6322562d828f8c06104ce48c25ecc335041247c4921827f17b248f40dd81bf0386308c60183b1011623548dc80df05d600c48d78b8518da118414f8c7f0b96260a8f8c64f00fe020c0428c0318da074c8f8524381e6490c611523d84122f6402f827f248a0b4c06186a50cfe1aec91e924780be04f2922c489091631fc8958c7c828b017c06191c30289490e0778165169148f6083810d247949062918c86a47f03dc0615141864e45041b3523da326300a91dd12b1a2d48e607980ef168148de3d080f301de30940b28b4c8de71e840e988d502222ecc8c8819b05a646e45c38041012a1bcc34b5235837e070c5ff46f38de60c0a919c29d170148c601d806ea45f1bf4193522d8c2218141d8834ea45731fc2ba8d12a4531df434b5227a2de0c0a912cc03182615d48958c10a447345c3ab8d36a4430154055521f81861a9433f86d704a948763be86e4a43708041e0521980c247ca90bc1831409485663f8b6323e603bc8945213837a067c061809724231a843bd8694a41f022402680aaa41b19540a7920b829606ca392c655009a013c0db467780721a0c03982510d12005433b872507e14746244848b1a251a1639780c30d0a1aaa341c6d30db619dc34186890e5a4742904c6a50185481e8e482d30c9e472c6028c97169a122c5808a050306481606186a10d4a19dc33f86890e5247468e88072a407030c1f886a524031dac39451ff85620a528fec6db0e9a1cb28fdc06100c631f28fcc08505a6193c8fc848516462c04502827d06061bc433b86a10da6030c8f98183180547e66418d1723e6122c36d86830e5a0fc41e491a71a4d47de1068298a3eb0cd466d51f3842609428f8c8d505d647be0178298a3db0184327824f22fe083464891eb85d60a628f4d1b9184d479e244848b23cb32dc8958cb4a2e7022c8b951e392fe260c2ed898a919f44ac68e4209919e46bc3d083330412324a8eec485193532a6083810d23263012104c33305de1954328864f04120f048ee83a2841332a413f88cf066646bc177864f039a0e8c1a18209171d478649d827d11e1477e037800302791ede07b848523ad08265f1806923be070c02f80e9053e0e9416c80850f6e0824070847f23ad082606682090a3e336a3dbc08f0f6e172c66851df981607ec8c846f38efa1bca654c3331951233e19988cf23bb076c66d51dba386030a8eccce1018547563b586baa39f28e451885db145d470e35d876b0d49338634086a6919f0bbc4678ce10432015404484bf00d209fc32a86510c9e0e8c07083a507820d0c8dc91c30536472c12f91d5195211fc034860d0c0a473c2c983fb00fa2f8c02f91d8a39f086403491cf17c6017c23f91d985a647248ebc0c30d520c1437cc6830df147565f181c31815474e0e18bf8a3a3001c1f851cfa31e01f28e6c5cb17dd472e04180851809472607b80ef16cd470e10c918380aa08fa670c2ef011212fc034827f0caa1944327918307460e941998343119e0f0407091b919c2470c6498be31952302c16c81c3010611fc02f917101ee33528e3cc0503862f6a8e1cca92386313a8e2c089035a459a8e1c29d1925351e3bd86b699c30ccc6a3804d19c1470611a8946a37f017c01e80ed237b01bc8d4c0c322db45b4344518383b645f61998cdaa2bf03cc07b8c36a2b70ccc6494d478caa194c1778089097e0b04328864f07460ccc46783c103f602aa670cc4f11bb32a41368b54919f1954328864f019203ec8af479d91be23942ed88dc897f193c110829884ff456c124c79d18d6233c8d4860f0bfe3234124826304c209945b98ce1198e353c032804d00fa468421a843702aa057c6208d111a4a351c25f8bfd179e34fc28e84c90a5612ec55342498f3a31ac646820f00c2092414d86550ca6193c13f80b5017a06ec8c18c412342331c16082eb074645e61d2912684ff1e746358c8d041e01844678089235209243279179198e0b941568ca5010a0b548be827f07460ebc12786d70ed645ec35280e108fe030a8dbc0c323671a948c4c67f0dae45fa8bed179198e468462080f51a7d1a0634086bd027945e63ce8c6b191a083c467808904921954329864f05ee0b041758299005e464c60e808322f245d40798c41076233828bcc64f05d6233c0448299004a46a423f827f01c145d6167806101861a9433f86d7049d1e7613f88cf04920ad466382b1194a0b34042829b0c9e1e740cd9191183a46cc8ba82ef07460d0c1d28bfd00be070c8c4517599c245d46209179076145d68be917516e526064c086d2a2fb1e740cd919122fa30728d9c79d0336464460e88cf04920ad4663915b191a099c5b9917d99c205940af8c41033a2f3a3cec8cf04920ad466391b316e61e74133915b19191e76467917d188246e460e91b316e6017412482b5198e0ac465282cd236e19dc35b86d322fe32341a18bfd0f3a46ee0e1813ca36f233c12482b5198e46cc5b980ef00ba45f462082b1194a0b3414d864f0c22181434486f100de)) (q (ReplayFast.packedGroup 6 0x24ec0f0806d0f3e193c5058355146a272c1ac8b2f228a45cc308860525460d4c12583190bfe183432983a7254a0c9c38087650dc209d42cf85ad0ac62c72952c93b03c201b43cf864f14160d5451a89cb06b22cbc8a291730c221814951835306321954329822d04e208c493692a50f061c141b4827b05820b1c07e86e8a54b1bec3b683290c7a048c268816ea28b0c64340836704da4512951c3890666074c34085e304da098c1728c708f3f45cc308860502da1e7c1a652a18bda310294fc785253b1dfc383529b80ba03b40df81e5027a2e9e8ea86ca8983032418941e183c22e9c260815d181513060f08ba71816058c26052918ca212fa933c1030625492e3a0870f0d3d2f46600886f81fa0ad418644c18ca2306425fc53d0a31078649d812318160d540f0815102ca05a45e88b3d182e017c01d84bf181a49ac0e3924b0d6e1dec34484c1180e040c374c2e3062513060778071084a303a25fc33323424a420f0cc0b17fe07840e086f3066a30320f0c1e1180e195409181b318160d5426088df2442300407e808910de3034933833705c62f4425f830d00be492c60291cb05361af416b82110ebe1ba2933cc0b1276300c935826302aa2cf2437c1e1180e195409181b318160d5426088df2442300407e8333066a0b946018bd1061a0184107924b05360ab435e8c0523961d7c16a86e98dd20a12260c64f10de220c464887b06320e2c93341e18caa048c0d98bff18160d5449d864f03c221bc441887b074e1a0460682610666300a0f0cbff01e6195409181b318160d542ff860f11be022494e84c125360e9c0f181e1181a0ccc19a8c0317a205bc030924b00ca013407c86b700fa02b43bd840708c6305439b84a4a5374a6c4c8529d8246237c5ff80f3181624ec0ac816b17a21bcc59e805f249609b413386b71802300c3bd8055066608643788c0d047e0b441d3829b06094a6e0928a18a443022407e82b524414a668d08c06a52f081c29e5295a4fa1c52949c22105d20a62948cc0304ce301a947c40f181d4a362928518a5170ad418852898eca1b828b6c0c322da01c28ccd19903d54a1e3af86a6a50b098462852838c4618e2940c1cd2342464c8dc802f003a46bc11f527f8116193c0cc81950caa00bc00e8111047e0ad40dc4bd997b231c23a5c77f0e9549f63b98770a4f71aa40615279981a45cc5f25277a34246ba93ad173181549ce18c8328a4e31184675526f85323252936c64f129e261c1c58952a4d718443028352a4d30ebc605526786ce45161d491450e0949968f992638ada17a2930c62b0cd1497e18c8326a4af48ec675524f99d6122467b52498116193c14b8295005e036c46a5235841a0a5a8f1d24b17a1477613d83b5237248cc5c582a1189545ce0e89172a32b022c3279194a38b022c327803900762e445de9195822206ac0cb517b81f647123c0c7830f0245421d8c3b111c1337e60285cb18250ec617b9195041209fc1d8917b18ea09841338269189e2d5466f91dd22c7032407f9162a3bb0144306860500fa10d48f151c7830630628cac2f30762336c8b3c4970bd9457e0868144a2830b341678c6ca22309b46224ca981f2483a5fac2f30bd91e7e088919287630bdc1d8879f17b12fa610c823e97530324067916691bf237c5d48b77033a2dea5d4c1a3033e2e9a46fcba917fe06845be45e38c9e178a1d8c3b10f3f0bcc32785e305e61e7606e85ec8bc70d541d143b1876205942f183b10f3e06ec8b9879d04fe092c3d0860d0c0a19ec2e5898b0bb62154895859d12fd215661981bf17dd1e762f1864f12e2237c4a7826103061e723cfc16502aa1bca3cec64f129e0e244a28681863245021d8c5e3017206ec16780610f42193c1d8897111be253c1338183169a2cf410988d5050a00c408381110dce444459b876b16c619f45ae83c70092005a1d8c5e3037609fc167824b00c21e843068605076219ec2e583350de62354017801d047e493434046f3a46a2f440de8bd28cf706ec61281bd037e30148b98bda8763178c05c80b504fe1e8419a83b101a2037c33d91c7169a099c379467b859e092c030860d0c0a172c33d82670d031e742b6867f8b3a44ac90a467b83762cec5b181c308c22cf401888d48bc709fc16780610f420cd44c5879f04ce19ec0b2815d16762d3459b80850426042409e86bd0ebe47242f1467b8f3e099c13f87a122be1a045a6867f0cf51a063cf826122be262c13f8335059e01843d0815f10aa311c5eb8bad010a084c08486810bc521563d08855010a02048ca8b8690ab457c13f8335059e01843d0885517b632a409e86bd0ebe1a9c8ee80c290ab01440b585ff0c1e057c260924922be262c13f8335059e018432a864f0426465411f81b9005600bc0cb85e30ebe1af49258bf5174a2fa425d8b7903462152925c13d021a04245d345e380c21a9c36c80c30bc6095a924c79f04c2457c13382f7066a01843d086550c9e2f4c6128b4124923084042815f1752042409e86b7232a08fc3bd8b7d037200ac01786950082065c04a81a117fd48de0798c368f3f262c13f82cf0496018430686050f3a237c3cf859d0bc244ac913924f246e03cc0b285cb186548ce9259233170d19fe244848b246119ee030827f05a6021406186a50cfe1b5c351867b0dca084c14285cb24ae48c28f1c59d23c5) (ReplayFast.packedGroup 6 0x1a9c36c81f9171621bc01c826300dd4ade0768267059e456295ac56d0be145160cf809497a332944a98c6a84a703b40dd80c901b601745e880830df61adc35e877b0ebe1a2435386d904a6099c131831310df06ec06e80db175a084c16a80c304ae479c2b685f1198d1b161d281df232a19540da92b517a2020c32a81df232a06d402e81bb17a21bec35b877b0d121af43af86d904a6098c13386bb0ed61b14086819b01b6061c4378bad197e09ec0ed898c90df036c515886f18ca311c0ed914518a1094e07681bb01ba036c02e915900de0b3c16a82dd000a00f45d68253145615b42f88ca497a303b48ca81bb01b62f448ac82cf05aa301c5158c0497a3465406d826704c62f4460352b5827618443028c8703b60d4a8cac6110c0a45cc0e9919506a54ace16b82cd19594a4e2f68cf6a34703b40788c36a32b261494981c903aa074c0dd80c901b6033c02e864f19e630f464f80ed010a0b5c95980c30d421a943bd876b0d2a1b1c35d91a3027a0e941d381070006042465f819717920c340cd9195053602545ce52b383aa037406d92b11a5644ac68e848b0bda352a958c0dd01b6121c2448d1d1a964abe2c785f0a55b172c69552ab807200ec5c2919517614aa602e803f084e01c2953c2df19494a961d383069a43163c93b8c5704e23482951c40f07e14a4e8b981d517f14a1e2b6825ea5030e94189527781ba036c2c185f0a3ef036c067864f22fe093c8fb8c24a2b301748ef874d0db6093c008800522b1477e02e86910d7e477a936cc33225630c2917c75f0e15468e0dd80cf00ba193c09e81e5020e468a8cbc0c3232e07b28eec3a523570a6c18651a38336065a8a2c10d038602141b0818718971bec8ea86c48dd71d343754bad8c9e312c648808d23552cbe5978c1c92a7086c4a94b2f86c2329238fc76b0e3d2c7610d82c48e5f1c3c3974a35859603f45158c6d05ae31dc519c3af062528ae044864f055a0a52505c47f248a3234504c2e70bd927fe90880c293970154158821b047d272635180c293230d8406191a3030d2636648836119592616046870492cb066c0cf9221171d254e327808d05560a5a46ec05717d11dce1b081868dff017407286fe8e2700e401d8bad16ee48845db46ff812a01c437ed23d0d311bee086813c8dc30d8414144c1820613022ffc64f03a6178e17283a2898345cc308860523421ba41a9435f8bda331a0fcc0db09810656042828282df07840b78953032a23744b28244832b07842ff86fb032a07e44ff864f0b3e4a0c3b7877f0dfa271c92f8a0684eb4a1c06141f9a2e6022c32a86110c0a194c0e491b924ee1dcc1a6416f832a0784045816f039223548dc802f0e2505be2ff81e122e62f5c0ca86fb011624ec02e806d0caa1844302865313fe1e7c610862301da06fc0fc835304961c1416382c1232a0bdc0b78bad09a200ec084863b027a1dd435b87650ef61b8434482750b6201c20fcc6550ca6074c2f182eb05ca0b020cac6fb0bfe078449d806d130a1bfc0fc879f06aa065419981d30bc631141728267189506569248c4722e61844302864f06a631449368195189609cc17e928313ae26443b7835f130f1dfc91741958116195432782e3061a032407e81950e0f235408881b883f307848b985ff130a4924045893b0c22181432781c9032a46e462781fb03f2261c1a98c5124da48cc3838c4a930f46841998c4b04ce311237fc9850bfe313c0f089ff0116193c0e481950df624ec1ac81fb1466282437f89c8930b078446e823f12a745cc3088605005e08648c98352929f0bf41d648dd81161954327801d00ae01540cb8199039206e23b8c2fd14611bee4e581e10df6072446a802f2372193c50585ff22e6022c30886050ee2261c38988dd25020d3246ec6550c221814329868107121dce1a98705058a040c1da86e88ee3072446a801d005e46e48b986110c0a0a6c924823f2466312c8d08103069a0d4c1aa870785c60c322ffc1e1011624ec11685ff0df6072446a91b9005e1c4c4e58231130d17fe383893b04e209b40f0806d0c9e4a0c3b887730e2a23742ff879f06aa26344c8894587160ea246ec93b04e21c1c94187710ee61c54136822d03c245cc045806d03be072446e88d5237200bc3899249128a08c41d6899123ba0ed4648494583c2022c11681c92372235401787130c9e01b449d917311ba25144a786ff06aa254a383c93b04da08b40f09173011601b432789ff03be072446a91b9005e237438382310e26261c4a789850dfe0d5c4a947138caa194c32782c9058e0b8414c47078c9e272c4e4898d06ae26441d6838b0e261c5c3bf87190e0e1e241b385f50cd123763088605069a468446e49ff83c201b44ff879f06b227224ffc6fb03c201b43cf835906aa24ec3278a3314121bfe1c591448bff24ec13881e100da1e7c37d92830ee21dcc38a823504da08b41aa85ff0c1a194c32786ff07520e2c2b489fe8e0b193c94946ff8bfe1834329856914551bee0f0806d0f3e0d641aa91731276193c5058a3513962cbc18c8b1d0df60ca4193812304da09c40b783ad09a21c5c31e87190ef11bee58e893b03c201b43cf864f14160d5451a89cb06b22cbc8a2831922e6195432987030df61bfc38c87830ee61de4382871506d20eb413d82f704e60bf431e926d09a20b148ca816e963b))) (q (q (ReplayFast.packedGroup 6 0xb640ce819f01862ef45c886a324422ea43be8c51053619e437291d6a5b3472c96c818d25bb04345fc52d986c2327a623c0db0376094c8ca89852396061490292bd250e01740619271188e072c1c486110c0a43fc1a65271a40a4af4129919501ba036c06a80cf25ae11849388c0e988f46541298985239648140dd805d257a4a1c06186a50ed61aec96c8c47232a094c4c291cb240a06ec02e92bd250e030c351877d0dca1b0c0c280c901b60d840c3801105060a6c18852d9a596327a623d2dd232a094c4c291cb240a06ec02e92bd250e030c351877d0dca1b0c6238361031a0044141829b25b1311e0cd919504a626148e592050376017495e928701861a843bd8689030a326c6128415033e2e1c9108c47007a01c2970c41500e14b761298985232a472c95e9287240a06ec02e80c302fe0614353875f0e164b725ebcbdb16f22f5c5d4886f842221ba96fc05d027d4b761298985250e06ec06480db25020e4296dc0c901b60c4296cd19504a626148e592050376017495e928701861a9c3af870b030a032406d830d074a0e428eec28323ba0e4296bc253130a465496ac16f25a7337c60e44558b961152965d19504a6261460281bb00ba0764953c6fb17b54a1e16b92a6a4e31a943b58729078600cc02e840f250e0fc2902d2bd0916120c69f51e1a58633cc0e68c3c985f4a34251435fa47a1cea0c2c18506be32b40ed8cbe86bf061406e80db185e479c1af444d85ae0d840098015031a11341444c2fa32a094c4c291cb030a324416b81bb00ba030c352876b0d7646540c28c070376017465f81d90df62f7a0c2c0dd01b617b40c249db84e6106c362c05d240906160c28253041247849388253130a08249508185232a472c0dd805d0caa194432792cb259e030c36286a517fe30941de876b06c2276c4eb87290b9630ba967c489259d1b160e7818504a608244c292a124e246548e581bb00ba030c353875f0e161b1495f8c9ea5a300f4136806ea4e3061493892cb9882073c6a552a3881e3442938c05d232a094c0c28209130a4a848f091cb037649c496585cb259e030c352876b0e5230bc96886c4985f4b3c06e80cf00ba176c95181cf186644ac2308c3107860fc42078c2ea5470374067805d1a5644ac2308d1d07864a8a968c361232a094c4c291cb0376017406186a70ebe1c2c1cb5271a396078493892cb984a073c64f527183760d8493892cb0dca1df435180c3259f1adc24581cf119d4b368958d2aa597193c14382fd11dd49c632792578a0227da8f0d2c319e5475e1298985192a46548e580dd019e017401e8211002e0a141e185cb24e10616328865503be094c06e80db0bda08241de8985232a193c8eb91e1144e2764518827d180a06140bf8c9f03b24a6c5ed51e1930a193c1d382fd23c232528ebc253130a037406d85ed04124a84328865503be0ef48ca81bb00ba495c8e5864f23ae28e44ec8a310bc22cbc67b5257874e33dc96584850912122c92b52cb874e46546068253130a472c0dd805d01861a94960876b17ca1aec37d51d1a3a234942438d2ea59333cc0ec8be4a58f1a84061494b874e0d844a552c1866e3322950d2b305a23252129c0dd01b617b412951f7a3963014109926c9987330c2c08cb484a7094c0eb91f725274a4c16e82df18ed4a4e64682db19ed47de8fb8d4b2542094c0eb91f7232a321c6798c192526327c1b092c10912122c467c8cf1a554b069498c9f0426465460c808303760374067805d01861a8c352877d0ed61b9439482890b9634ac89584611a3a0f0c2ba92a3a5463422949d1951832020c0dd80dd01b60354067805d0c9e0a64019820d043611846328d2b04c600f4244926d018615b42ba86a11a3a1dec3449292a543094c0e591a284a747dc1298bf8a4db461c12851f78c2218140ed914583b20d4a129c6110c0a04ec96082528d6f1224245926c84a71adc12991f7185a45141338cc9195a0ed49505145a32a47dc60691450d6d47de06d813b04a61adc8ca922d17fe47dc06480db04ce30ac5198c26a587073c0ed8c2ca543032406d831319594a4e1ff840700e51da63bf87690bf545168a281bb00ba4a4c961824ea527037406d82dd252547de35b82530276037406d922d23ee0b7495051f780ba06ec8fb92c38db61d3435f86faa5830e241a9486f85360a0a362cc19039e2ffa35bc2530276036c3088605184648b41a942538d8a4b0412981db190d094e8ca81bb256e1adc6038c0b075e094a35bc1bb256e03b402e8083021a1bec94d86b70d7a066c0cf877b0ebe094c34486a70db24b1443783af25854b1602e8263007a01ba961cb8f2442313a960c13b24d54afe1b08390a57b037495dc0db0bd94ae60868083146a061a937d1a900ed451606d80cf0c9e0834109926e99cb33b42108ce4946b1b0c3be86c914174a340f346c5874a03b48ca81bb0192036c02e86c504a6300c04186fb0d6e1af43bd875f0d2a1a243538a0b01864ae4622803d00de09b46388c75061a28d414d914517094ae607680c9019e017495c806f006e00e45c29221015631c41589140a57346546018083074a03b406480db05f631c4910830d170a0a6c01c91449417321c0ed8c77074e282c6384253a32a06ec06480db256e094c1898c0684a706ec95b825301da017404186fb0d6e1af43bd875f0d12) (ReplayFast.packedGroup 6 0x6060c0912b09223474684803f081e46fc69b51d7a47a1b9a8dfc08300ba03c424185ed05960b9c17882f3197e321c6798267038a05ea4edc0ef090e276a0c0cd2b0106017469b80f10902060406f82cb05ce0bc417982ed197e321c6798c9f04ce084c0e28c46830306042f64847890201741e48846a32b0174423c41507e106066958d3701a6125468e83c9082a46546798181193e211c8dbd1f523a534868bf8ce50d05211e20a8d2b0792120402e88471a41468e1d78cda908f34ac24080f101060174394872b0ed61d7c35286bd01860b54643834323c106063278d3701e2020c02e87050532321c106821b18ca098c01e80730d121dec33a8017030205f44235195892a347420a83c901a61204078808300ba07140c48c9f05ae45a606186a50ed61ca4690c3f119cb15b42f5418980ba193c3828299190e086c16d818918c92e2e07780e5171505ee0bd80c29897099c9364c47a4c649b24a5c29f12952f260018070974b009c07048479a6e020c2408847193e0b548db48479a6e1204222808302f219543299175197e28ac8d08b9d08f206d4233884690df12442f647738c9e023417682990066124423041dd80ba193c64c8d27011a1c1417680f103b9094e17685ec83bb0a6420a8c7f04360b6c62d81898186098c01e817b8d4a48f403940b182f6073c058818581e234da0bdd1a30163094c8ca80dd01b605ec0588c1122564abc96b40b182f646541298985239606ec06e80db00ba02c40c281cb039a073c8df8c4701861a8c3be86c30dca1ccc0ee92af03ba44ac64f818922d204340c6836119e506265fe818919ed07765f68c9719d20626086836103190616058817b232a094c4c291cb0376037406d805d0c9e07740ed81d9237e4af40c28773225621bc0c486c30efa1a8c0618a35249e0d844fd89f72572178462041898312062c086836117c921be06d80dd04a605ec0ed91bf232a26148e581bb00ba2e945e480c2830b4af40ee81d903b602c40bd919504a626148e581bb00ba34840c2886f225628d4927810d06c2312c0c6486f9a4a4744242923a830b348495e80db01ba094c0bd81dd03b646fc0ec80b1030a46544c291cb0376032402e80c30d421a8c3bd877d0d121b0c3728733141621bc8959169021a06341b08ceb19ca11548e6c00700e145a65f28bef089a1152437cce906c221ba690d2bd01b60374129817b03ba076c8df81d9130a2e946904bd7930a324a505cc4119ee45a41b0829b031a004414146ab8d56030a058c17b232a094c4c291cb0376037406d805d0162072c0e681cf19e646fc64f8c4706c2030c351877d0d862fe4285810d030d02c60bd82530376037406d81dd03b6076405891bf141647343b9912b255e493c1b08a3525722f5a51acbfd09122fba3b9c1d903b605ec8ca8253130a472c0dd8c31146a1dca8e6c985192e4abc5d251bfa37e0b5c16c8ce9255e33da8dfc985192a325c9579286941702c40ee81d903b605ec8ca8253130a472c0dd80dd01b6017406186a30efa1b0c372877322564abc5e48a0b030e00440868289239a2ff2505c1dd01622f24350877b0d8e076c0dd8361141630b25e4c6a50ed61aec965477397da325c674810d0ee502c605892bd17922f5e9678c409793094c4c2817b174a03040be817f033606148ca91cb01ba035402e819d033e2f24242848924762f0c5cb8d1324422ea462d829b007a084414186e70ed619f4346801700e20f0c20383fc979345945e0c4811a7d2e9692e8489194902c60ee81d903b6094c4c28bc901622de694392e8816307740ed81d9179205fc0cd817b030a46541298985239606ec06480cf00ba030c35186a50efa1dac36186e50e661aec690886f22562de462092c3186611342e58451050e118c049829b01622df25bcc17f033607640c2919504a626148e581bb00ba06740cf86fb174a2de49108bd690df066c618819d033e2f045ca9221175221bc62b4d21a32a094c4c291cb0376017406186a50ed61aec9534bc9833605ec0c2919504a626148e581bb01ba036c2f892af18622fb464b8ce9033e0b5c5ca92211a4246fc62b41dd82f646541298985239606ec02e8c9f188e2f240ee91d704fe0b6406186a50ed61aec8f0c6fb17f1475e129919503ba0ccc0bd80dd01b64abc6674bc984a605ec6238985193e46548e581bb00ba075c679836105ae030c5e486a30efa1b0c37292bd030e00441448d1d1a9644ac9564c479a3a4ac49664bc98336094c4c2817b193e075c67982d706c246548e581bb00ba030c351877d0dca4af468e8d4b187a44ac0ce819f1a562f245ce85cb17520a6c143417ba32a094c4c291cb0376017495e920502f63074602927105b2030a0bdd1e102f6193c4fc91e102f64b2462381bb23ae4b8c0ed92c325722f92971d1e12592481495e919504a626148e581bb00ba4b8c97280c2a3af47840be91d6a3c3311c8f0417b82f64b246239205257a46541298985239606ec02e92e701864b940ed92e9992a0b6467b52e584a626148ca81dd25ca09fa973cc4703761a843bd86c725c6282c96152e38d4a1dac35d81bb00ba1bec5fc92c9988e04ec0eb92c882f7311c0bd91d723c3077c8f051d7a3ae076c97152e585b2327a971d1d722fa094a8ebc19b188e481495e8185232a094c4c291cb0376017464a8cf7185a)) (q (ReplayFast.packedGroup 6 0x33dc247849308fe037c06981790c1a1814327859d13ca0a5414d89eb03064bb45c0c64f140927ae4f3808300ba2e0465b8c7f04ce489a4f3c2d305ba31c24f2c05d00da324463682670aea481a0bec9dd02fa26148ad8c9482fb27740c0849719ee123c249847f0106017430686050b3a4c4c4f389e502fa28ac64a8c6d23420b74978867b0d0905f64ee8b9102fa46840de8b7c93cb194c048846708f227924f3c64f2601279632789e713d6176c4f2531393ba060423f80df010602c4327818302fe4c4c625817d145632541d183af192505f64ee8181092e33dc247847f170e05f45c2531393ba060424b8cf7091e11fc64c8c7f02fb0b740be4c4b8072119c04b86970efa1ce494649dd8162312c07889dd244534162498d1693bb060462580ed01ca03c45cc808901de32ec98a836101c602c4036860d0c0a193c1f493130a3e4c5c5048d3f0b3a30dc64185310aea341421d89dca62f01a417180e0a62706042479312a4b7349c69f85cb24b54c565cc8a2b19354c4e62580f101ca03bc0c0864f2546349c65d8b991456326c988c361261f172c503525b87d21834302864f24b6320a680c08f091e11841e18a091a01341620c840f1a093406041805d190632ec680821304ce00fc20780730d121dec33a8017021604345e28bf1029a3352625c1810162469c625530d88421272985c08f08c2009c22e865305c64b240704c4b830202c4625847f0a454abe17892aea5f70e9c4eb4c4b830202c4625850125f54c2617185ec998701742b6926d04ce09ac66153078926125c6925305882a349a625cc4b05ae020c0e2805d01861404350877b0e6e349c20a8509093d4c0e06680df06214c069158a04a5ff125c979c2f10bd94bbe24b8a08a547125c69f528d882a4a3424e4c4b8302312c05891a69897060405886a925de4a8c16f81c50302020c058805d01861a843bd87371896261497992d1930a4b4297ec0b10a454b4664d8c2f882a30ba625d2a305be07140c092f502fa312c96852fb8eae344a968c181038a020c96892f981621d5c63e52d185be017406180b1188a0234058864f052a0a6c3ab86a10ef61bc416f8cb504ce0c0a625c2df0106071402e80c30d4a1dac36b86a10ef61a241f48b8118fe48ac65b826704a200140374b818106017406180b1088e31c45c08c4581be148a5c0c08d0d421dec344805d0c9e0a6410d92d11889111e046805d01861a943b587290162193c2ba88470a46037c14c8cbb041a312a0bec08d0106017406181810162193c170895314560a5414c829b041a05f43ab8d130d461df433c86a10ef61a54041805d18ae2e5401e844682fb020c02e80c30d461df433c86a10ef61a545c0803d25ee31fc5c283c902f94bde02e857504c649b25c0c6a30efa19e4350877b0d2a020c02e8c5b17020f2401c817d82fa025297ac2df0106071402e80c30d4a1dac39480b1193231b497892f38eae325a978c575108e326a951c1810d5202c495192ef8eae4742951cca5011a1c1464683892526071404180b100ba030c350877b0d122f44663826723fe1d5c69251ffa5460234058805d0c9e01cc01c803d0a462e8c63580df23fd2f46350877b0d1232940468705191a4b145e852e7a5ce344c975c4811a2d4b9e24384831a4d46de16882db18e123be02e864f18fa325c65a808d05da0a64133820d04a11aa60588185892e148a0c0c18111de44ac68e86a9030a342467991b72347352c8d182d90916020c02e821318ca15d4975926c9a13061404181c506c2352c16c92e7225634742458d0925db193c50685db140d342602e80c30d4a1dac39483f1078a3422974c45f08c6127a953d1cd07e11aa60c08d4b11de44ac68e848b011e020c64f8705190e0b742ba92a70d5233cc0e292e8a54f327c07792a705c232fa974c08f0e0a321c973912b1a3a4ba436292eb84ce32fa973d12b25ce3472974d12b1a3a023c170818925cf105469b48ef8302352c69588ef01da03bc0728c3d197e2e748d08cf31456327c972c5cb06c24b8e3278a06a5af321c6a5860d0c0a193c68e925b8b3a471e2ba8a0294570b8451548ef8302352c695848925ae33cc3548c9f0b9623bc8d1d17d190d23be0c08d4b0d52327c04181790c9e319465f826724b6471c4774c658162193c17291a307451aa604180b100ba193c046870505d61e84643829907460a6c16e820d04360e946328263049e1b6c369874d0ef61aa437880c3060206f465f91a118794b5e0c08d4b0912020c02e81c505be030c351877d0d861b9496b8985193e172c1b0850b051200440c352d78302352c2448083038a017416f80c30d461df43728c8725ae327c2e5836104260a2296bcc870302352c2448083038a017416f80c325ae32fc133808d05be030c352876b0dae193c913829b052e083412752d7811a1a8c3be86790d421dec34a808300ba193c1708a2b052a0a645ce829b041a00e4223d271012a111c0bec17d002d4b3e07680ef01e233b465d91a1186d2f665ec8c74a59b33a41d183af199d4b2e058864f258731dc96183a2a59303f423e4ba5974a1182961c3af18e933de13f8cf6a57301746468d25198e3444133803f081e01ca953c0ef01ca03c464d8cbb14562e62938c039013148ee3088605240b0d4c0a8834aa3eb033418951e184ce496a8dfc33319a1) (q (ReplayFast.packedGroup 6 0x33ee1b089f898af327c2498c968e17053438581c503864b045f2470b829a261462b8b7902fa020c02e80c30d461df4399870b19e633dc2478ceb079233ea385c14d130a315c5bc808300ba030c353875f0e161a8c3be86e50d860334171817d19aa0d840c6801123b933564c28c9f0d421dec39b92d098af125c24a8c6518ae3472632c1c519e5315e2488497029a2614041805d18ae030c67982d7193d315e0a682e312cb33940eec6a50ed61ca4351877d0d86211c8ca81dd19d50536058814d12ca11fc62b8a0904fe122c9114c5788fe120c29183fc92cb25940a680b10a4631925e8c5ed19ed25964b2814d0c9e0b9405883a3075e31943ab8cce971f02c4172864f07460ebc8d08c2a92cb053405882e50c9e0e8c1d791a112ca06f46154965971e053413f864f05ca02c41d183af18ea02c40a682e50c9e0e8c1d783a52342020c02e82dd0aea030c90f86a104c61dec6158c4f0d8e25940f24b8f81620534172864f07460ebc66a814d2342125c5e884950c9e0b9405883a3075e2e3c6674bd1837a30f25c7c14d0c9e0b9405883a3075e2e3c63a4b9585aa45fa5c7c14d0922193c17280b107460ebc0418b9505aa339466883c9108e193c17280b107460ebc0be80830e4e1df4399844f08ce324c5158b8e972b017406186a50ed61ca436b8b95232a005412b4b9585ca33920c4ccf718ee183430283e9172905360c4814d25fa05f430686050926125c9518d0519062e562ce8b9497630d8495689f6972b15d458041899a6e05360a6818908fe4bf20c4c18918ee0534058852302fa020c2498497091e33a467b8ceb0aea0f244238cfb0e4e27763be87328313062423f8483090a120450491648313053405881890a451b1604682e101c1114e047845c831307140a6817d010601742498497091e4a4c06186a10d461dec3be87370e66062463e8c7f191a0f248e6928c8313020c0e2805d01861a8c3be87330d421dec34a848f0926037c069817d0c9e062420a93071a26315c229844f0b96001c5ca41898106071402e80c30d461df439986e50d861a843bd8689092e124c247817d0312344c62b8bb1089d062604181c500ba030c351877d0d861a843bd868902fa4b6404181c500ba030c352876b0e522f4497a857512a61b14423826318b505360a683fd031233ca1fec481119d06260c4814d14124a4c68e912b0106071402e80c30d461df4399817d13ba0ff496592cd1a950ff6203806b07860ff24eec6a30efa1b0c350877b0d1207140be808300ba277496792d986c22f265e4818ca59f44ac965c6a30efa1ccc0be80832595344602e80c30d421dec3448073000a49b20c4c18919e533ee22a844f192a119c5158b90831311fc0a6817d010601740e28cfb2526030c351877d0e6634748958d1103124b2c966c4551a554b2e6958c9f089e28ac2338b9c8313053402e817d19f611fc04181c52526030c68e8c870312101c352876b0dae03641e18015080215b412b4d118d461df437286c3038a020c8b28bd1089a34420c4d12b0d461df439989dd1a22071423f80df01a605f404181889a231a8c3be873308fe05f40418d1122c906260c48d2b08aa327a4eec6a10ef61a244ee4cfb838a11fc06f80d30106193c24884951a2631f416d80c30d421a8c3bd877d0d2a1b0c372873318ae113c003844d172b325c5158295172a0a6c04c4c5788ca33ea5d8c1c501060174003844d00e6325c131895318ad0536679814d14124a4c241808300ba07145d880c2a39b11542338c6d14562e12688c44f08ca34425d8ca090d4a1dac39486a10ef61a246a58415090627748ca8575190d277602e91cc829b05346794713972228ac64a414d882a120c17b808300ba07144ee929301861a84352877b0ed61a2439492cb029a05240388007007646545e78575176105360bc805d0caa1844302834b029a01c40d9803d0e254b2e04181c500ba030c351877d0d86037c069817d02f2062496c52c380ba4b0a4eec1c50906020c02e89dd01860b6c64349dd8922037c24186a30d4a1df43b586c30e520774672919483bb07140be808300260f240c6836103b905f64ee92cf02f906065fa8cf682fb0604058817d0a454b0e038800707dd48ae0bc81bd0de60d0c616520781fa4c5a8fcd1a119d9456e047846082fb27740c0860d0c0a124c24b8cf702fa33a48ad8cb5041231f42ce8267237f24e449d85db1281456e05880df0c9e27740c08493259a05f64ee8181092e33dc249860d0c0a05f4676915b19760824641859d0aea099c49c515b8162037c32789dd02fa33b41d183af19a905f64ee8181092e123c8ad817d04121404675417d8302125c8ad89dd19ee05f416c8415091e124c23f808302f2017430686050c9e16748df85cb185e030c0c18a06a37f02c402e8cb718fe48ac13391f8a2b727740c0848f22b6481c8df8ceaa40f481c4ee8181092e33dc0be864f261d481e23f808313ba060424b8cf702fa0b6402e8183018630be350877b0e6e30ba8adc9dd030205f424780df0162193c8ad920719d60e8c1d78cd0a40f060424b8605092618342ce89dd19ee037c058864f0b96280c2ba92c2a2b727740c0849719ee05f416c847f01be020c02e818301861a943b586d724b24b2a0bec181092e27740be915b130a082464a515b8302125c0be841513ba) (ReplayFast.packedGroup 6 0x2f620bdc1dd02f605f405888ef175a261466d8b78975b23bc0588bd703ba4a4c124817b02fa020c02e864f175a33dc63b8b7913d6099c046856d244e49b414d9234975b0774949808300ba030c350877b0de209240bd817d0c9e2c244fc838b060e099c4b2d2f9190d23be0ee817b02fa23bc4c2896516f333dc6748c9522562f8a4b2c98503ba05ec0be896509262ec24b2c64f19f6325a477c1dd02f605f4477849318ca05f40bd81dd049223bc895929301be034c041805d0c9e259467b8c7719d6099c58192270b960a6c14a8c9492cb05f40bd81dd11de124c06f80d30c9e259414c820d190e2cbe041805d01861a943b586d704ce093a4b2c1dd02f605f45d848ef8c1a18144b28d24849305340bd8cb504924bf465f4249829a124c65f41dd82f607741248bf483bb05ec0ee92f30493125c24a8d1c83bb05ec12480b1165e2f5c0bd8249165e053404188ef18ee094c16781dd192923be0bd824905a227940bd8249165e17a42b685ed05da020c02e80c30d4a1dac36b814d11de2eb42c0842d19452cbe0a6808300ba037c24b849518ca31f467482db04ce030c352876b0dae339463e805d23e623ba124c14d010632b465a81c5092a094c9578c9118e246dc0eec213198617a20bdc14d02fa183430283e903ba05ec104824912cb16744f5417b82f602c45eb81dd12ca26145bc49e586c227924b2c14d03ba05ec1f4817d010601743068605252616744b28b2f018525961f486050c1a167420a80b10d421dec3448523197e27ac02e8bc9191907760bd8bf502f64bcc0588bd7082a0534041805d03ba4acc06186a10ef61a244b289e506c231dc5e4c26700ed2596041805d029a4acc06186a30efa1b0c350877b0d1209ec0be898d179107760a6896503ba46dc1678c7683bb25940bd8415010601740618bad0ee60bb495a81dc975b020c636826724c634424b2c14d195a32443b982ed192505ee0a6817d02f626144b28209175a07146328cf7192a123c5f1cceb0b962c0a5d6c14d02f626144b2820916f32de420a808300ba030c350877b0e6e128c287849e93cb05f432789f892cb05ec24b896518ca0d0c8e94965892e05ec8be849101be0534041805d17c612440bd898501be0534041805d192a3244168896482f70fa40be860d0c0a05ec2ce89e5165f071467b89eb96122c0c2ed8b0093cb05340bd89e70106017406189e50d4a1dac36b89eb049249645ec49eb829a05ec4f389e504f6020c02e80c3082a05f459789eb185e321a597c3e90c0a18342ce864f18e22634663857513e927ae041805d01861a8c3be86c30d421dec344817d02f2099c68880730aea000c67b8b2f0319279e94989e7049127960a680df01a6193c0bc841502f6279414a8299053600cc1f4808300ba030c350877b0d121cdc5d68ccf093227ac646826723fd333e20a92e893cb0fa4302860d0b3a27946524bad98e22eb4663820f25ed05ee06f8415029a02c402e864f092e05ec05e8c65190e32fc1d18267074a1bec6908c9e8df7037c069864f05320a54106829b224d05ee24b814d010601740bd8c87197e099c16780c323661bea5f8d14105aa31c237dc0df01a6193c20a80b107460e9437d82950536124402e80c30d4a1dac39486d717e217ac8b8856d04ce211c63f4bf181be034c6388bad04c647b237dcc9118da0b3c37d470b86c223b20bdc49101be034c20a814d010601743278bf10e160a6410d8c9318ee32b462882cf04ce00f40bd4c93829a020c02e91b712c92fc624880df029a020c02e8be3a56625964b280c28e17037c0a680831922325463682d10df7099c6728d10829b02c40a686fb0e162f8c058922297c71c2c23f84870e674c2c693470b88fe120c242848122ca4abc9858d128df7053438586fb038a47e491546fb8e1605341718985010601743998be306862fc42f6827f0df6326a5f8c08300ba326c64986fb85b2030c352876b0d76017437d8bf097c71ccc385814d05c626140be8be30bda34246764be39a0a2f8c5d88cec992734fc5f1c4951a2d1cce0a6898501621ccc5f18a090a46468a5f1c733029a1c2c4c2817d010601745e8827f2346123c64d8d2705b2030c22a89dd0d451cce385814d05c62614041805d0e6617b45bc80c3199e33b2399c70b029a2614041805d17a22de40618ced0d461df4399870b17a205344c2817d01063354649848f254611546934bd1892e34da385c14d01621c2c5e881c5245646845ebc52318c92f465eb814d05c60d0c19983890e1626145f18bd097af1c2c0a680b117ae4bcc6848cf30eae33a2684c98502fa02c466dc5231763193c68e8c9f1a9644ac5d84bd78e1605344c2817d010602c402e8bd716f2030c351877d0e66333c64a8cf708aa4c2c6754ccf8d461df4399814d130a02c42918c9382fa020c6a58c9f1a1211546954bd7a6120532385c14d130a1c2c1c491a1066648ac1a18bd7199e09fc5f1c08300ba324c16c80c30d4a1dac35d86fb17c5333e24a8cce974f2e9c0f64bd78e16053405882e30c9e0e8c1d28389234248ac4c2817d0106017466d827f2346123c5eb82d901861a84351877b0efa1b1c39985190a4a11540f68c3288ab0f2422a4bd7829a0ccc5eb51a3a346327a66dc70b029a0ccc24b8cda8e171c2c8e68ce9092633ca8e6c14d130a1c2c0be864f18ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2c40cc8111020e0174109801700762edc133917e8f97193c04580b1033204446488bb323e231b233fc677029a304c979845d029a301c0588523029a300c13385ed05da30141098487010e0b44077805d0d52311a33bc45d029a02c402e864f01a6037c23f8497092a24a4354867722e6066401781070532276c33f8d1317da021c8ec467f88ba193c06f80d3016219dc0cc802f0532276c088814d092e1aa406c867f04be15b42c187ca93b74acc9508c908f972f2469d8c9b1a4e32ec04289da8e6724a402e8bb3193600ec970467f8c9e037c06980b108ba19dc0cc802f053204440839173029a125c354892908fe01748db8733010a030c350877b0d121f2c33f8cb718fe47c45e147cb9252320c5e291f1197519fe23f845d236e053424b86a91252037c33f4677829a125c3548929092a11fc06f8c071826305460882d10cfd11760a6816f0162193c3e5845d181a33dc0458199006219dc2e5870599d611842478cf28cef117438282e1192911763e580b10ca619dc5bd898505c627945f1808f08ba4b2498b4b7b96f6184430288ef185d324e327808b016206640839173029a05bc02e80870912172c5ed813d0d7a1d7c35380c301da039461291b9170d30be0a680b118221d5c60c4b7b8cee02c42918677029a02c45bd808f08c200c446a8c1896f718143088c2f11de2dea617c7cb029a1aa494986110c0a23bc07883e923a2053460e8c03182615d40be49e58caa193c4f24be3829a4b525ecc08502892f5e5ed929b18492dee0a68c148cef19dc5bd8bd181be034c0a6816f0162193c951848f182a349c0cc85cb005e0a6464d4b7b8cee34da477d17306a519de23f80df01b2034c3e5814d0162017432780f10cee23bc3548bd7130a4a1c5bd9173033200bc083811104be2f444c29287029a1aa4078847f02de017424c8587193e021406186a10ef61a245ec85cb119d2f66078805d179e353c01d842d00e12f5e0a6867711de1aa43e5929317ad23be06f80d3029a05bc05893070eae123c47785cb1a252f5e078847f01be034c058805d0c9e2dec8b98199005e041c14c8bad17a31114895925d17da02148ec4bad88fe05340b7805d0e66021406186a50ed61aec5d685cb027a2fba5d6c05d027a2ff2399c47f01be034c02e8733010e030c8e1925296f703c423f80df01a605340b7805d0c9e304460e912b19be304c4a98a2b052a021c6008b7b0536030c01e84672422026233bc0df01b2034c3e5814d02de02c4327867722e60664017811105324a1c5d1825f0ada2eb42478b9917931054078847f01be034c02e817d0e662f0c042803b22d92eb63e586771746036432780d30162066401780df04be15b414c9287082a03c423f814d00ba1aa464f808501861a84352877b0ed61a2439492a6974745cc9354b99838e2ff45f78b8f8b962f6a5bcc0c322961a82597cc4123722e8a4fdcca50aea31b233bc14d02de307433b898513f519de0a68c1d05be1054078847f02de300c2ba867713f7337c4fac48f183119de0a6805d12a628ac6008b7b04c619da4b2c2db18d91f2e173814d0162195432787cb181a022c8c88199004604444b2849719e5279604591910332008c088896592ca03823e5c2e712521f2c2f64929829a02c407680e501e230dc5cc91b918291f2e0a684970d521254248847f01a61f2c16b808505ce017406186a50ed61aec4f2892917a127960a680b100ba193c608917303322fb4083813c925319fc69547cb829a02c432a864f0f962614602808b232206640888929262e259607e8103037124a624b8c9e924b46943444705829a02c43278c0d192a022c38247cb941224a4173814d01a6124424b84950f9623bc39986a905b62492494c0e501e24c52492c47f05ce19fc5e848ef829a02c43278c110e0a325a3e5c14d0162193c601870518d91cce0a680b10c9e304c64c8705a3de0662354c1c717f245cc60c467f99ca05f602e80870d0a211a0a6c14d01de03c465d817d029a03b45c7424998ee33dc30686050b3a33a42ba8afe82fb02c40be814d01de039407882490c1a18143278cbb19da34fc98a836113ee27ec69b85cb0bb6349c4fa912b091e1ccc2ce4249829a03c407280ef01c605f4058864f197633b45cc931505ce0d8404487cb17a203820a6c14d0cfd05ee2918cf2829b09240bd80b12446053423f92f302f6121c6938d011a6d0926124867f829a05ec69f848b0912345c8958d2687fb479c6634249829a07743548c9e83bb11fc129414d829a05f412481dd0e0a09fc10489e707fa23bc02e806d0c1a181432788ed125224942ed827d0b9619fc491470ba25616721fec1dd049205ec1fe46fb80ba099c37d43fd99360bac1fe470583ba0bcc0bd8bd10bd90ff6058864f07460e9402e8c9b011a1c143d0829919060a6c1068267059e449a0eec17b19da27940ee898502f6326a0eec70b12ca05ec1fe808300ba0774949824902fa099c69f921f0ada27aa385c17b03ba0ff494986050c1a0fa42ce817d13d605341f4808300ba030c350877b0d124ae21fec1c519d907761fe824902f605f43278c8303ba33b21fec24902f6193c6418c9b19da0b6c04682ed053207141068b2e849305ec0a68cba82f705ec241848509020ff4354916483bb099c385417b829a05f40ee817b0412092449388ef84ce) (ReplayFast.packedGroup 6 0x8fc91946b38ebe1aca33dc181029a05bc33d85cb10a917760bd80b122e6193c17983a3245a0e940c284478c9e022c0588199020e46440cd917317f24a6c61e40bb871e060405a80bd02f60534058805d0c9e300c6038267017602343d082eb05320a6c1d1820d22f102ee133814d182606040bd8be3180a0bcc05d86db0bda17ac3a684950ada1cb460a8847182106060bd81811252111c2ee85ff91aa08222eec17b030224a422380b10c9e0bbc1a183a3074a261404791a10bba46440cc85ff13ca066c083849117ae0b6413f45dd82f624a42ee84478302023c058864f071e111c0cc803108c2037c23f849113ce1b4a223c181071e44ac0bd814d00ba18343028c031822301c13382cf088e09fc2ce848b0aea47dc3d49174830305ec0c0867f8162193c17783330746261432a86510cfe464438281fb07811c1633f817b00da46843cf467f829a2f8c2f68497183117fe327808b016206640839191033605ec177834307460e944c2806900ba46844f28bd7019a11fc042919d018619fc5e945dd86660534605418182f6184430281810bba45cc5c585ff075e0d3a2eec0ef01da05ec0a6929917fd06060bd80b10c221814327818105960e8c1d285dd011645cc8c88199245a0d3c0cd802f020e0ebc14c8bf117ad1776327817b01620b2c1d1814d18060b3c9348c06830305ec058864f0302022c0cc802f23d61c141c7817b029a05bc02e806d0c9e1f2c13f8b7b0916122492285dd0bc2497413388f504fa48523e5c70508fe2fd40bd4705830205ec36982eb0e0a02140438c988e0b05340b7838f02f6060436982eb05e62dec13f805d01861a843bd86890f96172c8f08c7e8da7193c04580b10332041c0179191033645cc0bd805d074648b414c83a517ae021406186a10d4a1dec3b586c70d76079409e8bd283030e3c0bd8389029a301c6098c030da611fc24481808da7099c0a68c13010e05ec02e80c322ea1a948c48c04871f05ec0a680b10c22181432782e507460ebc93a834e82f70534058864f071e3034045819900621c140a6838f02de05ec63b8985192a172c67b8677a5fe33ca22ec05d0cfe030a0bdc087029a0e3c93c8c0d0c9e022c058819902222ef48c8819b08ba2e2c8e28cad23e21a2c3be869702f606fc6168ced23722e44233809682f711741c78cad029a3034327808b016206640888bbd171647c4344877b0d420b3c043805d018611fc0bd438f88ba0534058838f0cee26144ed86d32256023c222814d0162193c4778c11033200c4230848f119d23be04780b100ba193c4778199171600c4230845f08fe123c23189f50186021464f49f58d421dec39b8d37082a127a477c14d016223bc2918c1891df05344fa48d589224bca33bc38f029a02c433b86d3a34e1aa233bc45d236e0e3c8958445029a19dc8f28c1118fa03bc8b98267188d19de22e838f0c22181447791b7088e11140a6805d183a301c6019225091603bc1338c0f081e3444341800d04a1111e895814d01620174248877322b600c446a8c0f180e30446018c05007e103c077826700e61a243bd86d324c90e3e0a6816f0cee111c4c28be322e62e6433b8447130a2f8c327808b01620664083845d171645cc943805d071e2fbc64c80850cfe030c23f87338a4634aa33fc05d19c10e3e33b8447130a2f8c327808b016206640888107006211745c59173029a05bc5bd9287071e0174043867f018611fc24491768cff05340b7898500ba1a943b586bb0cfe172c929467f8d421dec344806900ba2f3c692803b00de01c413984071a9e161c2004447871e19dc22e814d01624a4c3999173088e071c354875717d9111e22e8677071e4a4c3998b8b22e6111c5e291e4888f19dc949845d071e1ccc04591731716193c0588199005e041c2238b2f0cfe2e162448bc08cff492414d80870c9e022c0588199020e46440cd8b8b22e6017406186a10d4a1dec3b586950d121aec5d6867f255602545c2806f0562444233fc0870cfd2eb602e813d17bd2cbe64992fd1a951cce0a680b1183a301c6098c111806021c24487330eae1aa2399c0ef00ba030c350877b0d12099c077814d00ba01bc01f8c0e871f19dc22e814d02de0e3c4c28be322e62e2c5bd8b9917c6193c04580b10332044494383e923a201745d6873319322f0c042803b01861a843bd8689260a01c2399c0b10a464a1c02e808701861a843bd86c70d1205340b7864f011602c40cc81112322066c5e887331896172c5978bb3874e07925d6c14d02de34ac64f8b8f8b96352a5c0cb8f17f92dee65b8c910b96331a1c7c67708ba4a4c5d1838e8cff0a6c133805d244d111e32780df05322eb21c7c3e90c0a18342ce91d1029a30745f18c13180615d42238b81071e2c9a223c087029a301c0778447183119de33b92f30cee2ecc33b80b10a46321c22e86770cfe2dec045917301622e2c3278199004617b41768031236e2f6c1338bc9188e30bc2024c47a2b22fb2617c05d0ada47cc36d8bf90e9a477a5edc45d197d2f268ac8bda96f702c4291814d183119fe33b92f30cee19fc8b98bb308ba2e2c8db85ed05da2dec65b8bc598fe2fbc5dbc26722b12ece0a680b10a461aa25c5c0b101da03bc8f48b8a96f70f242438087236e02c402e80c30d421a8c352877b0efa1dac34486790dae1f2c920864f0116)) (q (ReplayFast.packedGroup 6 0xbb42f8444b80ca014403e42f5892e4aec29142838162063632793111699061691d81850c2218148a286d28313193c5c789d6830b194432a80bb077a06148db81c50106062463f8cb71a5e30cc03083a701e60a0c695818d0a4611fc225418d996e30cc07980830caa2e5c0da818d033e037c44388830a3e17842929198850732dc61983a70ca219541de864f193209d61b089d88313194432a80bb077a06148db81c50106062414186d304ea0bd46118c410a46018435b808d0c9e037c14a8c3705360ac407b8c2104c2489a17ad1b7074e0bd42918c8d0c1a1814249859d239d0bd607983a7038a020c17a84890a46112e030808d0c9e037c14a829b05621edc8b8826118bd0bd61d381c501060bd4291438f8a4a07b217ac061011a193c06f92a3052a0a6c158916b04c231aa141c0b1088e2d4213acc45031b023432a86530c9e46b414a41898ca2195405d83bd030a46dc0e280830c1a181417a81890da607740328275011203e4070849323f616741c7836105060ec4351877d0d861b9422580110a020632225c64f0512172c62083a713b10e3e6528c25074e473a13ac0bb030a194432a83bd031206d413a83610ca60b14280838e8507496c68b4275a36e31b46128b8700c20e9c0cf82750a0a22020eec0b10c9e2dcc5a68b410b960d8497d41898c9e2dec4c69256830b06240c282ed0f39062632986550176061404682ed0c9e0a5414c821b0592062407d8025236e071404181dd01c212548fd844b0506193c176808d0532086c0588b4923924934672921e8313061432782ed011a0a6410d8295053602ec8db81c50106062463f8cb718b630cc0308261074e03cc0ee9170831302ec0c282ed0f3a194c32a808d05da193c14a829904360b241068025053646dc0e280830162077436d849701c203e40c48b508db746dc0e28083197e062407c80e1092a47ec64386110c0a0d4c04181c5236e19ec352876b0dae3394128826102aa313a0c4c0b116922d0491c924d00c20e9c8b84185a57a06240c28d2a889702c41418b5084eb07140418c91170e30940cf80e9074e07ac44188810d9a112c13a46d3888e1182354c15506a519fe32a86530c9e0b1464f8cbf187a252c5ce438f8c9e27544a683a7053e2df20c4c189030a321a0c4c38f050606221d8c481247d0a0e308860502ca0d2a0c4c0bb071e46dc0c4818501f201840e28083193e0d84109867b0d461df436186e505060a6c90783b103364b740c3467b9a6e17fe24080c301ee03d461343b181f21954905920e831319543298479036a061464f836103110e3e0c28460849313e429e41898c9e2e7461e8d37033e119c439416f82be06ca05dc6050c220d4c05d86110c0a07641248460817718443028353017602c459e8155181502ee0c480bb0eae33ca05dc0bb04f60624389895318a2010c63b806102de493c67580832526193c04682e10532083467483c9071e2f9408681c3002e19e43be86a3018603ac676438f81620e3c5ac4189810605bc32780bb011a0b8414a829b1456254c3088605038a0ec40c445dd886a01f20c4c0b116c602c45b98489169201840c4446181622daa0b7c0b10c2218140b78b3d07630e3c1a9416f81760ec424a849702de33ca1d8c2e10bd905be041816f01760234170864f052a0a6c515895323f64b9c1d88447871e49aa1d8c0b103122d8a1c7c6110c0a09260aa834a831302c45a48b67168a2cd416d804308ce03ac0bdc9ff013102ee30686050c9e02ec0b7818b038a31946758c77192a33dc3ab85cb0b3a33a412485750306280a0b7c16f181a4bbc354416fa5de319205dc6110c0a0d4c0bd80bb031605bc0c4875719e61d5c1f4818b071e4b94467438f8eae352a0c4c38f029e1814306859d071e195432783b119d631dc6748cf7031215d42e58a0302fe482c46143b18e66148c1b08d4b0b964b5a0c5d2d303c105be05d817b071e053c0bd80bb071e05bc0aa8cd082df181405d860d239605ec1c783b10eae16740b7864f031631dc6748cf70aea172c1248a0302fe4834461418ba3f611fc066864f06c2111c28089f70b96310407a80c30d461df436186e51416062a223d25b24450ec624c83e91a5633cc2808bb0871f02c430686050c9e2d245ac8b6316e60d842e58b6b0eae16748e38b608177282424b80bb0162053c5b540bb817628220c0c0b1168203d45b3417b81622d340a7817b239606042918c9e8303309464c8ca5091231b4030816f0302030c07a8c9a830332942448c6d00c202c45a686a50ed61ca462b83c913f6326c1f8841102ae32720bdc185193d05be0b782d705aa31da0b7c965192902ee05d80cd029b0b9c18940bb8ca2125c32a83bb016205545b540b18c9e02c40bd818101760bbc1d183a5068605340b791a10de6111c24789e482df053405d85ff02f505360bd867f017705ec058864f0176023c0a69173033200c423080df091e0e8c91683a5088d053605d808f071e060405a80bd02f60534058864f1806301c0b78c0505d60e8c14c83a500661bec230416f871e05346038c0304ce02ec8958c11088a060405f80b5017a05ec02e816f04fe48948f9928f0d0505be0bd82f310dd02ee0bd80b10c9e02ec0458199005e47ac32780bb011602c40cc801d005e45cc1c7817b029a05bc2ee827f16f619ec8dc91af0762) (q (ReplayFast.packedGroup 6 0x43402f91ba8e5318bc8aa4713811a44da386c08d2271193630d864c8e13186c88246e5811a44ba36dc61b220d02ce04480b2815f022405745658c3a159222dc08f08b5117e047845e84bf01a412f4299811a0a62148c08d05210a4e0468292852b023414a46d7811a43da14bc08d052d0dde32783768c8b186c32243ff80d60ffa056c089015902ae04480aa8ac718742b1456b8c3a15aa2b3c61d0acd15a630e8568898f187c26344c38c3e130a262c61f098901f6032807c8c8f186c323464b8c36192a324c61b0c910dee327837a86eb193c1ba46d38116438a0c9c08b032506460458190832f022c0cb440180d61002201c06b080502c605892308d7b0f2c88946bb80a24402353c0b116e51a960588b668d4702c45b046a181622d7234bc0b116a11a360588b4c8cff02c45a4467b81622d0233bc0b1167517fe0588b3c898302c45ac44bf8ba6198a226c68d0ed61bd4952440581de47c21dfc5d708e90c161688304876f01ac20243b18a6244220f0c74d0e19062616d8061038a4afc0c4917e83170b6c0e2836122fe0e5c0c4c6d70ed61c2209ec3bf0cb60eda061c1e113d64b8c0bf88c6817702ec06186110c0a45cc1a640c3831202ec05880c302ca2d8c5ac8087039246440d3819b237245cc0588b511676494459a8b3705a2017c0e38041027a025434b877d0d460ec45b3413d81620a6c14f92491699030e05d80b10316030c5ac816b19e204f40ea8cf2827b02ec0bc9279185a06246568ceb037e017c4c289db2322066c2608cec818702c40618b6302d64a4469540c38312062c4c289db0176030c0af816b089a17fc0ea92b1187a071c65f80f3074e017c043808b0c9e04f40cb819b233504f602f8107097e04f22ffc0bb031219544c289db0186022c8c881b901f219dc2ff867a897f1af43af86a7097d19ee9488c3c8cef01a423f80e105e22e122ffc0bb2322066c0c4898513b611340e3805f010e17fc07983a7233517fe0c49291197d11360438189130a276c3288655077a02ec8b98bd317be0e9c2ff844d090e28d43828bec8bff261403187d717da1c145c040c3a2e602c45a8923916762d040e383a70bfe02c48b98b3b00be021c8c8819b03ca1b343af86a7018611fc2918b6a8bff07545b544c181e6021c1d8852b233e1a8225fc0870bfe030c91b8cba889b45cc5e98bdf038203cc1d380c30d421dec36381e503362fe40ea919085eb042409e4189817645cc308860503120d341da84c08313062c0c48cc901622d64141c10105c609d20c4c0bb22e6184430281890699066616380fd062506260c582e30312040413a4189831602ec0588b63031206645b9427586aa0c4a0ccc0b1130a2d3424482d722e62cec02f8b410382021c0c080c30d461df433c80b122e62cec02f80870116193c5b581d50eae066493f8b61020e04445a283c9166e08440238016831302c45a081c1010e0b8c4c280690116193c38281890ee215b42f8825f01ba00bc0cc418d81622d520c5cba3017505be11a90f4817702ec4c2816f1826062c3828c11090e0f240c682f5130a472c6068bff03821c146088063180a0b5c60380f301861a943b586bb0e521a843bd86c7074e194432a83bd05e202c459e80690c221814141821904ea097c1a6856d03da055c1f883f709b2305a141cc0705e2261460286550ca63004160829d11a217ac1378583183509d63828c1100c602c459e815f02aa478a0c6c16f182602ec4c2818b0e0a30441e4848705e2303460282d701622cf48e58189182a306c209818d17fe0594605418d80c6070407a916882df0634664818d0db605ba0c6c16f0c2218140c680bb130a09d40588b6305062dca13ac0b105e2459c5b5418d829e05941a6418985c6160c2f5416f831233ac05d8985192a19dc67b85cb01622d6432a864f140e2c0c0bf8cc902de231a0c4c6510caa06341de80bb130a193c0c48cb7186632641d382748487086412241dd8432090a0c4c0bb031a194432a83bd03ba2614226867f06c219ec0c484bf0d8703240668522897f26143288655077a0624034807d097e13e428c467f992230941d38501144d062664f8361197e30f41d381888cf7194c327804f009a1c9446f847b10ea21ec2248872889b02ec38282f1031a194432a83bd03ba07144c289db23964bcc06684970cfe327c389804d0cf61a8c352877d0ed61b0c3728729089a17ac382871300d215b4369840700f91b4e3ce83f11a3907764c280b116a2118497f81dc831b02ec058818d0da62d620c6c0bb016206343698b62831b1ccc05d818d0da7040417186d2831b02c45b980b1130a0632399c73301760b8c8b3479d890e4baa3b8c0b1169a06045b38b6116de0b5c24080630792104c901473381760b8c23081010da71b4c189471380c63472382c495255d1b4e32a8651030b0d541dd40bb8176061417acc0b0162059459e40bb830a02ec6068c070caa19441de8bff074e1b4c17a8c1d0c22183430291cf0b3a0d4c37dc1d90ead1bce04690f88da730640c2c1850da6332436dc0b102ca2d62369c185017633ac0418c2d037a1b4c9278cf3195a30b40798c7700c20b3c67b86510caa0ef432786db011a1bcc14a82990536086c94292268de7036c62246db81e6018416780c30d461df43728c950426172c142877112751b4e17a8cf28d6f) (ReplayFast.packedGroup 6 0xdda697c3c508160fba695c20f1a4f0b7412848cf919e1cea692c021004e00b401990df0985348622783e10e3e1cd268ec49507fd345e2c38c868bdf033406585ee9a270e043314d098386043409f4d0587a61862680c2d504ad33ee07c807c83eb07d429d4c0d86fa303267bc06904be00ac0704cf38c9e0df43314cf18c4a18da676c671223d15562a1855499d709fc17985ea99d3188c31b4ccf8a8e333a672c5450b9933866c38fef081e3fc266fcfe31fe6172c7fe4cdb8cde191a66ac66f09ea19225aecb5d00e5334627d8648999f16e42b147c78f8e04943cd4cc9854638a22aec2330ab9331e6638e0d08ca381a663c46708d63c52661c207078132fe3b7914d24e51c0e38187790c7532de044808d058a0afc2ea8c948eab13b48ab47018eaa1c0264ec3850112022c64e4ca5a27a497a414c7b50b5a20a2651c76f229a497a64fc5430aad325e0468c97193e067c0d08e72993f325c044808d1bd606747094c9d840206d264dc5b7048915e62bc861899332e441634c97811202340458e111e7a068c7384c95803600ac12247598d760f0237ec03900e21bf43ac4c938112022c0fe81b499230344062831092270ba4110825e8f531ea495448fd85c6321a114c91312060f6c47e4227844e08a430c4c8d810a0b3493d4c878432097a641d0b30a563e4a63fc0fd055a02ba63ec1d306e20642333c6290ccd31de0818c6d839a0382635c3b5061d31960818c5f839e038262dc49508051da6170831086c70d8c3b44c578b5629a2628c5a70b4229923c0c7810ed9312e87886388ab7150c2ad4c4788ce11946f94b85970a0fba622c0fb1bf131061af849e91df01244774c3d811a0bac0704c33821204346f14c2f823a1a1a616d1d7032930962a68c238c661862610c0cd019617b2059c5690ba617540594c1b891615bc1f84c1981be033412f801f00f92fc62468bf0982f06fc8ed8142982b0dc43864b4d8b9e0e2413d837486df0e8c1b78b4c862b03f4057430f862a032c1874c0fa27a1c52606c39918170c741ba4c01815206e25ffc9cd11d216b44e04bfd97de455a5fcc4970bdd2fc61e583fe97df184c2b14bed8c4618ea5f2c3e317c719f439c4bdb8a96152401a41ff86fe198a0fac1ff03ea03821b4c31906d12f5e10d829297a7021c0428bd18a8617425e7c0610e5a48041409209001a09425e4c08709121cc25e2c08901f603825e1c01d047d07960f28b2f01292f0623e8452977b2f040e18bbc97833d4c0e381c51d752ef60e28f0a976348a43934bad87e224940394ba385a60b7c7194b9d8926072436981ff0a352e6688d813e972f010402f80e7172e0bd46a38694972f068c04a4b9585a20e9c1c84b918c3a09125c7c03f01de09cc2138072971703a4235804501312e1e01f840f07e22e16492807097032e048258425207d2e06207841920852df602680ac96f7175c23d4b7389f214da5b7c095165e079a5b5c6db0c9a082a5b3c1c7248d2d8e075804508de02623a4c051086e01f2274c1bf0212132409f84e90e921b022c6c031022604541db85898b12163430c4b61879e0f3430c4991810a0b5c4c84b5d93020942461c20f11864b125acc039084211bc0388b558dfa025a5a8c74109452d361d1838116892d261738310968b0c748924b41875e0b941894a0383b6280a59ec52b09392cee1e283ee966f00c488e4b3583ce025c597d2290d9128d6128801507e128ae24b88f49417124c1db4a09859e15c42f24a0385e6442a4fdc493080527d6358869893cb490c0f349d7892644721b2c31906c927560f3898d8d96475417a496588de025a4a9c52b03cd25362c083b6929704fc15ed18504ad0aee15e82bb0cc524ee39886ab0d121cbc039800707dd24a616785712252094247ac2f30bdd23be25d8128843b087411f48df8df20c1a468c56d076d091e10f8246919f48f403948c38d1246d41274883878a0fc2440c4bb14350b0e24a80e0857f0b0c33082be90ab1cdc24e47d78d32475492347cb80de443c39947b7890a127a3d4c6890f43351c9234351886a112a1a4c3490c160d423cfd1fd07e105ee040817a8f3b0184936478380c2487a3bfc0e724251df6035911682fb121c0be468380c61a0a0c5c06103151b8604286e08ef703c4986476b85a24a9222ac08708a91d9e03192588dff020437f47658c3644323b1c64f22610bd60df82f48bbb01ac2ee4761837e4b7a3afc1bf256d1d6e24191948eb30204938407380ba01ca037c05d00dd01d602e807480e30174038407780ba01da0c3c083030d093e030824e8133020404c409b8102026a142c08505090fce03183f287e3018c1f8409581020252228c08708a10fbe03183ee87ef018c1fb43f580c60fd212bc06104ad0946030825084ab018412a413f80be04fa0a0c05f0281050e02f8142889f021c22740978102025a144c08505110a1e04282868ddb1dfc37640178ed6005a3a8c76b0eb11ac63b586b08e631dec96346758ef619d238cc77b0e611c5e38c87168e071c6438146e38e321b8a3a7c7510e9d1d563b287548bf71e0c2fd470f8e1e1d8a3a4c70f0e911d0638787408e471c3c391474d8e9a1d823a3c74d0eb51c763af87468d9b1d7c36646798efa19e233ec77d0e3917ee3b385fa802f19f400b46798cf2005a33ac675002d1dc60308b948e67)))) (q (q (ReplayFast.packedGroup 6 0x45ac6b78d5902d235b41d38ebb1aa6355c16780f3037e085c06a80c700b6008c00c878f081237046da898d03ce066c0ce80ab1ace0a6c0c88c7d06ba365c10986eb832a1bac646498d80b626323c7c1691ada0e9c6ab82cf01e6363432181bf0212101c032805b1b7a36dc1e280490f1e0fac4e48d551b3235ac0f385251c0d35ae03280230336067463e8d6a9c0f042439886ad1c0d3aee20287a71aae01946b8916b059e35bc6ac81691ada03cc0df82170212016c04081a307d6079c2928dc11b27019406c80d50a4237421f5c6cb0d8e475439883eb027d35c63d38d6f1ab205a42028217080e01946b68d8d037e190c89791391ce244c414d83a5056a354c02081a303cb039c0f24d5780d201946ab8d889ab7103c85747a7842e10146ac8d6f081e10543d383551ce241023d3c415081e1e9c034826720011e9e077803b00de1a2420a840f02d201a402d878b0f4e40047c783eb059e356a6b7c40522be35bc75d84049adf101403291369ab310140328d591b251f5e0208109037e1f5c4ea4d59880a105488f452fa11a41dc2e59018880b01ac2978405216641aa5dbc38906911016202852f00d605a45db4c2d985a108421390be985b428c21690a8976f45448a241af835e198a4f2c42719f11016297840500d63e6403584211ab11016297806b00ce2edc6b78405037e3c842108f10880b14bc10b80ed0076101c035806900ce3d548028f212092042420282670d1227946a385250ec235c461690ba9eab14bc10b80ed00d601a42108dc103ce1b2c91e8f55080a3ffa7aac06b207d37062928dc09adf085c2978bb71eaa10846b7806b00ce3c427aacbb70a5e085c03580671e4235be0848e71074a4a6a616c1bf021203b401d868b0d1e15dc366812903ce12cc292910a976f14bc10b80ed01aa031c035806900ce008c00c819b034606746b790051e42394c7ab81bf0156064414d835d176e48841568fd720424b1410782d518592ede033806b1e4201a480290491eaa2eda6b7c217033614bc2108d6f01aa008c0c94f5580d6008c16782db05aa40e463e90149adf06740358f549abb098c7e149d5834627526aac085042619e24eac0e7012d14be032806b1b8a14bc89e8dc68a5f01940358dab02d22754032806b22da14bc6e449d5842e0194035916d0a4a35bc6e280f51aba2d7c35180c70032198c4ea819b0346355405685d70155275610b806500d6371407a80671ac206fc8b6852500b627526aec06500d6019c6b081bf00b6275403580650346355406a80c700d601940118019033606746ae80aa966b068c59a49f58082039c4fa51758ac645c630984c4a2db01940358dc11b8935c626c84dd06de20926b6c06b00ca35b46b884091add363603580651b1a36e46e2841f1b9536366b18dc30812374a6abc4091b19354e6ab84091aa545ae6cf84091b45364e6d484091b59358e2098d929abf019c0328d5f0812358a4f2c9e500dd447e035911e81330a8c04c51698a8e158a8b3c38103254596313863a9b7710646dd514b882a42b274bc0ef04ce0b3c39881450d12000c0374217842e3a5c8a5915f882a103c20c90aca2ab084c3ce514b842e3a5c035914b22a3109421590a2a29701ac8a2d0bb084242928a0c2d52431230e13188c29d2f085c03580651d2e371c6e2913d883a36e274bc0651d2e44de6e784091b7d3a5e0328dbb8822102c6de4d698f024a0a6aecd6906fe06426a5c2611a95085e10b8d5d1d2e019489b840902c636a2013c48300ca016c89e8d97010a0b5439886950b8e03640638065004e00642e985d50ac202bc22d8d7b1aa636ec1508467013144f606b8025052617542e3513981ae031c1885137842e357403281631b593a5e6ae821700d601940b18daa9abb085c6ae842100d6058c88f4d5d842e01ac0b190b320c51c0e38192729ab33e3420a8f8e842f01ac10b8d591d39085e6ae840f082a3a5a10ac217042a17ea6aec0651ab235726d3c72b24024464904800b027d364e2068dbc8fb3369c6c947998f32078c3ec51318b8e17142a38568a25f035c06385c70baa0c423bfc0830efd166e8a6832c8b2f166c3038596a24f06fc6f0511fa0d6444e2079062a14f003c1fb4e07825212cc27f4dc19b82444c210806b1c0e429a4fac1a313e9445e3118664a2273704032806b1c0e3722888c5d7221b02a423e4dc18812105406c80d500ca146c6e0510b86de13fa883c38b22a1113e1e4844ea20b070c8af50f9930e1dba65fccbf0c7927d604b89f5025143de2048da8975b42cc6d547fd802a00145d6436f86de13d43fe50e3807e01c41f1867d0d151ff63fe850d1041356e0df87309ab301ac6ac841508423a526acc06b00ca356c2048d58a1671054210905e99b718c41ab8cda9bb710542098dda9fcf10548374fb18baa198a1b7d1490c62035c06a806900ce01941ac817506920d3c88183a306da0dba5c3c3c5170d3d4e7d8826d1fcd369613082631b49375e38083269acb01ac03380651bae35942648dc89e7b16f41224ebb89922022739d06f0aea42326d3c2611b4d30061c38c009ce3035c06383129c67099c1318fbe9c5301ac0348e138a8e1662703c0d901aa146a64cc65f1931353e347872b082a4b0a5cac1c11729352e167879c8d071a0c1284d3f8c26185c1154d3b85320a4c18e8d3786fe) (ReplayFast.packedGroup 6 0x152c2a490210989365e11883269abf2c446cb83ad233a174c23d8d990e290a3e0448899181a06ac6af84c5051e437a6cccb151b3217a46c68b0f22a214047ae81ab0c7f131c262863f17dd45a625391569b2f0eb48d0919d0c46174c23d8d970eda43942e991a30a8e45a42b451a39b1a445a8d0c6350ce61c548cec509152145a64e58c0c9b2f18ec31c84d10b3e2ff2579c5990b2a125488e486f8ba6333a38ac61d0ba6344a1d6d1950e2a2bcc1d68389073e21bc2828b090a0a44ac6cb844522d22c02579caf30702193c30e86730cc6174c89ec50f0a0a2a2238ad19515e61c52194c32909892be610f823e95e730345798453227a117a579c5d3113230346af80df22b60f445794715888a46721d6c631063a0e0457c42a787021bbc38a83a9075a0e240ef8375037209ec04882a6a33f13d48be519d8c3a2bdc58b85091522174c68986731b324544587519b8a8e167c2b34af986ea1c4c57c51998ba615a2897cc0d073244ba8cacb110a0a2c0a8c8c4d122f946369419189a1ea1dbc2fb8986a30b17d46eb517f80a602aa8bec133098d45e6287850515092be61ac8d1c952708dc11a88d895172a2c284850515252a2e57c850f151545de319854f0c3122f611b823511c522de45b8af90a1622f245bc5050a2222da8b6c71306e924ae3098609125545ae052847c95e711f40d584c4952b44941bb82eb05252a3654a85050a1e2a3254aca950a122bea547ca8f0a122bca56cc6230c4e2b62495c25b0b39105e2148423082e428a195d16b06551c06118892a8ab71c042ad516b824613124cec31d073e0dd2435d16b133a145c435516b8a1e144443151698bb6447c8c68666a2bf186c327831d0c6218626afcd5f052522961aa8d1c9147228c282850b1149228e55985111145312e6258554a2a3447c8c68664915f1454457514f8a0e144c5424d5f8a96357a457c5070a1a22ba689c64f1a2519962ed86290cc9451611990f49507141c289850d150544fe283850d15f52b8626b8ae0a27b037c0198292a27317f4300859291a708d44694f559eaa2aea380c701065944de31d876f0ea645342ad84bd065944be3898d1c9a0b0f446824adb89ae138456d511f8a8a176c2e6489986fa0c741cc83769127226488f88930a1e229288fc5110a2e29d244cc5130a1a145444c4cf18b4233c27a9cf5316193096327831d18492d160c98b44a2170e841ba41ff8c9e07fa87cc0cd22b5439e0f18fa695eb2bd426d8ad4a11f35b431d5039a1be455a810c12f006940068a7863c8fd3009c3f44fd785c20a621b4c17906d10ca609183289eaf186c33686629eab136c5544f5389a62b921e9c3d322b50d961c59283227e0d926aad273229e4a0a3c3cd550f0d3c862d4891694ab135c2718a549d77135c2718a569c0f138c52f4dd5869a37060e88117032536de11685689b6b43e431e4d978b6e151c6cb4d998b6e45a26cbc62f0b25364e2ed8a689b1b176c5874d718bb62b1a6b7c5db1389291626d84e5148935b62cd876e9087176c4214d6b81ee2de20b7c5ad02dd359e01082449ac71e0431d4d5f843615a26aec23d0ad1355693e92829a9f232c0928ace982f017c60b4cd58ae6210a340c38b0d01296611082e90531137e26f84e109a6296261dcd410a5630ea4d7c4e109a626ba5b7c0e716dd26460e289908257012409544a181ce128264cc65d193131de0788d4e860f03dc183458d892a1632494c269125105f6078817c8133010c04c4c578836358a60ec5a118ad2596075896498270b9463b45038956140a5acc0eb16b11b8616b86e08ed703cc3b54455890e11523b3c2d90ecd1bfe01c86fe8a3f075428f4c1183aa064a4eac04113a930161ad8cd485eb017c17a4c03820217723b9c083010e304c8958c11010a30144c28c030ee6307430686051aa9065e32781970062462c06e915b03a602ea3fbc1d50fed016e175805a99f7013467d46d785d21b5a6acc5750d05355e24b82ed01c135562ba859d1059354e091832c9a9713b429a4d27840214ea68ec31d069504ae25d812a9a0300bc00e8244991b03bc3414c7d8c2e0d3a628d10f00e12fa60288be887e70f141f947fd89221ada341c7fd0d052df60ed8520966b084c6804b2980ae04e244bc507112d298e83c908f0b96406a44bc5150a26225a316c62d0c4e18ac594498d882a30b24b5c6330a8e164a47dc101062521b61ef83dd11f5215e5338c5114c5214e10782db049d213e07c8b7c908b153c01a48438c4625ac33248058b023472389c2210e251fde08f86868feb3d4c1338d5c8f4f012c20f855307c5147e247851e8bd717ac3d38853046a215a3d3c231046621b22f5c843109e08dc4224347811e019c1a38341044618641e980348bd317a406f85ea8f1f0b8c12f478d8f1a1fdc26d87f48f1b138426b8804880b15d46934027880a009c0338d5f081e105478a46e58cca439c31d44a180822cd21f5c20f1a950dae23387d6842f1d04250405b86d61b92013c4050f4e355c0328d7122d60b3c6b78d5902d235b40798d8d0c8606fc10b8109080e016c75d8d530f1e1e342048dc103da0fac04280011b2e009c4e591308f1b355c16781691ada03cc0b48d6d06aa06fc084805b0f1a0fac0f685251b251e3e03287a7080a036406b878f0916120c2f68dd48f1f01943d38d71080a)) (q (ReplayFast.packedGroup 6 0xdbc41086090a1a455c3ff462190421884282881e8c43188431d86330eda439428288110cca204a8e2c38106ed470e2799156a377136c40451b980d601946e485751bb90d9e18c8366a36f13cc41088038a1a200a8d9c56d170d46be2ec86e499ab15d466a51a780d2019c30a8607069d464e18c85fa9a4f453418c83290bf520962ea91710ad11e363c687ff09a62092183c2d3060d2dee0548b7a915f19c469348a3915e228a8c6c5d71ab9026607480989ac7193c6b151858c6219b41ac8cd0a2432d84890514580be47628a1c671252d369e02f8da698ef12ec1f2479f8aea1e7c2024b85884200fc038476198ee105488c87610026000c5c251058106441289fc30b061203822a6c54d223943ce08e8192a1e313bc2614ce985ce31923c0c78119d1432616482c706120a62850c0f9015d41662a48562a0af1854303834ca09301040e081e4a0630e1410081b89f7b076c1d1462d8c661662312c62d0c490a9613e82a49d2f0c6474b4fbb895a13124f9cfbb13e614244f14fbb8a0a143c4f04f8b811602348924f818cb606e2664d01119923eea716c1db06ed388671090171c720a847e34e219c420a741518e2c9c43388414f8fbc9d2f0e2c1b347078cc61c1c0da4965808a259214bc21b052d38ce0e98686978700bc5e1445f88be368e2a485689b3b04fc00587309af30bac14c42858b960a126b1c033005e1a1c8c980dd22b602ea678c3d108b52f0627784c6974b0bbc12f4b1387160eaa57fd14324bd2bd66d19041081e4122574c575170d2ace31983210c3125be4b78d791c663eba52ac23124bd2946190834a93e343246ed90d286430c7c190496f93e225ba190c3210069292e178825e948f188c7c546e58c461b92521c0611d2d27c613682611b0d26fe6d9903504ce3fea4dcd05721420e9c7d541f1837206dc0f88686935727c492f89aa92ef185c1a54971a0b240c41d38f8092df3f947198d9c92db07641a4492d8226045430c491b92363f941358d9c9247328c94146258c4a2ba248dc26904e6361a3c3c787222d11e60fe8b7288af11e45e084570cd5236652a8a4b09ba2aaa271c8d909c6135c52848d9954a137452348d7846e46322e8c27b088a17422e6c5430b99234e2488ba48b47168c59248a58b5616b44804845814a19c4100838107320612421c50713651dde28389728e9f18cc2ca45f99572142453d452d8b5a23da1efc3df0a59178611b88d289ef18bc27b455b840219b427d853c89ef19b427b85bb0c89155e5838507159d14b61ee8a42899b07f429e42a783fa0922052c2a7235e02948ce82a7863a0a9c2668b1089cb46142ab44cd8a5a133415385430ab6188c0b788d90a5a156c31184cd046e46342d582a709ca408452f455b854e2c5a2a0c54d108914b615391a689cb133415384e512ee08dc8d98b130c4646342d6892c89cb150c8d984cd054e14b4311816f1222141c272452d854e44fa272cab312da08dc2ad44cd854e26e4153894309ca14b431184cd11cd14b615389be89cb0a9c8cf89bc854f141415344cd8a86451217fc0f516f10be63118d62854f0a9c8db89b31612188c17c84db15ea150c0b7891a85f3303438988a50c660be44b88aff046e15042d090f319e10be6311854302de0be48788237108625ba17cc5a112450a9e8db89b31612188c15389710a86235a153cd5f236e0a9c26d84e520422942153c50f136608dc58491b70c46289c31d918d211e1dbc3b6877724fa16ac091914d0eba43943a1874f054e0c9c17c82ff0bf22c0c5e98ad70c4649842669117071a0e9c03185e116f214b246bc16f11ad46de282919f160d45162d69144a367467c58a850d233e2b3a8d7c0a5161546b607b849ea26f084c375c2cd0dd5156e89b84b70972156a8d3d19f162943c631b90f1193d45b618e916d1a3944fe89f8ac0a33f467c8d3892195ee141c55e4907920e14244904ba5811e2e926c6cd8d162d468e0bc81b2980b301430491a2a34f467c53a51a3826613d426151a18a0a2c222e7c5430b9d46762828afca2d70d643244dd79bae327a874c4911a0a456a161c06b058542665b083b69f1743a431d4e07892e146a36dc48f08a50d6e27e835b0db53666584821d1601357e2868ab898470d643234abf8e260ccc1ba4aaf8ba6158a373c3590c95029637380a514eb14342828ab8875b00cc1d64a498cca2c3a373ca4914e90846247845a802f084400b86e70329151610d85449507151c2b34a75814a2af2539ca8314ea143c2828a7294eb29d42848ab2954f18742a38c2294c3174c8b54a498a0e2bda1d4c2fd07512916044808f08f1137e52484df148a2aba1d6c02f09620eb2524ca491c0e2982524caa7157e13745244a6194c2135456f4aaf955e13645274b4da2c215a240bc9bb0a1e14144cd47e5804e1f9238ad0990a563e2a192c323064a00d2333c08b011206da31fc54b045515161708292814b146405243ad8c3a193c191854b0c310a3e24d8a6a843b15142ed8b4d0ccd02968ce828f1abe45441d685d308f6029404487150ba60e0440b8b071b3218fc2b481ab043946762828d5ea27b16dc325428f9abe0a3c89e51518a1e2a22810c1331ebb13cc263428f875a357c31a85d30e2a11ec3398505014a174c40b828e8653129c2fc83289abf2c5c6af8af6914b0e644524d998c26) (q (ReplayFast.packedGroup 6 0x1d9431784f701a2033c06280890052006c046802b0b3e13f4322864b0cb2196c18982c5047e1ee461681f10416325c3cb4c2d811200a400d808b027205740da476580fe167c6ee80d3005a196c27e876489ef01fc069802d107a447427b83b6906b175c87d4685805a0eda186c59f083630b203fc83501a2031441e8ed91eb601fc1898cb680ff1ed476c80c501a20c34138827300ba023c044807f00360234015808b047e3c947df8fc51e8e3f0c70f8fb904be0cdc19984870792106c072856d1da23f041f881c305ae1a127adc6310b3e196c6114f2581a2031400d802b061a08fc73e4ed98b3e336a73ec26b04e609c47d64ddd863a3e2a6e6c08d01160c741bc4d9b9bce154c6f94835906a167c41e8631018a006c03e84fd0dcd20d673e808f1db220d46e68d9b0b9637726cdc08d1b353b6606980d10bd93ade0cf81e69d5b48041f84ea1819e14823dcc089011a0afc3dc883504fa1f3a73ec0d3019e148a736c5ad046a35b49414b99a2e2466257dc5ad173122e645c851115f521de287851710ed35762ea8d5c9cbf152c11d91989c5b18747164d9196da261e4c38d38952710846854987882a347a2fbc153069915664c385f70ab126de07880ef197125d698b8594928704240a04919958a08d448c48e791ce26dc11989428e032a4c3808974897312e46c84e2d856a09026c8c61f1559360630e861b0b8d35960d185ea9577187402882450436090432f865d19f61aec16249a58c3a187c55d8911046a26926b0c71b07c930ee1678250986b48a44ea480189a230ec4008c349ab3469438d48018a5634d23e3c0f11709199e091865f0c36187c33387c7100133a632b82050a7901ce024807299ab132468d430781ee0c1a646c61f21f531461e8915a925b24b401a4bed824649cc2689000979f08dc2724bb78c320cf42ce4ba7851a0de25ccc23509c92d4624b8ce8967b075471647d9967a1f646c04b3d967a099c1318fc8967b3ed41368fea965f017402f80631ac12be62418485209d270e33081b491af188c46b495b809a4282150c46b0542256a4bbc49717e903a615180e92251254e2e9856a90a7197c0d9482185b6095240fc60912ed204e2458d589023070407a86aa8f3f0bb414c45a588160f14109848b0f3d16862d085a5127d203649a88eb046e238a404c2310466270a2d0c8091266168449c48098b5216b458c480780a22be22d2cb1f0b4a2c922d7c5af163d200e07381a313aa2cbc0f747df807a1f7a3ffc03d00e11bde36686f68ff70e140da4291844e0a423fccb510da11fae110858304bd1fa616891968fc3070475b47df84da01ba3eec1970bfd139e26484e68fab0f2424383f08f9300e403847c586860cdc09e47c189de14f23dfc4850916394a183c2d322de0c1a3dec1bf174e491a3d3c7230d3d1e960288245047e1e8e2ea85628f3303d44a947158e2a426a3c8c1010dd11e3624683cb076d1d7e5e783f1001e00543ce470385ce47d487e45f388222cf2272c7030be61392381d1890c7118ee240849e8c4307dc1ce813c89970d540fd813c88830b3c64641c9839206421b7c4650f4d0be619783392131085624184c91a5d061e24383c907dd035608b8c1080e70f1420584bb07c1009e0778072804b1f0c3108025042a2024410802701aa110426880270dca176417c40d98baa333a06ac025042a20240c384d101b20354290816302d2132c8d7836e8997208401384418fd613cc401436f804e01a403380650dca0dbc76c8f671b2200ec73e436f80d6019c2ba91b91f3a3c94750803b81da0bd401d8c5085f3189c03580690a1a0be43d187e10b3a151c29f816f0fbd0be6035806909e61e943fd859d0a8e14fc0b787f8830f13440138187236e1faa0c3d1650eda43940348067030d0af62419144842b0094410836f0a1a18ec3ff4187976e4982012c02501b20354290806b00d2019c41f81870c4611045f6876d21ca0be493090c3201a3ccc73682db0996335408481c7248e085415e42f9830e20fc220802501b20354290802700d601a403390c3201a3ccc75686e505f2335424583f50212071c5cc4441830e2084013806b00ca136c21d87dc830f0dbc3f4806b00ca10ea012c83f01b20354290882100d2019c0118019004a061c09c819b101235941b7878d201a3ccc842815d004e3e9c076844105b61d7c46190511fba08fc14d82b50dfe397a220c2f91021061e06c80d50a4218841b78187101a01a4033870308820e241a9831d0f920e2c1aa87d48883009c3ee806b00ca35a42cf84408e0701ac034806720de3fe41a491a7071235a48768573100d061e06c80d50a42061c06c80d50a421c0c09987908e0701ac03387031df91e461b780d901aa1484410815d06aa1e6440f8fa68e074214264906e830f1e446b2862b1042048c06a806900ce008c26d900d1e66061c0cd81931eb61ccc35f828105f2423c1318852830f18ac41084db00ce3ccc3c8812301aa008c09981931eb6070c08687330d7246c438181868f230dbc41087c509b61ef409987908f7b1f0441080d50046066c0c98f5b02fe1ef444c910321ce1efa310c631104218848dd8812903f203406c80d500d6019c2908ecb09923e72409c6210c12203426891570f1918ee27987e88c430dbc31088210c76204628687fe8c7718841b787e909e6) (ReplayFast.packedGroup 6 0x3d46fe81db03aa37c46f18c3305b646da8e8ccd51aa1443e8878076a39b089c14c51978f1a37da077c0f301de39f66f28d831aa11f7e07787de80eb452c03a41d783ae074c73e8de085073b6414191971bc10a0e4098282a397073c6fe42839b063794141817106660d546f891651bda0e9c47b42838506378466a91ca85070a0c8e551b98d821cbc1fa4283850647342c185871c0237d46c18de51bf203d48dc91cf9be2076c6fe51cd84b637fc8b28ded04de379c87dc051048a151c3d242838192036c643825f1bce007c019807d21f637fc1378def050637b287dcd831bca10dc87d8dfb1be637d46fc8c2d223608528e5d197238f37840ec8dfca32f37f40ed81cf232e37928ddc2df2301465e8cb8dff1aa203b46f880dd16ee2dd46f792771c0246e46fa858705f146e60dd82df091637f40ea8de3186646de0419144a3632e1c6f951979aa203b48cb91af9bc607546fe51a785560c428cbc10d037635443d48df28e1b01ac01680e1187a0bbc1728deb1bd21c346f65189876204128c0cea51be145c626492471bf606fc0b48de4a2df071c528516582020b8c13ac2751bdd45561e38450a297109c6f9494b878e0dba006c1c700be0034904814524aa004412b400d801600344a55103837e440a181c29d0605440e6f081c1068637c23ffcdf92296038c0808d51220637a406587ff1bea455412f47ff820637940808d51037e021402e8df901c610543ff8dfd0d1248f43988a5105b237c45158e00a2ab00cc06683b6a297120424191299bee1e346fa510385aa230a6cec73b0e6e47546ce50fb886a161c60c83fea1cf006c04780c5005a37dc6ff807d1bf210d47d68df4a187019408080e0a14303540dc83812301426e6f2882100ba01b40718177066e0d5419a8de91be20b6c0e08731118602146f3908f9bd64036155830e988f37e407180cd019237cc6238b8508421a4c3a0849d200314947f5c51b1bf93f760e082d10e61294604282d7241120865288fc110423f160a88dee9f8305646f74a519bf205540338483090212146fa8df71c02023c1e5878d0d7a3f04319858f00f22942410c47f16ee2dd46a88177066e0cec1988de9104209ac6fc8dff090612146fa8e010b024262410cd51016e11fc6fd8b7716ea05dc19d8331066a37c46fc8483085637d403b90990d1215b48da88209303093c4c080769f8311fc0478483090a37d46fe8e010796447403d8a029f7337bc19b8de89f6b00fc6f94fad9f5a3ee47da8dec9f7303d41e4848100ca04046238dfd1f7207040df81bd1be237846f18157011637ec50185f31c021cec90083f10aea0d0c6f44fb9988e040449480f500c61204043852b0be61cdc39e87310d9a0b2c94081ec9f6b3ed40df8cd51bc13ed63f58063010e120407a87310e6e204c07a8c231bf51fae16582cd059e0b4c6f58de90fd638027d6c41112513e9e0ab8dfa9b37054c6fd48db875e37ba112c225044237ac11680cd020237b415f829d1f4e10d46ff85671b3609bc46d4fa7806644727b3d2671eb70ed46f74f4781ee128a792c415082235440b38dfa9db30cdc6f74ed1891e3142752c3331bdd39f63998de29c5702148aa4d8382ca37ba60acdf9141315d424580f70f3a35446f7816b02ca37ec6f28c230822360c39d40158aea122c900925507e2005420249299bf6204e0b58dee8f3b03dc16e82670e1f105440945e5925237ac8a086dd0e1e1e742f249298926076c0328c3d06e203fc6f281bf23023782386c57104d2450436e870f0e1a1e762e5912b1bed1c3650483eb890a37e202dc57104d2016c0428083001a37ac6f1892906e20bac14d829480b70b3c030879d07d6489c10682131bce0a6c6f5805b182a1c341b68a949c3f438449f4b5d800200345ae4e1180ee35426eed1591bc1360e9008d8307e137464898dea9b0b15bc20980f70906360c1f892010e7646b428784a29b070f146f94d779bde35d60aa81591aa210646fd4cd582aa37ba2bfc575078a122c1fb45798afe15e264bcc97229636fa64bc409081e373a3ecc37f0fb12f565ea8ea508d637e25eac46f08ca37da467c0f1119e18ea4dfcc6117aa31544df8baa98370f1460d42438c3a090a616c1bf0992050a611c4830a5610442514bf780420ffa5dfc10922890d6e042835a961b06b44d249bf899212e237ec0e50df9269602981389263119431d85cb12371ce44ee84508c77119431d483d89721fc630d861f107a1fc426984db13511fc641e861b0fe2269241ec61d0c3620f44d284d7161a08d4498483d8c3a186c30f84d309b62462417c4c917ed20a65f58d19177e335425c480f892a0eda3f8c4d713791fbe925849e8fdb05146d3801307dd1f661bc81d306e91ee648d89be84cb09941358d828f6b1f643dc8e7d0f6a1f643dc8e7d1aed1ee63ec826f04e209946c247b584d235d23cbc63118451d9620a84091b85112620f90ba84fb374420d90bc805b00b4414881b0a121fc413e886f089113de2f6896a889300b43da85a9105d09f63f384f7005905fe2e98a44812709f40478089011a022c0498e2b1c2211240bf87cc89ef16c43da40d389da131a067c0cf0fde14143f640cf8a12143c407407f8b2a1682016c83d00fe034c01680cf076d0d6e16b9144819f034c016807f223a167c1ad80cf0b3e13c431786e6819f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0a08bc0151bc2017c8dd803102a20b8c17282e11bd237c46f581c7010a045c894920882a300546f091bb020e00c4011802903a22ddc5ba80e12186038c0818df91aa237940df9247228a446404180010d1e378c038811d023e101c216877d1bfd046e014802303a2038400a8de1005e2ddc5ba81bf038637f46f28de3173a04748e3825e82330fac700858f04bd045e92a88d11669005601880151c02045c8e78299002a38041738ded05e237a408c82f31be203bc8dd8def02aa35446ba815100ee11346f2411984ce474208bc299002a38041788de905da37ac1738ded01de0bcc6f880df022e378c08d811916ee2dd42b685890af237d46ff82691c5500563868299022e378c041811b023246ec5bb8b75002a37b417082e31bd637a414486d5080a15b48a08cd51aa209ac6ff857f0af637d22bfcde900c2122c4e480ed1bca15fc6cd440585120a6400a8ded05c637a403081171bc61c3404191bb1a6e272466a8def1aa203b45744289822e378c14c80151bda0b946f882e11bd60d841718de90426037c8dd8031243a0a242e591d6802b3ee414c80cb003a00541338c1504d235446fa85dd1bfd00561f5806101de1c3414c81171bc6020c08d8119237600c493d86f9050210146f880151aa2360c3b58de4802b1c3403081171bc6020c8dd92090532037c01886e11bea35dc00a46e1876e44742b684071a21101606f80cb05d637ac10984050dc237d2386c29901be032c08b8de3023604640188023005206f40e28dfd1bca37c45018d8318260bbc7008d511bda37a43708df50f3a37e2370c1d116ee2dd43868dff0af60eda14cc2990be337c419a8dee85331b848d986e12252045c6f183891db237a408d8119005200bc5bb8b750be215b42c485791bea37fc8e982991c5707148dd80311c56476624391d7a2b637da8e9c1d104d209ac6f690c31aa117c62f886e0a39f203c6fa46e18dc244a60eb8df885330a646f546e19c021b846fe8d370062282c6fa8def1db237a42ba8061022e378c04191bb038a482491e920102aa35d48e58d509a6f122c24491288dc338042b681171bc607141c48ed91bd2018408c91bb005e0a646f582131a6e1b846f7829b02aa35441f58e2b04c62f0c6f34d37810646ec90e83eb13910a6614c8d370525471e2c585910c3146ee8e391cf237638028e7d1b303a2148c6fe51c78596008c01481d11bd20b7470091c7184203828e3cde905ba46de70091b3892e37f248dc4851bee2f5487f85cb078e246a8bbc4931bf9443e2ec820d003e15b42a7863304b616546f48c0305ba095c6a891b50d12443c6fc492b863e24ac8bb51af838e48f402f81d714a237ac34491a50016004c39882db05a237a46f691651aa2244c2b6858f0eb637d26e8c1c700be075c8878689247a46946a392470016004c7b38e010e0a37d4241875b14a215b46e8510f83ae0932003c1c700be075c0008007000600f49238de70d82475447e872f0ada1d6c6fa858f1c023d9e24282df24113ab60308deb010a1a243988def18a337c40e38de103822ba60a88de48fff122c2ba83f0868f099c01340599be637d41e2848300c6023c20381d703a2123c7b38e0115d2379402c80650202430c98b86c505ca37a46f58df10aea07047568a5080b3023c2478f671c0237d46f981d116ee2dd46a8910f0ada15d46f488fd05c64c5c6f380591226097c6f5802f0ffe31441a38de0a21f120c0eb8b8695d337d42418df303ae07446c181031aa24c5c5748de89ecf37d46f982e7221e3d9c6f2510f83a2123c17390c31aa2120c0eb91b30906018c0eb87fd145637ac6f8808503820b5c887519783ae465c6118df4a32f101c29581d7094a118c22c50ff83ae37dc5ea84810939369e24a81d105ce430c00d802d180637fa635ca511bd5169607680708aff15b46c18d511bd20b742d282631bde379c63582ab1bd6084c0a88de11be6132412b91fd0afd16966f48def21fe0b846f585a51be530963fb8bb6850b0b6414243ef9b4e0fba4ebc9d7232e37fc3edc021180637b43f58d831bca03cc1e58df7010e37cc1e6803116ea37e423b8bd50902204c6fd852b083a12743ed87370e623f740de8df11bc627ec6128e32a32f275c1e58df308ee2f546fc841f148130ce0e882cb05a6430c6f6473385022cd20e8c7331aa207446fc8def02d637ec20e8df28e6707446fc84211be507466fc81d71bfa07640ea8de11bc607446a8873305074464347824c83a337e40e884811bee46dc6fa82831bf610cc35e42839bf237f40ed8df103b237840e78de503aa30cc0eb852b232e1ef20e8d1cf1bf2075c0e88283238d465e06480db074a0e9c1898dec85070a0c6f480611bf2075c8cb81bb05b6482492a8257002245128cbc083235d443e9048e7da47a2e121b7d209247a09365c28df283af03c407a8e7c83a315b48db8df51bf207446a88d831bca075c21a84331bfe37cc6fd852b232e46dc6fa878d1bf20a0c6f480610376036c6fb8bd5078e127439d87370e3e1cc41b782d5059e379c6f58ded04360aac14941d7a36e37d406e840283a307441418de905b609346f8910f03ad07466f98df9050637a403081bb170a1a246a387310106002c6f1924703a237828cbc087232d472e038800707e12cee2048b3aa36f471c6fc8483050637a40dd91cb1bca) (ReplayFast.packedGroup 6 0x37c41348213044a15b41288257a4aa1bd43b542259b06379402d8e0105e637c40e082ed1bd602146d38ded00b237fc1788de904d2018416580ef1bf21dac3788731090237dc1e5880e80b701646ff802d00ca003402d856d0ae215bc6f48df5122637ac6fc81d7090a08946f380510432321c01a80cb07860f2c12b8df31bee101c498422580b237fc02d856f1bea15c46f4856d0606032c112825e860701646ff805b0ada15bc6fa8df9090a075c2b88de9122637ac16c802d1b0637940e88257080e10cc6f98dfb0a56128c48d873f091a1be498b8ded04de0c0a12bc07d18322fda02dc05b1bf106566f68de703170b848d3418985a6482202dc929031220b402d8df500b237fc20981d70916018c0168d831bca308c39d874124020fc41fa83c9099237dc6fe8de1080a123c61986aa8313016c6fa85d900b2165c02c857e80b745dc02c8dff005a0194006805b031237b4134826f1bd2379c0288219006a0f3c3d2418980b237fc0168c331b06379403281d102021b1486193171bd60b946f48085042637c403081c11bf2095c0eb92551ecd016e02c8dff005a074402d8de9031237b408093168313016c6f48d831bca3a946f881c1074e37e42428df90f661ebc183405b9bfa01646ff802d1866360c6f2805b017e07040de8df10bca378a02dc0591bfe00b46198d831bca06246f680ef03161dac6f883eb00b5062e03080591bfe00b4032800d0dea1bc492a8bc904a234ac6fb820d1bce0f2c0288034831301646ff802d186601940e881010d8a430c6f582e51be2450436c922f001a07440c48195031611341cb4195874a450436a921d04260e2c0ca4189801a07440c48391089b378c1ae868682370b3c24184130ae63d1c39d920124aa28d202cc11b1c0201646fa8435100a1f6c6fe405980b237b43f58cd51bc237e46c18de503ae24a41c7c483037e1044264838f001e1fb208dc0591bda1fac6fc81d71b06379466a8de1037e017c242811b1bea204c6fd8c23099236721c7c411071d046e21a811a888310d42c38c19080501666c18de521ce110470080591bdd11066fc8d831bca07446d384411bea3eb46fb40599b063794873844d1bf2360c6f284351bea3eb46fe80591bed11366f98cd51bc205ac6fd844d0992046c6fa444d9bf237ec20e8d831bca14ac24281d719aa37840df8a530a6e275c6fa8fad078a0fbc6fb848f1865110624882e7218510166f281d1037a37f48508de28763360c6f2852b1f4d0e3e0df84c907dd0af62418409110505166fa8de9141246da09fcdf91bde02de19b83331bc237446f840759bc2071c6ee402985e2160c67b40159eb63792001cd5101da37947e28de101de37b41718de904d60b9c700857105c237ac8a091b50d121b6488c80b5248e000c03a400d806202dc6fa800d08fe4762006cdf9001a04fc6f2400d816e37d415e8de91e4a00a4011800d1c0237f45a88ded028a360c6a884410ada00546f091bb00be0e3c894844d1276071c5158df0828b003470082bd1bd237f40118029027e37946c18b511aa2099c6f6413f801a38042269129071e00546f091bb020e06fc0a2400d9bfa0034894838f016e37d400a8de12376041c01481d1027e37b46fc83b11bca06fc3b08d512186123c6fb808702890ec6006813f1bda0e3c00a8de1057a37a489491bb016e37d42ba857a827f02dc6fa82bd182a37a2006c38f057a37a405b8df5002a37848dd813f076238042ba800d1be20b9460a8dec827f0e3c15e8de9016e37d400a8de1020e02d40778ded05ce0b8409f8e011bd61afc2ba873287630e3c00a8de12376041c17982ed1be237ac0e38bd8871f44a405b8df5002a37842648dfb057a37a46fe8107071e06fc6f28d830a621b746a885dd1c0237dc2ba83c91bf21d6c395911922e237ba0cac19505360c3a1c7c0151bc246ec08391451bfa00c4043866b1bed0ba68c38b34857b37f415e82e91bd602148dd82e31bda03bc00a8de100be0bbc6f881c70e621b1c06f81d1076237941d381c7071e146a1d8c2bd002a378406f8dfd016e37d420284c9076237ea202c2bd05c637b407780151bc20bbc6f881c705d237ac04291bb08090af66fc9129002a37848dd810708ba35446c18de5037e0af4700844d22890af615e8de3023e02dc6fa8031003a008c014802f16ee2dd412f8ab30afa15fe6ff91651b0a37b222ec0151bc237e489491bb020e15fc22e81c723011b7624b83b08bbb123c884457f816e37d420a8dfd0062074404380011bee01c4247845b0d26146c23187410a4a12722bdc00d1be237bc1d79266889b00c40438df70922456a202c10702890af600a8de10386020c05b8df52376041c89482bd1bf10d1e5158dfc8533120c6fc428980f6046e4eb8dfc822f0dc46f540b7a2ee00c488e811b22321a3c1a38d51016e37a408b8ded1bf20466077824c822f00bc08b82e3023102de1a38d510236446434786bf0502101c8dd8289053237b405b8116868f046c3608741080e360c2198de51bf237cc6fd852b232e43fa14cc24d1bf10a261338347000a093a08dc407002a37841448df1053202d405f81bf022e37f46f28ded1b06354408d8de904ce37e48dd803103a20edc2b682550dba1d0425185250a41046e177811a853300546f08107248d0a2600a8de1020e2d9a0a8c26b16ba)) (q (ReplayFast.packedGroup 6 0x37fa000c0c700023a946f44001816e000c07180ef1bda02e41d2800111be1a42000c0b70006038c02c8d5100de01dc0008004817302dc06380151bc2000c06581d1017200140e18de300ee1a248da83a30ee2045a03bc003002a37840df8de501ae3112002c0ef1bda02dc00a8de10006038c06680591aa201743989209237a290c3449255000a01dc128840707da15b42018df4817300546f0800301c601646a880b922b103be05b80151bc2000c07180591aa2040c6f281bf22b102de00a8de10006038c02c8d5100ba099c6f681031bf237940df80b70e621a2407740b7802a378400181031bca06fc05b40ef8006035e0718059049a3542063c0151bc237c40e3800301c601646a8805d1bf20dbc05bc0031bf200546f080e300b235440058283248d005600a802983a2000c0668059020a08147f540158be2000c0818de51bf200546fa882101c601646a8805d03823b646f480290ada15d47008df3188e2e146fb923d0ffa31aa014c00301c601648d88d50802b3f046fc8dfb1042000c07180cd00b235445bb8b75085600a470080151bda040c6f28177016e0cd419d83311bd237c484c82db038215b42c081511bfd01ae26d84e1142900a601480151bd900a602c8d511bf610ac006800301c6033406380c516ee2dd4081817706760cc484d909916c21a248878035006e01c200ac05900060bdc7e28104800737e400a8df5000601d46f482cf00b2354413380290d1246d41278255000a15b43c68df701ae37ca014cdf900b2354408c8002802b37e41f4800300ea37a416780591aa2099c07781d10f3a051420a84831c021a0c2b680151bd6023417680e100ce3784035878b005101ae0e383471be100a602e926e802b01d46f4821300b2354420a800300ea37a4167826701de2602001c0591aa208946fc8ded005201ac0e8813f000612142408e011bee0b9c04780e0800705340018deb05aa021402c8d511bf2075c6f6801500ba0ba20a6cdef1bda2d04628413f84ea37b2001c0591aa2000c1318194800737b4014806b03a2000c8bb86c4800737bc6fc8ded005201ac00a80031bfe07446f5914124aa053409f917701c104fe6f5808f0f5604fc6fb414d9bd602140eb80591aa2017417382e51c0237c46288f66827f160470085cb0f59016e01f80d6805309d46fa801503a237e409f8df7005237ac04686c5262e37a40c580671bc201646a8805b02fa0b6c12b405b837e071c02d40299bea005402c8d511bf204fc6fb88470e5a0a040148b351bd100a60a6827b1bea005402c8d511bf204fc6fb88470e4e277413a80031bfe07440149317181a380404582d90b9611546f1817d03061f320a6c13f1bee37d46fc814d0dd237a20a6c01500b235444238727243a084c16a817d029a37bc7008c51050a0b948d5413f9bea37e424180591aa2075c13a805d03a2023c98b8de9027e062c6f58313029a37bc1728e011be2314452892550ecd062e0e88e710d8904fe13a81d1011e4c5c6f48df5002a04fc700818b04a637aa0c5c48300b235440eb805d1bde0ebc6f88c5114a2495459a413f890601646a8841503ae005402e82dd027e098c6f38def076a0ebc6f28df10382062c6f58ead14a248048e5427581be09d212bc8db1be104fe02c8d5103ae1c3a06bc421119d016e02d8df0802b00540a68e0100ea37a42ba8df5002a05347008df322ee074403586c51bd615b43c68df9090a075c02c8d511bee2f541e385cb08a239f439a401580ea37a42b680591aa2035c5a483111c02037c16582e505c215d46f58df51be600fc00a83ff17e20f0c6fb8df9091201646a881d7084224c200ac0591aa2101c6fc81d7090a3ab42d2801481af15b40e8830901ae37d40358dfd09261a1407040d780ea37a42b685750bd23802001c0591aa2000c112407580b204fc6a84003800600b40e885710ae638046fa82e70585000e6f7800300ea035c519407580b235440348de904d6019c8948df105b601d2001c02d00b235440e8800304d637a498b847f225237cc8bb8b871be9000e02c8d510006089609f8de88447088c12f4003844a3804016805903a2095c36280e11bd6000c8a091b50d1201646a8914b00b2384212bc2dd00b2354423f912904ae45dc6fa425788361a0a112c02d03a20b9c0708df900b235442488df7092a37d4423872f0d2610b40eb807100b23ed46a8405b8766379202cc22500b20e5c6f64059844a016c70080591bfe00b403281d104ae0bc4183422580b237fc0808ded1bf208946fa841309060c0c2b683911e8e1cec90082bd1be50e4606681d120010c0e1128df500b237fc0168d831bca0c0c6f485730722032c06680e30202474c6f68df902360b3c24184130762449c3af439180b237fc181805b1c0200b403281d104ae0e446f642579bd2089402c8dff005a01940e8825701c205146fc425780b237fc13482251bea15cc02d8e011b06379417682f31bd637c412b9140872f016c70080591bfe00b403281d107230b9c183d1b301c10c0e02d8e0100b237fc0168d831bca01940e882f11226321c8818deb1bce0c0c070805b236d0c0e04282251bea018c02c8dff01c604046f68df9059a0a741378483244d0a2620f863a844b0a2402d8e011b4e37b424a80591bfe00b46c18de500ca074407082cb05e20bb41798de91bd6) (ReplayFast.packedGroup 6 0x136c511439586020864407825f01be036c0688a4b174a1e3c03d87490b3e0144032814f029605543e28147048a00d42de8d250a460e54367839700d618dc3b687431446133c25484ab142d1b3e13a8a1d144a134c86d43958a4a0e52180c219101e097c06f80db01a22e943c7807b0e92014403287e9048a16f4180814f02aa1f140a380351a4a148c5b98a29072b1d9c4b84301901e014410c87e9048a16f42a8825f0596292c5d289130f1e01ec3a484410b3e101c116824b00da1fe411f829b0f4220b41808f07108e204a180c0f303820c040f682770d9e1b7c37181e1229a1de45ca839524be4a0c4e6484781e61c8438f86cd0e7607b43be81c11e1d1e8677587a11dd23b947768e671db63b9c57c80f50382012404283c509761cc46b0482d81e60e9c7838f0f10262f8c3be47f9901e014410c87e9048a292c2a8878f00f61d2422084070ff205947638ebd1cca3b147648ecf1d8603dc02483c509761df45f183e48ff33be477180f70ff21c7c39d877d1e011fe677b8ef51df61fe47344821897601241f248139cd63c147848f030ff301241e28c768fd30864407825f0596292c5d289130f1e1104203815b0296057c77b8ebf00c6204c3fc8f311dd63b7c783848b01e602140e087e890273bcc1d38ee28ff303d424180630ff23c3c76e8f0b0efa021439b873d0e621b341bd81ef0222066c60847f981ea07043fc81ec901f01443f048039dd63af42958eec8f5b296416243f187e203ac07a8e0287e31f6c24e873b0e7a480436683f10f5a3c447048b8b1e3d1ff63b38f328fd7086487d47e18432463a112ccc7044a382c2378f288fb71a6434f92010e820fc424e8f230a563b1219acef11dd20cd4773452d874e14b23e6c1bf248d189602086248f972e5c743476b84322e9448980510ed608fa3e4c5a911ed1ece1d38f088f5f225c28b8a7a8f5b412c7b98f4f1c6e14ac1b747ab89ae138448e47a7843225ac12247a180be018c774479f8906121424090b88f3b0e3c827478b8a462dca3c1c48b2372050a296ca2d0a5a28da3bec48509450d6e0e3835a8ee30a6c5f4476b86fe302a3b4c05504891d9e8708b1515de134c5674301874e0c021bdc37b038606fc0e38f3e86f70dec0de81c51d810dee3f08eb4827f04fc1bd47659b1a2c422f2c5e5113e1444548428981ee0a223b0cbb116c51d7e0468d568eb7328c31b473f86fa0dd2150d0791c92406c8348fcf14c60a8239ac065009e24b2399ceb321b242dc7d58e6321a614ac23788028e1f053c1a7470d890a35aa37bc48b170d1bd671981b08de3446c68446e9810a0b3490444cd8cb2133213ac27516611b862eb847c8dbb09342ce46d9a2ae184c8cc46d581fe112a011c38b00451abe2a380b68d0b022415f402387564a5494140198032008c03286848d57035c17783308d0b04e40b94301838203cc18086f703d91a0e6b981551d911896233848102f51886883929f1d2d17c64f1851110e51796287851711750c6618c82351bad17761d38f028b4727bc43e8125131d0b5e16d82d71fc515fe0ce8b128af72b2c28a88c688ff182c30186110c2e4732113c6150c16184430b822714b21e7c2ca445d825a04d401a436f837a0dba08dc26902350e3e07a838e88ab104c3b2444f890a46b2226c487089d05361ac814c880b120c59d44038112481a1ffc0e50f910fae27c8ce8879f0d5431043978c6a0e5a1d8c38321910ebe2779142872f188c312439180ae451a1b7c0e71d6d0dae12f82cb22890d1e03a853c83a7074c61e433b85da2f5a19ac40d18350cc63048c7c818f031c6dd8c96818f031c1988425083a3712198d0a3085636e2063c0c721490c4e5d6906a860f13d48b543038aa216fa174c72f05790b8648983748457096c11542c38ce214f214cc12323450a0e2eb81fe850318747d840c7818e42ea13acb250bb62caa08ec31d023a0722074c26101d1099650f8125110d095e241849e84ab01141f087a7012d00a6014859484a739e47b08e231daa3f641b58fda8453107c1144251837e079a112ccc71e25081610282251211093e048829f199109365b0911c845311bc2a98a3e844b08a410283d911fd0816436822883af456c23b41d18ce233ca0cac7990d5e23ba0c5c1b500a606ca0c4c111032502b602980ac83072d842004005800a060c2d585a71631060e2d18b1e82ef2f6c2b3415182a2403c7f082631bbd05461328d9504e23eda0a6c4fd0c62192a0a2c05700a205ca09fd16706e90466047848f18bd045e32c8661077104161be83ba81df0c7461740d78c12185c1a640c7992e10846e340b989262df205bc5d50ad101de304913280eb196423a406f8702193c02cc61f0cc500a630a8607069500561798c6c801b03cc0c44007870a0ef2002c857183a29ba001c0fd055a1da2000c029001a37a48c080031bf200346f48005002a378402c8d510002030405e80e305be001c700806f0d1246bc3d0400d9bde00546f080591aa2000c07180751bce00f400082db1be20b546f58005001a07443e58de306e21a1a03ac00105b637c41678ded075e0b548474005800201646a880751bd20b3c16d82d504c637b46f88deb1bce37bc1d7900c8003000414c8df5017e00546f0800301c6033406580c500b2354403a8de91bf212142408e011bee0f2c8ac91d3129a))) (q (q (ReplayFast.packedGroup 6 0x3cc47078f0f08220ccc19e81710e6a0d6c1e18f2b044a1f6c5c58f1c859b055c0b58f0081df3cdc1a1909e81a30a6c00786bb0daa33ec06882cd01de0c040aa815721110b3616682d905a63da47139017172e058473f42cd866a0b348138e2f1ed605845cb8e80866b415471d8f7902c22e5c7444301801e1aec077833481a30144007807d0196321c2b680cd0d7603440778301066b3b841668ef086031344028800f00fa032c643857d043218cc06680c9018a1aec36a824300ca0d0c1a089db048a18642db824b8a46437c086c53709bd03be00786bb05be0b641698edb0686404a068c0c1017a13240a186c10e5e0fdc1fa83c3079210448ad90cb05b24092007c05104320be400782cb231e321a035c06b209e0b6480a406b859a0b4c811400f85f21104035815f0496056c18084070432043423180ef066a1e3c489825f174a0344007902f01e63dfa007c10720d641f424584c90fda003c1f74107837e071c7c440d182be056c06880f701ea3db2068c15f02b604ec35580df01b603442ec805108a6041a1adc08f0c320f4439a40ef85f2014410c918f01dd0ce6855846f1cad0cbe7cb846f1c3903be17c844100d6057c125815b060208643c7891304be2e9452580db01de420a086c2f900d6057c10c8051065e04343f08a4b2105043619783f305f21104035815f0496056c180805104321f84489825f174a292c06d80ef867242240af810d022203bc09fc13f0d0d043607b813b06f60d6c086848320e5043602f9145241204348ea8f59185a3d121adc08501063d32083c15f0276415c03283d50f3e00d4083811106f61e2c8a2852106b50ce619c905487e70be40288219231e23f2197c2f900a208648c7832e872f43bc0c4436b890a017c04181c3021a1c348a280f51ee50d6e04280831e950cbe125806b02be0c0417c84410432097c06f80db174a244c3c7815b080e0cbc2918536865f017c29087650e2a071c83f832f0e1a021480c432fa09a41441c78f7685f301ac0af8301027608643f58ba5095507967a890691f0a39240e181e484ef262c17e8a388497058403541e5808a067c0f24179890a0b4c2f34121a1820fcc858406b860204ec10c833504be2e94065806b0e9205ac255406b866a014410c8245024216f42cf806b00da05e2090c06b060215ec10c833500a2097c12280d1174a04ec1168065024105e613a8397045a092c13b863882830dfc1ba41218ed60534255832f0f4a184c5ed84c3024205e4340406b86d6086419a8a4b1226014412f82450aa20b2c06f8ba50f1e0c04203806b08820504860904f1d46425c81190ab01ee042425d8049038e0d6c923879f0d7219f441083e70786118c22d414189920be40a09093208e407c85881c701ee021424187ec85f3250c0a181c71d2505061e286b90d8219f43978821042a3aaa035c36b0af6086419a8a4b00a2097c122855101be03445d2878f060204ec203824300ca1dac0a684ab02ca0cbc3d286130c1a2f6c26182f9020e04840bc806b1d123de4823904f097613244f684e913422ac43108a1480d70504751909721563e7c25d83a701e601ac50e41418992050435c86c10cfa1cbc0c3863721263e5c1d380f3144a01ae03587bc8c6f0f1441083d31d4d0dae2bd8219066a292c028825f048a037c06d80d1174a1e3c180813b045a01941b5876b029a12ac0b2832f0f4a184c5ed84c3020e04840bc868120aa427c7d480f3074e1ef4292852121b50dae10c833500a209143c78301045a092c036859f088216f431b8a4b174a244c8689055213e3ac481390c7090603dc0e38109010a0daa31bc275072e18dc13bc775251209dc8df457b84320cd4525891300a209145d2878f060204ec1aa84cb047e04f406b84ab022e0e0c0b382070986167c2de82c5109e11d422287670af609d44e68acf11960494758457b872e18dc3b7875d0af61e7488f8ac70a2a23123cecad10a2a23323a1cafd0dc7142454b46df85fa2622312ce6121ba427475790cd01d60b7c31245dd8f5e229a254d0df09890f961e2839486731e747bc4335843201448c787ea86030864180833521f60864028806504be051c12280d117b61e9219ac301043212a45d2833502be12aa19ac3010952053410c8ba50f1e12ac0b2835502d61e9430984c30dbe0ce419a8e671cd60e9c73243399d9a3c341d38eee866b01b418084a904321e3c0a68051048a2e94255835502d61e9430984c31496059436f832f04be183419c855101be090c19a83e50d0612ec2ee8ec28d071ecc34143e5958e3c845674335880e3bb477384bb009244847748335078a1c9c33e83e48dbf1b8c78d86df1cdd1b8e51787c9146d1b7e51788f7146e16a44408f348d0309d41cb86df0dc6176c4e38a310d02281a371c9cf15a225045788a0d0b52135c3ad46df945e2c9c5028681138912ae82b87a489530c043f5439580c6122c90143018432203c12f80df0602036c25486310c120e5403d87490a4a148425546cf88ba130a254c3010432203c12f84a90a4a133e06f80db0a3512a610c8051101e2e941ca8245047e175479e83010a4a097c06d89130f1e01ec3a4824309520e9433984cf02ca082c1a683870c2206bc16244cf90061c541d38eca89530864525852504be12a41aa86ab0957455c3fe44a99e6612a413a8f3a8953) (ReplayFast.packedGroup 6 0x3b1c7c78e191f4a30dc26483c5081602042458395220a3e8c0838f430a362edc8c280d10fed03be26886330ada038c06680c901de146c8c2851d01a2050c2648c2d0d821cbc090848b214e305a090d0b1081604820a1c56d1e62383478a808108160f940e081bd1e0e309475c40ef9e5e435472d84c90916020460b400b80a2003c03e800b019a032429190bc80170144007807d0196321c3d380bd021a33ec03580e30daa03bc7048e171cae392c02f81bf0a561efc20e877d0e761cdc8ea873100161f32077c051001e01f40658c870f4e02f408686bb00d61b540a18f11083a11bc7628f2701de020429581790fc61c32086c4d100a2003c10c807d0196321c06680c9018a1b54032814b028e091401a85b70a46349408641799dd240fc0a5846f09423a1a077c14300a2003c10c807d0196321c3d382450b6e15840bc80bd00a2003c03e80cb190e019406282190f4e15f431980cd01921b541218ec518620d040774179828602f40078cfb038205e47888343212105e620e846f08fa29020a1c081017a1344028800f0d7601f40658c870c661e9c2be806b01c61b54121805f0276050c7cf8c311f1a121420e846f008a127c5bc836b0e72071c7a092291f0e025c1998bb703360e5c0b8414380a2003c67d807d00d6038c11281431d46057c8394143801e33ec028807d01c601ac11280bd0a5606fc02f8081090a1cc434a873702863a5420e877c8287057c5f4829b16c6417a05ec143017a057c0b0906c817b050c0078cfb017a39540b58e3e817b050c028800f00fa1b5405e86c31f3902f60bc8143017a017c028800f19f601f403580e3037e08947518e95090a11bc022877102f508960df808102121f5c8a28485067105e60a180bd001e1b5467d8e5321763e640b08e9d0ee22e5a0a1c0bd00a2003c67d82190daa05e4112814302d63e8472c8ea9047e0a6c5cb4143801e33ec0bc8e4300a2003c03e86d500d602f40bc822502861b0c7d141438102003c36a805100fa038c67d82af09161dc40a142af837e45140848e8c844b057c0b0907c82f302f40358051001e01f40658c8704321e9c2b680e30d761b5467d8225055e0acc20482bd0e561cb488c874d02f2057c0b08e4482f3167c2b68245000216dc08482f5248e38740e381790f0229ba159c2af001e33ec726816b1c790abe00780510daa01f407180cb190e15b403580bd01020774157816102d60acc3618f928567120c0df914502123a2a157c4831f2206fc8a281091d32057c83241dd857a0abc39385512452077414d8b62844b0144112816120aa3dd471c9043037e0204125c40907c908961228551044a000470a8e3505d20bd2112c48301020abc7b88e85037e2efa05ec051001e01f40658c870ada1aec36a8cfb017a092c1128ebd1c0a3bac77681611cce068c773896517620af2157c46f008a10241e282bd1ab20f8a112c0bd055e05ac1258ef9017a0144007807d0196321c10c87a7055e09142db816b0496167c319822d044a0d3418b82b308123bd2159ca6f1b6a2662112c06500a2003c03e80cb190e031410c87a7048a15840b580bd049615f431980cd19f6090c8b18bb721be11f4678822514f6141c54442af8496003c36a806d1e5a0abc0af8efa855f05c419983550d063c5c2048a1084970144007807d019a032435d86d5068605540ab87c512e2148c29b907d142228a42048c82817b1dc405e8f2302d63bda05ec00f0d761b5467d8343029605540ab89711d3e395484a8f9b03464122035c00f0d761b5467d80bd17d20a6c03582af04960d0c0ab909505a2412a157c2af05a6395c8638f9f172e058475142afa0963dcc71b81610f9501ae028800f00fa032c64382190f4e326c035424b9e4e0b4c774406b801e1aec05e806b00a201f40658c8700ca08643d3857d17d20acc15789850c661b5467d824301a21eb2077c4d104961862068c4d1018a0c7430c90df09be03063618536817b2fa405e8051001e01f40658c870ada1b5467d829b01a203bc0608143059a3ea40b08e7502123e5c1749246859b003c67d86d500a201f414d81430196321c2b682cd02be058484442cd859a2e5c17a8e5105d30ba436042cd80023a6c3b082bc828743447d28e5d02c22e5c75540c1818202f426481430d821cbc1fa8d2f082242c2077c0d100a2003c03e80cb190e02f42b686bb05a603bc26487830822102c82040ef81a2003c14d86bb0daa33ec0778051001e01f419982d3019a032435d8523206503be16982df17463dbc81e8b9702c23a0a068c051001e01f40658c870f4e03444c2829b017a1aec07782df05a60b34180834302ae40f2180c051001e01f40658c8700ca031410c87a70afa18cc35d86d519f6090c7768ee51d7a38140b08bb7048a399c86f85b70082068c27f852516dd0b3607782d305be0144007807d0196321c06282190f4e034415982af130a0a6c060857d0c6615b435d86d519f6090c26882cd1dca3bac4018333067a10440b8873506b60f0c3d6822506e20fc2166c2d305be02f400786bb0daa33ec1a1814b174640ec7b78e830a5601040d18b6e81df003c35d80ef1de2055481b40ef80a2003c03e80cb190e1e9c06889850536030416882cd01de0d0c0aa905c81df03bc028800f00fa032c64380c504321e9c2be86330ada038c36a8cfb0486)) (q (ReplayFast.packedGroup 6 0x15041f9859f0b4e18842d746258ace184c8ab44f18a82169c2d7859f09e118862b38613238517ae1c485ea828f167c2ea823d028e158a2d7c5410b5d17ae4a091bf148d179e12f82e3058116be2d785a9158e143458745af925e143448b45a78b4e24042d48a688b4f16c42d389388a830fcc2a085af0b3e01e4278c4f308850b363d584f080f3167c2a385670c6600b403c800b1c2616541fd83f917ea0b3428e45af87e615044378a728b570be42b3454187e6151c2cf87a30b56167c1f985970b5e037c5eb80dd0ba619842a3863317864584579825b11ba08fc02a854103e217922d7d16109ed16ae8cd83f289ef151c3198af3223a097427b411d8a8e18cc08e81ef092a384a2cbc3f30a8e16462cf85628afb0cbc8784453803a15f42cf90590c3a00b42b186130c1a181c229457b825e1312170c65b05c1051e016859f0af6051c183458b8c4e2ac226dcac109b62ac22bdc6150af515f62cf856a8af7181c1a7834d023a2e922b2c0cd01ba082a2b0caa90a0e2b4a2a6c913190e0b02057c01d015d088e06b82228317062c05787fa83e707cc1dd4541814a2d1217cc2f908791476354834a89e3243426d8910873f0e7c1d080e089d3029c23e44dfa2ae12b419784c6895718cc57984a9895a455a24fc5970b2a124c2a6448b85821da4162447f8b6216ac49b4453866a13121f9c63507e603442d6845308ab115442844538b5a114c2d6845d8a0e249a1f7c31d07dd1156285892688a7408448b43f387e61126460850b15f904161cc8104805318cc17282e700510fd692f8c0f12890fce31a80d115fa141c8108ac287e313e416143ef8732375444c43df8c66165431683fb0bd90f561ce80e0872f46745854391872e0e4444643d194d6150c0b78900836b0e1c05481b4800f19c41008006879f19c466142c384020b0a10fc2c5043e1da21e0c50b14b90ec64cc8a6f14ca2bec48043978a16145c51e43918a1222221bdc37b0722119c2328e3c872341842378e4086f7390c83a846b20c50dce34387fa86d70d040524229870e08a20ccc19905810d6e30986170db90d060998bc080330064254433d80321d7a19cc0190d9d0cd600c8390865f006422e41d38032074a0bbc01902ed046600c8118864b00642a0401580320052190c01915650c1e00c8bda8603006481c42eb803244fa174c01916a10b3600c8320857f006419242b380321b12157c01918c90a8600c8c3c852300645e242538032280a070c01901c100d600c8034849f006486f41f5803203740fa4243979e2552114c5d701520b1a113ca4f07be299a112c019011240e44d241ef84b61d3a0f4c3c507c102d63388385243501a61308b4680cf07bc05a81e880cb1754646401980ca00643d8882b107e16a43c385db1065006600c8359107101963f2863300ca16e4714406580320d643d887c3104e2bec41c4025870e17547ab4019804a019403387e509f205d40fe801900d2019c1989156840b09b46c741e58c320dcc14841918322374c6ad90be83bb0bac23f4191931a11546e5417b8ba645d20bcc5bd09e2191432c8bfc828718c418341218c1213c4899411d8a9608642b241078e02239a077c84f01730efc654400f820e16440058441150633ec12d825d001e04043c8831100fa0e9466d829b003a013c06880b902ae059c88e80dd092603bc1cc86f50322079479c40ef87060eec1a68659063a0ec205cc29b020e447422083a50b22163c24684930e66336c0a783b3040e07ec1a680d7023a130c5de8f3909be017c090400f84ba041c00584411506019400780b901fe059c0e6807d0e12006c06880e10926422a05cc58f001e082412d81070b1616440058441150602e40b0817b0e1202f60688cdc8173003c67d81070882002c1a180b9017a40d47248e911dfe3e141518b96817b1af412940b9868605c454180d1230a1e5c27a86bd0cb2196c7c080b908ee0b243898e47017a3efc73b8f5f1da6093c5cb40bd8bd602f4102822904de40ba05ecf7b03463a2a007ccfb020e11040bc86bd223a11dc066807d009e003c8c287970e123e0427a8892801f002c88e80cd00fa013c00e849301ba33ec35e847702f211042c78591020e09740a18a8301a2003c05e8157069a0c7436b82a0801f097412d8cfb00160afc00780ef0372064c69d417b809e1cd4062807c82f3002c2208a83020e059c38480d1029e16441a6831d0c06163c67d86bd044e11dc15f82a0828733ec5418065079e336c265813d01a2053c07f815b02ce081c263834d00fa0c7408e801b01c212342498f39177a137c23f805f1c42048631290ce821b195c32f83c0820f0ccc0b5816502be0d541ac800b08822a0c3c880d119f6447424980bc81df196c33081ff14b1034606888a514ca16c449940d194de16bc49f40bd93721cca007c65f0cba002c3c882c88017014410c800f00fa032c643800b088243ea040c40d089101ae85a90c50812433a005c00f00a201f400580cb190e160c3f5400b84320144007807d0196321c2b680e3019a032436a8cfb048601943d3857d00d602f4086800b0102034407781070a463c62083c411057a07749008e030e7614ac3be40ef9c1e077478e40d1890610441c784c907ea480439d80d1093a1df419740d189a2149428d8e1b03ba320a040c6330ada038c06680c901de) (q (ReplayFast.packedGroup 6 0x81c6b4838903090e462e38cdc85870b0c1c883f300ee2f3c57d88e487e7273c1c8c2c30f4a01dc46b8afb11c10b0e1a5839107e60b0c2d843f386960fca1c8c34b09ed0b0e27782c2832306440b585ea8697033c35780cf0f2e0f7c1a584d122fa1e441c8434b87be01dc31e876f229a1eb43cf84ef0682131c38a834b0c411eb61ef835b86b61eae05285e486b713bc263813308a50d2e0918cbe82bb0334610835a819f033c229902107bd033e31a85c507be0d2c22980cf02b91e7e4f988170f3e29543b8434b88a60d041ef425984b20d2a3d3c9e90a1227e23c8c5170a121e422d1c52116fa25b2132c2651329159e3fa87831af904be309812f0989117e60688991226117a057c0af06e5062e10083850315117e6e0834884570c7c115415d8ace184c0ae84c48177117c05d43738402168c1b943cf86aa0f3a147c28f16211e964d98509133d1e8605b812f10491e7e4bc850f12b91e6e584850715a11e5e2dc8a82867313cc19c43918daa13741c84791911a1374455478f958e2ab41f68a4c84b3244c12c81988f17198c0dc81fd0ce5159e2e285668be321dc2f846df8dbe24fa3c1c7f51b1609846d046df8dbe28da18ac05506291dc63b889068f033d4c562477d8f1a10e23b8c5050a1e2412192c3250a161454487430d95ea1dc4186474f803e02aa113c3d9044d024e41b879b0fa21eec3f9809310391b7675d86dc8d871b0c23a467793d2144c4f7442d94ea248220bc0db0526442a209c4d511510f76283851511550c1e183856887b7468458b427d95a235c4565408184fa10b46ed8dc880d701ac20b83db215e1044854406b80d60204856841321490f6e20e840b217d0f661ed8ac507b20f7454c43db87b60f7453e45ff8cda1922217c459087110a60de81bf0bfe45cc33b44278e9e109c2178423085236f23b8c421082a40fa3a7c4270e9e109420e8dd28e9f370c21590ae884f1d3c213841f08423762213cdcf084e433a3b5c547154e194c2b147358e6a29aa3b0c51921091d7e6c5840b1b111d663ac85710ae641ca3accff10ade3ff23a7d0b5215a10b46df4205840a36946bf82671f8d08167f482051f65103e2c78c5a85bb103c6c742d585aa0b7416d901c8e9b23645768acd09aa29b22c2c5850499103e801840f200d151615585448e6f2d8488a824c861b367c2048da083230c340c8473389a2109420c8b8104da3f4a351c6a50d421024351431386261ccc8898dac80b3174c02c47359b2629c224dc49b15411cce85990f68e5b023c23b47259fce41fa2fcc15b0eb10f7e1ef85f8895705fc25546d594fe142c44a4019973205fc2e98fbb08fa015400c8e5f015603348ad91348c431b5428b86208e2b1c5428b850910e91c564f0850b10e5173e2e788690a0e21922e7c5150a16268a192c84d0a0e2122190c325064112265e885cf078e1224690457f9d2e15fc939470d82fe2e648cc812d026a0c1a354c6a910491c0667d82c88deb2e6472f86a9847a00622e6c5430d52327a00bcbd30b9a2f4416c80168dbb2ab426e8a4c8daf174c27c886f226a11f43c68ca908751b56431850910d11b3e438850b13650c8e099837f1f160c8c19746c582fe397c26f46c38f1a10ea360c54322d217ea191c323051a44943ec81888d77174c89889528d570bf44b34137858e3f5c164412f826e04bc18346a9845a17420fac0db03e900a617180288d0703dc3be45f381ea17ca1b6c549155d07761b681dc803b007439241f1837a301c0df917317bd007600e81970caa193c026804f03e103a616780e88d031204498464585a61c3231bc0f31fb918962168a928be7120c2f945d1845217445bd46218a16266a2f5d06920e2102484045e78c120d6a2eec6bd08e916c68bc8a8e8b5f456c23a45ad9172141428588be8b5322842858aa48b4f169c45985091139169e2858517150d168e100903102221fea2cbc6590cb60b021efc50707bd0c5615a8314887f2b0c2d6891687e710fc28b83f28b2319c410382488afb145c460457b9586135c5714541937613844d344db89b6138457044f7a29e29dc2848ab489e32b6c7aa44ab8c2615ec183445388a6227c28488b488a7145c2858a88861b0c3462b8db9083e371221fc8b10a12226a1f9c50b15090a061c382808697244c2f343318b460cb20f7c8970bb905de02a805703710576097813702ed051e338913a823b0c7410e40798baa33b203bc3f30b3e051c19880790b4e034c27687550c4a01dc30b84430016052c0af834e80f30fcc198814709de151c016859f023a19642298f5d0eaa04d403c8617049e10fc0f7834b257a05743ab853a88a717542a3859f233612ac46e84c6823b00b42cf8ccf20b2114c27b811d049e15f21efc51315110cc619885a907be2b1c2d4850716010f7e1f985970ba60cc40a385b107be13e42cf85af07e50f7e526851314810cc631085410b4e051c2cf84f906620f7c30384f10886002c2f5851c87bf0fcc1ef859107e50cc61f9859f12a60cc2310c5410b4e051c1f9859f0c2a0c7c2b387a509f2110a2d7c079088515061f983df0b2d13c648b84d7123d0f7e2e98330869718cc12d81ef07be0bcc1a543319216144c48b41478b5e13c42a085a7028e057c7ae414789e218842d785410b4e0fcc005861d09e6051c03b8959100e3d740a583308c43) (ReplayFast.packedGroup 6 0x1c0c3da40859a9e273200ac60d0baa158c2ea8015010a0ac423e40858c221834302860f07610056306918d0caa44442ea801501660b1a00ac5d508fa030c050911124421754522829b08ea0214125801519f621bc6758446802b44ac8fd84450fba1a3434b86a50162472433f86a70906084c248801509820d840e286ea810b175423a912b088a030c88892210bb20604104800b0d421f74346869709821a8c05891c906c2071404241818baa11d4895844522224884308860508c606040b2870e83031764302860d0b3a47ec0cb87730c9e1f7434b80b10cfe07344f58575242d030e05091110396184430285d503e2030c1de800b0a39030e88892210baa072c050829b03e211d489584450186092c8fd84470d2e1f7434684c10d4a0604058867f06c2120c89b424b91aa002c35340c3a442276c23a912b088a065c3b9824b0186002c35087dd0d1a1304351818101620d84042d2ed0109092e2ec8697196a32ec6138cb107fa32b40058063078a10244088c710e5e1ffa0f8c475225648840cb8773069a09fc10489e7078232d465d8c2703e232c4638857501ea092a1e0c27f0c1e030c1de8cfb0f5a092445143bd885219ea1a6c2f311a5030e23a912b23f6065c3b9860d0c0a183c23185d90b3a030c0e68cfb0e921eb420385bd049209f432282751b1a138469941cd8d46191435241cb8baa03740e580310b5d072e2ea8a45222219541f183c12442072c0e6839d0779073691081cb032e1dcc23a84450796073428c860f08c233ec3d688a2839b032406d864f08c6149429e853b0e9207647de80b10d2e130459786a30d4a19ec0c084830c6e21520e5c1cd039e072c3028611069a059423043c18baa11f21d8c61d0ad2194c30c40bd8b8e02f21a4c34912910eae1208c6705c30b84406417782ee08fa170c2e1101222f44a4437587320d541f742e1926a20244be41e38cda33420c7c2e114e2078c53783d10762063c508899903c629bc941876f229a0dd4116925f13be18741e088910ba6074488680a486eb078c53792830eda43941ba85470e6a445a1bac1e314de0c1e8cc834a831f078c53792830eda43943b7875d229a0f0444887e70756134c1c4838b13be0c748e2818f06ea0d2c53085d3060d0dd61c589df078222441c4831d238a063c52e87e7045a0dd41f18999065a048c2838fbb14990dd61c483c111220e2c4ef8381063a0dd410d864f0c3a29ac1498713043a037c1768a690bce2a9a269c1e31ad229ba1d8ca410a1229721d5c1e307610b860f1807714dd088611686ba83c7266411081e314ca29c4480823505c2041452b89df15fe4982170c1e314ca0b844488999120208d4538918514be088450883ab03be295c93087850f1245342878717065a29041d481230fa10eae53882210e220eaa170d1850a22297a110c38905c2277c18e86310fce0d648c28d1d14be1f34324865b06ea088426984df1499134e52f8a5709a61d823e8cc0112ad0416318866f06ae04148a442e194e20e2c50891850fa2297a0f1d18514be1f5c8c28a5f14e2078c1c4863106b20e2c4ef831d1a3a0b843e6c4f50f990b86324913d05c1078e8c28a5f03c61f5e50887d18c421f320f1d18514be1f34538918514be295c93087890e2e1f9c48083ab0752078c4ab86a91121191e31786468e231c44872926114ad1f362868a4c87a329c43118a6507a226623e5c22d02dd1d563aa8a2c8f9325cc17e892687c708f411d803485b3119431d83c717c9021604282d907c90c0e20486990e3e48041e282bd07c615b4181420f8cb211f2074c20f01d2098461d47c58ae209a449c47c38e82095a385d0e90e1511c63a986ed0aba11c415447bf8ce212fe30e84be8f7b160462d47bb890211943bd42578812095a3d9c03f00e21f1c0768f648f63258417e8a1a8f5f0adc18746ab923e1aac51147838e661e0c2058d9e882f037c8fa4193882e064c54a47838f063f0a2ffc6310bfd1c963928db0819f254c06747ad886e455a3d2c07721d5191e2db86468eab24cc17e897a8a97152c12787548f3f0a340bc46a98a9604cc354479192262e941ba454b8baa152c11d8568849f184c6ae824e8efb33ec23b430189de0c02186c5dd06191dc63aa85c486db0db42a58aae810302044f8436d86da0cbc0bd414d8b7a05323a1c30f01a2171c7e446af99521b0a22fc39907df117c31983ee8693258c092885e846f0bf44a34233846647044704233846608dc47442238c62186c111834883e70e141ce81f28d0f232c2858b06820b0c741cc85f702091a1635e847a8d0326f44d789a88c4313d48a445eb9a7e455a24dcb15093629ba2d8cd6f138d15f667d847c8a8b1df41df44cb8a8a132a1b3c08d0d090a660198d6683eb49cc14c8366831707540fa40af831602bc343454f9a9613b43aa80d30a7a3b448bd8476864b2bec19244f789ee141428588ba89ef2bdc28888b4844b0d2c1128a97069615f4112c225113e142c3108afb120908ae31389ac844b142428b88b4802f0c6c00b41798a9e08aa090c12102f1030e0cb80c280a7014c11241e5a49207921f9c3c70d010b0e5e788e082df01dc161816f0f4a2bec4a042c382de0d2c590416f85864a0c3b787530f4a0d2c3a183f30c4613dc2a1816f0ee113de2878b1087e7242c11a8c9f15390b0e33882c30706))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc7fb8fef081601140e2852509060794075808b093a361c39d814b2402085476b4099817e3fdc21583ff0d261d0434786cd0d1648a40728045038a149424e848509023fe47fe8ff31822023c04c8f491fca0dbc02d8f62817f3fbc7fa80bf01f5031627c86bc817f13e40e2408b808a071429281e50f8e0d7c3bd4045838a14940cd80451c4a06b40d58f631e9206f47f78ff501ea079c365923d0f8e361c04581611fed022e0e280451c4a022c7f78ff5035a3d8c0d58f49037a14940cd80f503ce1b2c91e87c71b0e1b443a09201083a02fc7f881cb080902fe05f8459093a11947f940bf89020a42045cff5008a38940d68f6303563d240de81c50a4a066c07a81e70da21d04231808b1fee0d1c2f98097a2563fc2045cfef1fea011471281ad1ec606ac7a481bd038a14940cd80f503ce1b2c91e87c701c501167f7804501ca039c0628d86808b01147fb81610336361c5ac8ff4808b0abc76b8045036e3d240e28525084a0ffc34786cd06de05247b14045855e3b5c0cd808b1fe2102c152804504aa06da045c1a71ec6022c1578ed7021e01140cd81c50a4a00346398c75017e118c04b869b0d9a079c0e08ff91fda124c19f8345073e04c484c8b610fee0c8205fc1a71ec6022c022819b038a1494006829f012e1a5434d87190d9a079c05f81c11ff23fb4249845903a6094c7f98cdf22a90abe0e280450336149415280970d361b3412881fd1ec50a962378ff4853f11ac148c4591fe509561ff80e516a9092e2a08680848f043c4d24209892e03820f8c49303aa146a0f5c6f108090796006846308de02b60568e2481f703ec0c741c58a323fe2089c7c70d261d043dd8112836f052c6c3419f886a361c3e386930e8204f40c4c7bb1fe61e3422c858108c63ff4242877a817302e423b413d8a563d8c8968ff882271af47f940fb8842038e0b08d86818b056c7b1409f81d61fbc04b409d82a63b5a02dc4851ffa0ba47fc405788de0952006cff900b6071407180571ec603147f780fb1b0e1ecc34786cd013a3fbc0e2805701f6361c3d986930e823fd40068e2501fa3f9489185250d06027a006c057001a3d8c02d80c9022503ee00680571ec6016c06480f91c4a03ec089c19f21e63d2207dcfef1fea03e4712846f02023f940e289650d3e1d04227809f98423ff2006cfef00b6015c7b180c5038a3fd4071819b001a3d2404f810101f23f9471289c3008a11bc4b291530d361a7c3668741089e3ff44bb8fed027a0e9c16887d303d6283c3bf852b09063fdc2198ff0813f066c7f7805b00ae3d8c06281c501c6361c3d9868f0d9a027615281e6801b066c7f7805b00ae3d8c06286150c16185c0e28ff501c6032c63980fb1b0e01743d98b59247a389407e800d013a027c7f281e508b23f8c7f984810dd103ee0cd8fef00ae3d8c0e28ff501c6040407c8fe51c4a11bc4b280fb0d3a1a7c37c8741089e3ff44bb8fed074e0c12062c1c1037e3fb419f8ed680af3fbc06280cd01960abc7f280c90522389407f8d8700b6182c30b81c51fea038c6398c7508de06247a48b590dfa068414d82a31cf63ebc0898057066a091c1e1855121c5062606480cb019a0a447128ff508de03141578fe501fe361c0e286fd01f7016c30a860b0c2e032c639829b053e07947f1405b9fde016c7fb81891b0e06dc71280fb1ec63fd429580fd1fca3fe40e2800d0f661a4c3a086830f763ff47f983cb0d7a282c2c08442836f07c406280cd1ff2032c0db8f63055e3f940c48d87038a082437e41b79fde06246c38039038a169434592291fea0324237896513aa06da0c4c0c901f203fc7128f630496066c0d1819f031239ea125c0f91c4a3fd47f7846f00b63fdc07f8f630a56071407189650d3e1d0425241cb8992052c76b405b9fea038c02d8ff10396389415880ff1ec63fbc237804504ae1ce4914824a8563072c712805b1fe2361c1588ff5090607140718c4107fd0ac60e581f11c49092e07180c913aa06dc04b41cb80b63fe47f7800d81f2361c7f881c501c600fc12580710d121a4c91e87411fea03ec7b180fd1fca120c03181c501c631cc63a863b09463fcc292851f1e92020c0de8637001a1ba47f68ffd03963f8a125c0f9038a084e21e818e80b73fe40e28ff5019a31cc63a8fef04963fec1098e2501f203f46c387b91fca2e3c348805b0e8e3fcc3c6856d04ff01dc2da4213819a3fbc0e28ff501c611bc13f8fe50202361c10987b71ffa43f47f78ff508de3fe40e280e318e631d42c48ed11fe6120424e82a58a4a448a109c2130e7509fe7fc8091019a071417b818f08664622125c4310b0a27ea0f8c1f11fe9084e0e2923d07fd082614d82a3053e3ebc5eb8fe283e311bc7f741c59fea07140eecff7083a3fba0dbc1b71cf507167fa81c51ff6107c7f741c583ba101c3de8ffd1fea12140ee840701c61af47f78ff30842021c2328d8702ce040407c81571ec63f947128ed7038a0b4c02f81bf13fd07767fa8ff108123fba0e6c1571dad072e0ee8ed10af217ba0e2c9d502c239ea0dbc19b033e06260c48f48832f30447a440998dfa026414d829f1f5e0cec7f14181979a2f2c3314151a2c22f0c25840b185fa08c43b787790dda453405882a881870a9465286ee816706dc13d83688163365c196831b0e2e0ea44a781c113ea143425040a182a2) (ReplayFast.packedGroup 6 0x27c71280131fee3fd407a8ff900623fcc0228e7b03ba01047f88fef08ca03cc23280728083003404482531ffa076c0188ff309260a847f183f31fdd004e7fc80410026016c04f8ce119f6389202dcff90a323fbc0188ff300823fc424380451cf614947fa80f508ca02b424e8d870e721cf491486cd13aa3894077819b02ae094476b401389f23fbc0188ff300823fc47fa80f508ca004c21b8d870f8e1f0c34940139fde00c47f98ff508ca03d42038ff11ff6004c7a481d504ae1cec90082bd1c0e1d62009c02d00623fcc7fa846501ea011473d80490792121c0318087001a042c0ce80131c4a022c14487b700b63f947fe8faf05ce094c4a58fed0e36264433a8fe3041a0ab4149408b833a06f407a873d0d9a14a40f3405b80623fcc232800d05121edc7f28ffd05ce4a2a020c0311fe63fbc7fa80f50082101c2198d870f8e015e34987410c7501060228493223a0f3428c90f1011500c60228e7b00623d8c02080571c49010604b80311ec603ac7fa84631fde016c7a48083037a026404e8ff90082023c00682cb01c2076c7f682d705a23f94156874f0525027602280311ec6016c7a481bd01063fe402080eb1fea118c7f7808f001a44440d9838101320b2c07081db1fda0b7c16b86f31ff90266204848300c60bfa02dc04101723fe2020c48f1ff100c67f78031011e00347fa80411b0e03c404c809d1fe2123435e84311ff6054c76b805b01c206ec3d4405b811e00c47fa8041013a3fc4246878d0d7a10c47fd81531dae15b47f78d870f8e1a443a3923d084203c402e805b0f7209fa02dc0db001a016c17282b31fda45bc7f1409d8062027424180311fde01046c387c7247a03c402e800d1ff214c428f81191e920b2c04181c3241102660228e7b02120272020c16700633fe40228e7b1fee1b6c2318ff51fde00c46c387c70d1619f40398ff10d7a110c04c819e80631b6c7f78ff508c63fdc0228e7b00623fc4039871b0e3e469439d82150be6010476b40318db6031471280d5014e02a40228e7b1fee3fbc25d80491fea1074263847308c600c47a4810b079603947d780fb11de222c35a84350e463fec2a983e681f73fbc7fb8ff5083a118c04180451cf606747b181cf029e3b5c02f81c301f610d460188051fca19147fe40fb808a39ec0ce8f631f5e3fdc7f784bb098e00347fd856b16d6154c03b8ac481cb1b6c0628e2501aa02a40228e7b1fee131c0188f49001a31cc63a82bb06a203940ce8f63039e14cc5b5876681cb031471286db01aa02a40228e7b01ca3fda06ac045018a389436d84c71fde003473d80311e92042c2318ff501f602ac0cd80d51ec611cc6398c75035e14cc21640fb808a39ec7fb84bb0092107402680551b0e3ebc3e3868b0cfa15dc1f385e1025503560228e7b1fee00c47a4810b037a06547fa40319ff203540cd803081ab3fd47fb8fef008a39ec06a8ed7021223bc35691a5042a025a06ac0c51c4a3fe406a81a91ec63fbc7fa8ff701d6118c335841d008a39ec25d804907860f2c1f08ff101e71c7c39d85f281d71b6c7fc40e59fde131c25d88a6818b011473d8013033606847a48ff900633044018866a813f011473d80578346004a020c14f1ec5004e7fa80451cf63fbc5ac89651b0e1a648ea8013083a3fdc0b381571ec60bd476b40139fea3fbc5ac8d8708de011473d8041012203147fb80130966027c7f8843301161af423b8167111206c40f88ff88027259434c86b101d6010402b8013025103164b286990d6203ac25d88ef0026015a04fc48308de102404f40bf81e62eca045c08b017e14c47fc40bf81163fbc2928ff51ec602fc6c380ad018a3fca05fc4330d7a07347f78ff51fe6119424080f50a4a011473d81bf09423894077819b04a2085c36840ad8f8e0d7c3dd408b808a39ec7f78ff51fee022c76b8109015a3d8c29b81bf092606540ce8f490173075429140ad808a022c0b981fd015a3fbc7fa8ff7083a011473d84bb0d7a3fcc23280b9147502b67f78ff7008a39ec25d84351ff6193403b8ace8117022c0a780999fde3fd42928d870f8e044c34984430e820622022c1c5017e02b47f880451dae0524045c6fb0a6d013e6e08f48808b3fd40228d87009e02b47f88fef18e631d404584850b1a3ff2022c04f013204447a481c5017e00c401780ad1fe23fbc7fb804518e631d40ad8f631fea14dc0f280f501ca10d47fd858d14163ff42b690fb0f6e3ebc39d804b0aa6475438f875107ce342426b85b281cb02b47f881c5017e056c29b8493166d02667f780bf1fee10747fa404f827602b47f880bf008a07146398c7501323d8c0728d87009e04e48ab86090c2e12b40f187c10a6e0ebc32c849314161d5c1268ccf01b6076c21a88fb1fda3fec2968fe481cb02fc036817481333fbc05f8045038a00346398c751ff214cc0e78ff503ca056c6c3809901163894242917f1ffa0aec19e8b0d0bd6014a071c03f0b4902b67f780bf1fee01140e285250816038c2599157022a02b476b84c909ce1d146a38d09032e3fe2056c1c501c602fc2598fef1fee102c0228525001a05246e08f631e92052c6c3803f01da01c4345868f0cfa1b340f4836f08c602b2071c04501c6389407282471dad039602281c5017e3fdc7f7840b07d2132452b8ff5087607ac7a4815b022230445b940e39fea)) (q (ReplayFast.packedGroup 6 0x47c258413589f64522098c39b07a904be00580088257087c1604129963a0b22093c035057e2e9a08ec18d22c601f201dc03b17f5042608489ba822b2ee45dd86628227073c104410f84321da207dc231046a25ea069c38307720aac39f409f85ba1d7c21284191ffd012625480190ba604d4024405782460cb4027404d80ae4644026405789a2043c0268057013e138c1ef84cd08f2115c05480d30ac2135c55a40d3a26a123c33583d31699027e284850714f6015c36e850700ee027c053858b0c71027e04f85070ede1d742bd913510de111407d827d19c9027e2848507009a043c03b86350e9a2aac53c86272222164448a89c70c72257c0588a1880af013408780770c6a015c3a689c7179e027c283850912be29e42eb80a908ae11e204fcad509ae2ada02bc07700ae12dc2838ad91895015e1ef8543009a01dc02b8aad0c4e18e487a876f045a1d742e8405780ee25845e7804e809b013402b83250b9d015e0268551021e134403b86350226189c26e86390ede1db43a9805701a61b0464f8317045a08940c79157095e183c30484c70c3e027c1df86e1225643a40298439125616fa069c0770b4e1e4c44784a909be034c04f831f0246232419189c71aaa21ea02bc4dd09a201dc28580570b4e296c25480d322ae027c0918b050c2e0c8c4e38d5513ed015e285851700ee189c31c876f0eba1d4c26e84b300ae327c025848904f601dc31386390ede1d4c64f822d044a134426384dd022a027c1218996822b134431384c700ee18e43b78753193e08b48ab84ad0eda1b0418b854321ca175c1918a4509be05e408a89b10cca26d208acafb1a4e23b2089c1130a162b5a089c04d10ce2bec425404d821e044c08a811d115622b4284804d0da9047608a85170a1629fc0268ad2822b0f742d44113821e135c089850b1572142c229804d15f9044e4538453009a2302087c4f7232210b2085c2611af5042692f89fc81f701dc13e8787159103ce36984c281df0d5c0c640ed846a02fa075c6d9069503963a982350ab102fe05f892f0a0a249a071c4fd2291036e30f8cec81ab05fc37a40c582fe0db2035c19100d503060af85f8817f11541a0845d122d02e61aa9086802b194400a40b3a4be464c116853f060d029e03b9282813f13b42a7820f22fe45ec060409d84ee250204dc313031d02661bf811c812f00ac00d8cb7047d023e1708c4c81170b847e74079955e05fc097404f809e210c4d3407380ee1e1a031d0e5222d017e03b863880b7187403c405780ee312a027c9b3009e14144dd404f86821b3a026c0190ba613bc09a84a90d8a012623e80ab21f211d2023ce5f049e13bc8ab4045870e02a4059822880830e2c3d24031808200c40228a2d126627044bd8ae315fa189c31c8509016101160208031046601142728946808b00c40208045046609040238993046e1d0c2038049045618e2024c76f0eea1de43a986ed08e24a2438b855d055209e44a7803f034a0952023c03100822f3a022c2c311d1010603b80318dbe090417087430d0e40842ab4013a012435c2ba90be8023402c2b990c0801b032c173897480133fd40188ff31fde00246c380ad0a4a0712004c0091fee3fd400680311fe6011473d8fef00920f1c20e846509760f84390871d002210d47fd807709d6149409e4011808a39ec7f780311fe63fd423280091fee12ec20e80110efa28ea008c009008a131a004c00902ce3d8a006cff51fe2004c7fb800d00123d8c0a78d8708320042009c0091ec6054c006401180263fba006cff100123d8c76b8041001a13240b38ff6801b3fe47f880311fe60f242438ed7009a0fdc006856d0bd100367f880311fe60f242438ed7002201341fb804f0d722774228844d0d7e07840c38407008200347fe8cdf0bbe176c2258faf008e14047a4404780c600c47f98087008a39ec08483c9008e19e410680091ec6073c00680571fda071c02d805f041614c47fa84111fed017e0228e7b008e15dc91480091ec6066c0d481271c4a08bc04d405b874a0e4c1ae81fb2315015e1b88d78809f3b5c02289431cf501360228e7b0e5644644a140419b0e3fbc6708ff5002700c47f987c701e2015a008cff500623fcc2328fee801300c47f9800909023fd2004cfef00223ff40098ff70012101c20584231fe21ef47fd400980223ff40208fed00263fe40ef8045001a0134004805b05ae01cc19e400980263fdc0188ff3008a39ec02f80091dae3fd47f784bb08ca013a039c1d902e1016e7fc80111ffa125c0208fed0382004c7fb80311fe6021c0228e7b001a1cc4363809f1c4a022402d819d1e92075407082e71fca0e9c0f6852b1fe9016e0e080311fe6021c39886c70f323fd2008cfef00823fb416f81c100263fdc0188ff3010e011473d84bb00b6361c008805f00123b5c0458e2500e6013c2328ff4809f00c47f983c7008a39ec02483e10e421acc094819b033a013a045c46b13e900460188ff3010e004c7fb80411fda070416f805b1b0e011473d801100e63894073846b186a2722039c40719f500460098ff700823fb4008804d81ea3fd2008c0311fe6021c0e082df00b6361c1e380451cf612ec024920913922f24358871f243a1b1c1f0846308d63894026884f12b6066c14d80bf11de3f940088c7f050a3f8a02dc05d084a03b48d480e28083) (q (ReplayFast.packedGroup 6 0x335a01dc61d0c36187c1258e1f0fe208d42788ae4801b003409c814101920034203861d0c0217f430d85a10ada166489c803b0922125c6948d1b1a6a1f54393867d011e0be4631408f9296341a01dc1410076023a0a0c1750077101c32f86570cba01dc66e815d02d605a401d4139820210f2047c65f0cae0d54047830b05d604c40fb83ba81930d5466e400d880e197c32b865d001a013403b8cdd1a8605a4219803b82c6056461f8b6d00760602006c00d0c3a186c1fd8138801b065c064800c819b186c465400d801a0c24070839d03ee197c32b8184801b187430085fd0c364b6c9818311028200342d040c98c3a186c06480cd01fa0c2c0a882e1028231745bf85a107f2075c22c817708ce31620cbc17507d6065630f842c82ef186c5504175882e07e430e86010bfa186c070800d0273168409c415d809a01dc6a141518c3a32541758240811f187430d8241011d050630e861b075504e630d85e904ea353208fcb1b0bb62c82053c4f5014d008e01181df071607d203cc5c500f102ee00a86710502001c18a80ba81171ddc4b040138482022a008cb2509361714008801281870ad40b740b780321712055d14d24be21aa008c0110ae215bc802403584d2387a014c5b717dd0066319861d0a8e00d4327831d0c3200a414d8019023e174c2a38569006a00a414d81a5003318cc01a8029053602dc30e86350186174c05581530ede45340278547060e08b419681230032030e01a802905360d6a014c0350c9e18742a38633063a186409c80291b9a0156061824e8053151c09c8307045a013c0a9876f229a00a41968123178100a601487ab006900a601480350c9e18742a38633063a186409c83070ba60152055cd13068219ca02ac64f0c6611f402a823f04b605741b580aa827310b409c805f0c6600d42a383ad02820e040fe81772331050602f814100be25820a0c51510b904e602f8633006a193c30e8547063a186408fc151069502de1aa912e80bf18cc2a380350c3a0c741bf85d50c9e186402f9111016e047c1d086d3224a272c23e411f86fe0c7409c819d0281030e11d879e80bf017c01a834b02ea013c1a589cb006a187411685d502a61dbc8a681ef0c9e0dfc31a8d530f15017e3198547006a0c7430e864f032e0d2c11d80290c320de40a0811f07121cdc02f80cd0896063c189833321da1e6a02fc37f133a0c740a086330bda16740058333013500d60d385d30a8e013c0a9876f229a00d46db925e806b069c061911112a200d409e804e806b013c06181a7006a27bc0a9876f229a0cb4091842d2222174c30e805f070a06543df8355189d030e01a804f02a61dbc8a6819f069608b40614015802a016a0cfc5d30a8e36dc01a804f02a61dbc8a680c3a4be0cc201ac04f0a8e054c3b7914d060e08b401a832d024600640a9876f229a067a01ac0350a8e0c1c02781530ede4534116925f0f9e1aa201ac1a702fe013c0a9876f229a151c183822d034e45845e180c314c200d46a9825b0c66151c30e84c50c1e1c2c89a41a7809e054c3b7914d0a8e0c1c116925f0f4d030e30b8317065500a6027854702a61dbc8a6886f018600a48108307033f08b492f87148053030c66786610a8e036418380290b7218cc18e8abf0ed61d8c2ca9021257a1b4a061c0d90186151c183802910de013c0cf81a58c9e0c740a88aa6833f054c3b7914d045a0d5492f89d30a262742061c5b90a8e1e8c0cf804f009a0e942a383070b7221bc06181530ede4534116832d00ee0c3c21684f9219a414c85a84bd08d21ec4481419f82a61dbc8a68547060e08b4027832d02463d720cec9cb08f5065e11e918d0695017e216925f065a048c28981fd00be300433b405fa4be23c419385f500be497c4ec925f016225420cac201070a051c0d98d6302ed020e0418bbe82e3020c1f2416d81060e520a2c0830c89045e04189c8820705c466b40c388b225ac248916108b500a63cb85470b721e8c0a282970ac61964323819500ee00b4437802904b60974005819707f611642c791830186040c1a1839d01c22374101816c8207198432c811707764b6c0819316832f16e42a385aa81871b7c3d7902b202240b481b8e3108d6172c54f40298b72151c0ca81450ac6196432386530f461e5c11680770c3a18cc709859507f62fd42f6881f0052201c08b87b90dbe24f447588e3018623ca0a2c5470b72158c33087a30c6645b40a283431c2616541fd8bf4828b151c2dc87970c661e8c18e834f04b608fc0a284f309f210b20cac7970a8e16e40ca82f90c5906562dc886f08b241e484084070aa2065421990691b660f1c23280f121c506562dc8709032a21bc22c9079210241a42328aa0832b06542a385b90b5618b20cac5b910de0fec1fc9081009a101c2a89087086641a46d9845b007e03c416c9078832316fc07185c08177175400a80ba831b4614216418b8f92289a0c4c077030f26cc4b98bcf15f905d61aa8c0d0732132c22f417386962984255830682e312e45dc41498822063a09dc43b0b89031e063843b031d029e31886e6810f080433887fb03160dca022c1230089020e09d8083010e2104053876f0e96052440c415380ee013431e413d846202fa09dc13b02790526281880a8277144409d8794827b20ec8c28822827720ec8c2919e8273193c30c83771a0a) (ReplayFast.packedGroup 6 0x2025c18f0c36187c4b18349178e13544b4403f805a05940074021805a003c0b2803f092e001432f8021012e012c7504021807e0174091807102a61dbc8a6802d06aa003c03d815502d6176403b8787092e187c2fe86030cbe195c129835305e2038459e81d510a6099429e807d004220f44d5407d800a33bc65e83a7187101c602e85d90c3a063c03680710dca11fa038c05d031e01b4016800f000a187430d816b197a350c2e18cfb157615b42c18b9b18c203a4642406d89ba12e202ec07700ba00b40368bc70c3e176432b87870a7a136a02ec05d005901a60af8bc6807f00b4007816b005a00fc03480711a82187c25d8801157901c6036861f0c3a186c5e3880113760b340818e6d09b501a6681880100d101b60af800e80d3187c56e405d82d6003a01fc02d001e195c0b58538805b003c016803f00ba01842198cdd000a329c007861d0c0217f430d85a1017e1664137800b1899018602e8cdd000a329c007861b0c3e335c70f803b04d204bc626405d801e332c21b8cd7086a33346698005194e197c32b861b0c3e19740648c29021a14ac55e84bb022a052c5f08e1f071e132417d8a20807f00fc66e805d0f7a333202eccd3031e1024665403f805a186c0c7861f1996108c27f8cd6805b334c016818f007e107c665403f805a187430d8390805b003c32b802d19ba10dc064853c805b00146538cd30a4a003c30e861b005a10cc6668ccb023600240058c4d0aa601dc58f402d800a329c016800f0cae14f429a80ff02260bc40048269017d00de30e861b0179009e20e818e8043135c25c400f817e00dc013856d001e187430d861f007e01745a38b53169601840108b6d0b8e2d6c0348b5f08622da402684b7159d01a65b280f707d2120c15e843b240205640b486e9167206fc59f405d8c3a186c1398267190232242e38407191215b430d861f18f21f1c3448693234a1d0415e8c7b0b0210c46458c85089e01342898ace807f00dc002861d001e009c30d8b4f191e31bc4db80211982171c657803f080e15b40388689236a2cd201bc0050c3a017412089cb053600dc65c8b4f171201a46574037817e017430e82410536272c007803704ce32045c18c7900d311bc21086fc806f01744e580bf04362e4401b861d04820a6c013800f0c362d945a38b3316b600845b1846f16da1a7c18185c70e822d7c203844f0b022dc202ec00f017e01740348b4304ce310a034c26d00d101760028b4f1892098c6374027801e001430e861b0b7e16845b68cc11912099c05f400f800a187432f861b0cba009c2df85a112262db4660805d001e319c160826d11c1003e002861d0cbe197410c800e80bb187414d8241000a3304633829d1941009e30e805d011a09040138b43007b013c07d80be804f187402e808d048201f4036856d0126160c01380891a29009e01e8005136e15b430e86010bfa186c2c985c7080e02b46918d0f18d20af44928026815b121405f826d18aa2e1c629405d80fa01b430e85870b1e2db469c8d4d00ba02fc1368cdd18ce18940878333066e342c5cf8cf5015a2fea046c07d00da15b430e861b011a2db42c185c716e22d942038b5f16b60af4900873b08da113a046c07d00da187430d805d011a345468f85830b8e348c20380bf04da333462a810f06660cdc67c8b9319ce2fac056c46f038e0512046c06d011a160c049cd910425023614d807d0ada187430085fd0c36164c2e3840701120234687803f057a1c9c39792290d262d8c0138ba1021e31a2046c483000a26dc03e856d011a2e1c665408d89060ccc19b808d170e2f9a046c48301ea0b4c02e81c7028a05b40b8817d1a0e118c1e1821119f9022600289b71a7a1bdc67f407d80da15b40028cc119722d3c2c3858301e232cc6628415194e0ccc19b8cab17ba0b7c0e38171195d01b6002861d0cba01b465c8089021e32bc23e807d17110226002806d169e312413880be80db01b45b2861d0cba02fc1378b43021e11f45998b5b00fb11bc03b817680db09cc05f402784da009a025c65f0c063e2c00283670c3619745228c93044a024a01ec03d16b6012c5a14021800a09ac1348b4e803715cc592400f89160902006c25306a50016044800d0c3a186c2e3800d000a006c207800e803701b400686010bfa006c0468af316da0084880401b800a003430e861b18b6170c007c01b1a3d0016036800d031e187430d800f0b8600145b6810100fa342c01084011a3e102c6a1816b19b9003e046806d001a187430085fd0c36165489c800f01a22db2007c10100fa0084007406d811a003409c86bd00da063c30e861b0c3e109c27f852501a234b469c80ad1a1504e6006818f1b0201b409c8986807b00fc01e8c52827304e44f28b5e8273103420d8b5a811b00346c04089801a187430d80d08037063c69c84091a150036006801b011a00ac0448c99192103d65ab8b8719c5020e5f98c391a6232146778d19178e03d416d84830105040e278878081a7195c124400d801a195c1248194811f33bc1998cd6801b003493382e505c617f43019204801b0ed400680c9011e2d4a064c14f086a10dc0ad8be1199a335c2648102811f07ec1d983b5080e1874301865f0cae187c32e808f189a38b41208d0101a62ca45c6829b0392045437f81a11811023e10383b3076a17f4301803b0bee)))) (q (q (ReplayFast.packedGroup 6 0x742017c0010e0d00ae0009098804b00040ff4023800233b200fc0010575007643f866510f1004e00084f32042007400f824122ae185c309860f0c123d74009802304b605e4385847700ea45fc5d4872901961b4c01888990529008e254812d065e014c3964013803e13cc810801d004619640a180310b4216fc1aa8013009a02e2011c4f320421abc23e401f89e6408400e915709523d742eb801f08ea1b0c8ad815f0296037c06e80d71eba13cc2a284a922ae185c19181910745007e00084f30bae291426f91570c2e184c307860904b61c2c23a401d8d8a0122007c001040219c41c185d7001e20d405481b509d2358c1228136802f005c00f8023180a007c00b802b004600743378037020a0d5c0f9803b070a19bc25f80b506e60094017403b9abe2bda01bc0370ada005c01580230b82336a01bc0170046336c2cf8105006e2c0c57e89b313f20c6405f4037802e16dc580401d86ae19bc8a4838501de00740b3915d077500be07e80ae8047008c513402b8046005c0718a26804726cc00b9185003e008c4b991110055008e0118b0905360e9400f818b017e08c41fa80a513f1008e8c28016803702944f9401796062c2400b8b07003e00bc888834b045a0e1c0a9876d21ca1dbc3ae914d1366497c19389f9062e087400c8b00802f013c00f802f070e0a6c583801b02a61dbc3ae929d229a1d4c3b680771612188c513881516062bf427285430aaa08e42e68a8907be0ca401183d708d2005c2fd402f936625cc09e8b071606054c3b690e50ede1d748a6801f064e497c18b89f90702366458380770032061a00dcb070036054c3b7875300ee00bc0b7822d193e2c0a017c02f160e006c0a9876f0eba1d4c03b801f0b9a2c0a017cb07003615440c4401b95fa00bc5838b09003e01dc941876f229a00dc4d98923045a05bc0b9801b085900de57e802f003e21144fc402f8002175400f8b0722220d2c11689b3161201dc49189f90c9e051c015d15115ed007e00f8b07230a13da00fc8b5003e145455c401f89ee007c277881b09bd007e01b802f063e00ac2a884f709de007c0c4403793f200bc0a9876f13664534076925e805f22d427b8afd005e00dc0bf8046806f00bc27b8225047a08ec40d8300805f00bc28b8a88805f13dc31a80c50dae02da00fc4df005e007c2548323051a049c3ec80f2806b01dc0758bed173100b600082830bc9008610d8bc30325006e00085d312e602fc0e88a5513f1003e0008282801b1c341124005898a397c0028549065d0016327831d154e2abc3b886728003003c00281650002134432b853d0329001632b865d000a0004268800f0c3a197c30d861f00c2332c06982a70192056c0278cdd022a353c25d843e800b187430d8d8101a200dc007815f031e000430e865f0cae186c30f865d1a160604205806d1a3e0f6467d86848003187430d80010b8e0004006800f086e055466b4001801a00140108cbd1a86006c00680211a860004007861d0c0217f430d800b00fd00860ab800e801b187430d800d004200b40688d42805b3604010c407000200346a28005197a0b4c5f9800f0c3a18042fe861b004210d468c8d031a6203dc2df856d0b3a05c40e3808e8043003430d8d430c3a16840008005197a350c00786010bfa1654005801b98c209bc05f400d803600340009139001e187430d816b0b42337200dc00f086e3602006c00d001e17f4301843313f605ac0b0801b08820d3a00dc00d0002003c2fe849f001633ec32e80050cbe0b24007861d0cae335c6268115171a059c61481b91ac900366a0800f02d63362000c00f005a05ac0068d41005a003c0b5815f02aa0034000801b086a20a40b286570a72008430d8801105e2b7a00dc01b001a352200dc59f001e00b400d861d0482057c00281650016000401086010bfa186c30f80d30b422b3c5ff8599092a012c01d8c01019a04945d7803f006a2ed2025c0050cba187400d800f0482197c0288b91025211d4025884e801b003c016865d0cbe006c30e824100a22e44002812902aa03e464a800b0bfa180c006404b8036003c028802d1722086c32e81650cbe1874120815f0366001409480f91a02325430192bd01c20bcc09f403b805a003c000816b085d006e016800f02d600ec0008021001e187430d861f0036012c02e843518ce342c25d89191351017601d804b0972048c016800f0cae05940aa89bf0a7a1fc2025c01b004200ec3338123000200b400780050c3a197c30d865d18c2350c21a82e105920b0407c816502aa0bb461c8bf3037e350412980830b06153200dc021005a003c002861b0b3e012c02e8cbd18c2006c137833302ca0d5403e88f880bb012c01d8021005a003c0aa84b9024626fc02e8cf909922f9a025c03b0042012c038870500d101c630d861f09762b3a034c0050cae0004010861b0c3e31e465782691c3e0a9c042405d8c3a186c30f84bb0aa62b12025c61d0c36012c630403b805a00ec01f404b9a06154c58f401b990a350c30085fd0c3634642cc801a807f003c0b5806880770004016800f02ca057c069803b1755000600780050cbe197401f8701000100fe55d800e8003003c67d800f005a057c0b5803f031e008432f861b0c3e06e4025800100ba307c5bf8c610346104c25c405d8042187430d82e0800300145d58bb50546) (ReplayFast.packedGroup 6 0x16ec002403580220c3a018c5bd000900be3258004805b1924002401f86b2001200dc005230a00b200cc4f50009005e0c68004802b18a43158ae68023001409a842d0c420012007c4c915cd001600f8017002a003c00885d30026001400c857d061e006a008c01f00620016008800f06820012014c4cf02310016014802f0ba60012017c029001e146400280130bae171c068803d04823f7a014c029000900b628c907e8053003c00985dd0afa0d5404d4025891608642cb401f804a0042007c01f001d009600b9111002b142400a40238842063a010c42b031d007626c818e80370c340c74011802e142c0084005800a2a2a00cc0050dbd00560028aa080230014465400f800a2b3a006c11f1631001e4bf82fd145d00160078019002e003c012800702e608b4002800d02a61dbc8a6801a801b009400384b3000a008c00880a4800f001c00285ac800f001c1ba801502a61dbc8a68025000a003c006822d0a22042200ac01702a61db48728005017e007400a802102a61dbc8a68505021208c44dd4021800e003c18e8c0d06fa22641cc845f157e37041a9860700420c1a00ec62302a61db487280250966003c03b8023001a013411680730b621d6c008801d10f50096002842c802b216c430866510b1001e31a8005001e19cc00a8029000e17541a5822d02a61dbc05580250be100a62ea86350ce6054c3b7914d2222005c1a5822d085a01bc00dc505021100560078015000a00a40a9876d0ede4534311802d085a131425385e5003602cc40b402d801e00a41a5822d02a61dbc8a680568053001401a842c802b00140078a8d000f00b42164005801e00a42e9847d0122291400a9153226a00bc00280bf02a61dbc376804f006e0bdc04e8007115e123c0984037931608c41544015805e00a400a800e805f00a4002800f222200b43ce4029800a012c5514005805e114c002800f005e005631a85d3002a21bc23e9135195244ac21e84f90275005600785d300ee18d40c780190bba17140354005801e001400a802f08a50016007804f005e001403b92830ef21c5c3b7929d229a00dc01c8517005227a401689ee805300a42bf8a1a807321f401488a6806f188c03b92830ede4a7428a88c7110a21f46aa8e9700820d9425a85c906c50016007802f00ee4a0c3b690e50ede1d740118039000a14544638099118900be0078023005e00dc01f8005007201dc941876d21ca1dbc3ae8513153a026454d403f801e0d2c1168077009e248c3d3403980a2017a01bc03f005f003c00b802f006e21bc01c4037801e013c00b802f0ba6118c03b9283017e01140218037008e141c0588a1a808f4444017808a808b01dc00786350442248a021c50713dd00fe007804f00ee02fc1a5822d1246005c01f850912b900fe00b80772506142405887a7108a284a01cc0730a0e09f201ac02d001f008c2248023001e00d401f8016806b003c01c804300ee008c0278a0125061dbc94e914d124601143e5400f817e00e4021800f00ee4a0c3b7914d0046029401a400f80ee4a0c3b7914d0046003c4228035806a270452a897a8087008c59040398c6a00c401c801702a61dbc94e914d004627040228035007f141c0084039802e008c371403580462802014d25f045a00a2017c6350026011a016c0130c6a00642e280c4805300d41a54023809e2bec05f401f8a0e005a007c2010ce20e142ad834107e200a4007801f044e05bc1aa83cf03e6030c15b802e803f00a41f886710ab60804292829b070a066c1d280d10b8e3e54686806700461b2c364923d2452007c8188e4f01ce025402180391faa03046e1401f9a1a33ec00f82b91b863f543ef904480530fc464e85d500b600dc04380bb01460d5408e4011800a2b0c1cb80170a160d04460400580a6001401480d9029a2b3c00881528053014c00285d5063a193c016803f00522a9a01fc5e904fa18c418e864f06b21e3c01f9072805b2b3c0a9805f00231db4568827d00c500162ea8dcd0c9e01440028049005a041444c80db0b8a41641f1811102f60042016c23d00a201546e6830100a201546e6824f005a457c2af80a6805b193c3398065005901266e6854b0242004c0288011802e00442848aa08023054c3b690e5002e0f6c2828a48800b37340288055049e17546d180050672014460689130baa193c06d81051b4610042e28953019e17a400840058baa368c6e6805100aa093c1bf831d017e1e4400282c90092016419c8cfa80b31ed419c85c480930c7432786310242063c01f8cfb12de1ed43218048800b175402e828b1b46014420b88fb076e0014090818f028619b428c87250c820202002c5d500a2017414588fb063a01541bf87911b9a093c3278061000a0162030c0bf069601842a587a1116d01862e28275014101761bf899d033101562ea837f063a0152029c37f063a2c6c56585d500a2014c02ac23b051a18fc606825880a73734127805d01aa004c02981231656013c110805480bb01442ea837f0c9e01740908f5716462bac0c783ed063a193c318803f153a0a3c1ac906a80bb3734595834b047a0c048ca40559ada054a029c4f522ad01466e6831d0c9e0154553404b8a12005a024c09f040a159c3c187330816042a023c01900f1011692f9273045a0112000c001025500fe0008182807700048e640378002)) (q (ReplayFast.packedGroup 5 0xb4001805301be00bc00e80310cb6194432c800b1a3a207c01d80008007000c007802b0012006a007c01d004e011c0144009803a01040178435004e00143b0800b001200cc739906f001e3bf2019c0050ec2053c0a584c7004a2af474784bb20cd00ae002800b0b4500a6020802f003a00c4013802d0cb6194432c800b11ea1adc40f80008007000c063801d004e002c01483b68007006c020802f003a00c4013802d0cb6194432c800b0012001402880470a42031c1db802b00660a6418e81370092000c7e68db105aa03c4461401d800a0072014c0bf0f7225bc0188298804b14ac7c1400b8016009402880530805009601e8041005a196c32c802f000a00a4012403d808200bc002803c80170104002802d005e1d8432c865b001600f648980370039002e16382c500160b8c47e8d17003600dc02d4023800a2c5c011801a8073010c00e402980620072011c5270ec100862ec8481088a0074013903301ee0b4c05f80230012244c010852f203201945968831007a0e341c582fd022e48741434023817e17643e28267211636c421a8e7320ce119454d4021a11a40cc489805d190e14bc02b8fcd0b6246fc1188982800f1d8400e80270042017c00d800700720024167804d2246008c83d8029091e018c290838f03b23c02026c5e9211900e601c84cf05e2423201cc02704be00cc2f4907b04224232003c01b0ec20074013802100be02fc01c80610012019402e800700b213240264065899e0bbc82d40618aea149c5874039803a009c00d806100c602fc3b0838900ca1324026800700722c9c033838b140a010468e404d803a009c00d806100c615bc2ba800900ce015489184cf0052321c7e5804d0466047a02ad08b0062090402a82331f99019e00e802700ba133c77e814f018d01965738af10bb62baa031cc2b1f063df4267848f009f2df4027852080c3009c3b0852b0ec9017e8169033091e448c014802316fa148400d8f6d206e40a40ec82df071e3b8a02ec913190e01042cb802c804f00dc02240218a3241ba00ec0210ec2017400d8149004e33ec82f86bd06f62a0400e8a9080bb008467d876100c2017c02e40618d7a11da02fc149003501763b0905f004e006a010c0210035013e0ec804e8047133c5fc40218046009c0108da8804741940118dae809704cc025405b804205246d5401189520eda003c011000d016600886aa80af004404e405580221d52029c011082d014600881f8800b17fc002404f84460012026c14d0009012e0088564809300442f1404780221c0a022c7090009010e3368004808318c4002403f8c5e001201ec011146100e60088a2e806f) (q (ReplayFast.packedGroup 3 0x6000803f008a00dc01c802c8003007400d80010082001401787610062090400185e9000e124c00484c70096009408387651fa10026002842c800f0014008842c80070004020802f0b3e00d4001800700aa40ca003c041005a194400284cf009d000e0028001006a000c2228007002610b2001c0050bd2146424c4001803a009c2f48041005a000c029801d004e1964017800500021e3421a849320ee006c84686c30041000600280010a324232000c04100460074013801500020e243348785005e00c42cf80050ec2002400991bf001a16c413e823501ca12ec2cd40098006014c00280070036146401040018082) (ReplayFast.packedGroup 0 0x7c0008019002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34572 : (runProg 6 (evenMask 217) (s34572,get4 s34572 0) p34572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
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
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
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
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h47 h56 h64 h76 h84 h90 h91 h98 h104 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34572 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4584,(R (R Z7607 u98 98) u104 104),(R u1 Z4 1)⟩,⟨Z800,(R (R Z5574 u56 56) u120 120),Z800,Z800⟩,⟨(R Z1815 u107 107),Z6240,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2951 121),Z6900,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4983 u109 109),(R (R Z7761 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1041,Z1041⟩,⟨(R u7 Z1981 7),(R Z6430 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3324,Z7117,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1203,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1203,Z1203⟩,⟨(R u46 Z2304 46),(R (R Z6612 u98 98) u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3568,(R Z7256 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z612,(R Z5306 u127 127),Z612,Z612⟩,⟨(R u126 Z1536 126),Z6048,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2645,Z6804,Z2645,Z2645⟩,⟨Z3880,(R Z7449 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4662 u56 56) u120 120),(R Z7668 u104 104),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z5618 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z6296,Z1831,Z1831⟩,⟨Z3018,Z6955,Z3018,Z3018⟩⟩,⟨⟨Z289,(R Z5012 u107 107),(R Z7794 u47 47),Z289⟩,⟨Z1082,(R (R Z5750 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z2054 u56 56),Z6486,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3382,(R Z7155 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z436,(R (R Z5165 u84 84) u109 109),Z436,Z436⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6648,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3637,(R Z7273 u104 104),Z3637,Z3637⟩⟩,⟨⟨Z657,(R (R Z5373 u90 90) u107 107),Z657,Z657⟩,⟨(R u91 Z1591 91),Z6098,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2668,Z6832,Z2668,Z2668⟩,⟨(R Z4124 u84 84),(R Z7479 u104 104),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4727 u56 56) u120 120) u127 127),(R (R Z7707 u98 98) u104 104),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5660 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1869 u104 104),Z6348,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z3115,(R Z6995 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5044 u56 56) u120 120),(R Z7826 u104 104),(R u7 Z316 7)⟩,⟨Z1124,(R Z5773 u127 127),Z1124,Z1124⟩,⟨(R Z2185 u110 110),Z6526,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3430,Z7193,Z3430,Z3430⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u91 Z1381 91),Z5972,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2509 57),(R Z6690 u47 47),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,Z7300,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,Z6144,Z1658,Z1658⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6860 u47 47) u98 98),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R (R Z4282 u90 90) u109 109),Z7513,(R (R Z4282 u90 90) u109 109),(R (R Z4282 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4936 u127 127),(R (R Z7742 u28 28) u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z5691,Z971,Z971⟩,⟨(R (R Z1923 u109 109) u117 117),Z6386,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z3208 126),Z7032,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R (R Z5801 u107 107) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,(R Z6568 u28 28),Z2254,Z2254⟩,⟨Z3512,Z7237,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5274 u56 56) u120 120),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,Z6004,Z1461,Z1461⟩,⟨Z2599,Z6757,Z2599,Z2599⟩,⟨Z3824,Z7409,Z3824,Z3824⟩⟩,⟨⟨Z761,(R Z5534 u109 109),Z761,Z761⟩,⟨Z1734,(R Z6194 u28 28),Z1734,Z1734⟩,⟨Z2839,Z6884,Z2839,Z2839⟩,⟨Z4494,Z7566,Z4494,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z7625 u104 104),(R u1 Z9 1)⟩,⟨Z804,(R Z5582 u117 117),Z804,Z804⟩,⟨Z1819,(R Z6254 u28 28),Z1819,Z1819⟩,⟨(R u121 Z2956 121),Z6910,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4991,(R Z7765 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z6442,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3351,Z7127,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),(R Z5142 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z1210,Z1210⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6620 u47 47) u98 98),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3609,Z7261,Z3609,Z3609⟩⟩,⟨⟨Z621,(R (R Z5310 u56 56) u120 120),Z621,Z621⟩,⟨Z1553,Z6058,Z1553,Z1553⟩,⟨Z2651,(R Z6810 u98 98),Z2651,Z2651⟩,⟨Z3886,(R Z7456 u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4684 u56 56) u120 120),(R Z7688 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z5635 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R Z6310 u28 28),Z1835,Z1835⟩,⟨(R u57 Z3029 57),(R Z6972 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z293,Z5019,(R Z7801 u98 98),Z293⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5755 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z6496 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3388,(R Z7163 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5868 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2469 46),(R Z6662 u47 47),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3645,(R Z7278 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z680,(R Z5380 u90 90),Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6112,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2675,(R (R Z6840 u28 28) u98 98),Z2675,Z2675⟩,⟨(R Z4171 u84 84),Z7485,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4911 u84 84),(R Z7713 u104 104),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5665,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,Z6358,Z1879,Z1879⟩,⟨Z3120,(R Z6999 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5053 u117 117) u127 127),(R Z7830 u47 47),(R u71 Z320 71)⟩,⟨Z1128,(R Z5782 u127 127),Z1128,Z1128⟩,⟨Z2198,(R Z6536 u28 28),Z2198,Z2198⟩,⟨Z3470,Z7198,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z573 76),(R Z5206 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1388 91),Z5980,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2541 121),(R Z6702 u47 47),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3732,(R Z7322 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5413 u90 90) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z6160 u47 47),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2732,(R Z6866 u47 47),Z2732,Z2732⟩,⟨(R Z4386 u107 107),Z7520,(R Z4386 u107 107),(R Z4386 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4944 u90 90) u109 109),(R (R Z7746 u28 28) u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,(R (R Z5699 u56 56) u120 120),Z977,Z977⟩,⟨(R u46 Z1929 46),Z6398,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7043 u28 28),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R Z5810 u107 107) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2266 u12 12),Z6576,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3522,Z7241,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z591 76),(R Z5283 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6014,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2611 u98 98),Z6772,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3835,Z7423,Z3835,Z3835⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5539 u56 56) u120 120),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1765,(R Z6204 u98 98),Z1765,Z1765⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6888,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4506,Z7584,Z4506,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4630 u109 109),(R Z7633 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z5595 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z6268,Z1823,Z1823⟩,⟨(R u121 Z2960 121),Z6920,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,(R (R Z4999 u56 56) u120 120),(R Z7769 u98 98),Z247⟩,⟨Z1070,(R (R Z5735 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z6452,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,(R Z7135 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z418 65),(R Z5150 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6628 u98 98),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3614,(R Z7265 u98 98),Z3614,Z3614⟩⟩,⟨⟨Z646,(R (R Z5348 u90 90) u117 117),Z646,Z646⟩,⟨(R Z1574 u27 27),Z6068,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2659,(R Z6815 u47 47),Z2659,Z2659⟩,⟨(R Z4058 u90 90),(R Z7464 u98 98),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4709 u56 56) u117 117) u120 120),(R Z7693 u28 28),(R u65 Z32 65)⟩,⟨Z875,(R (R (R Z5647 u56 56) u117 117) u120 120),Z875,Z875⟩,⟨Z1852,Z6324,Z1852,Z1852⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6982 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z297,(R Z5030 u109 109),(R (R Z7811 u98 98) u104 104),Z297⟩,⟨Z1108,(R (R Z5760 u107 107) u127 127),Z1108,Z1108⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6504 u98 98),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3415,Z7169,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z477 76),(R Z5176 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1370 91),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2487,(R Z6674 u104 104),Z2487,Z2487⟩,⟨Z3661,(R Z7286 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5392 u90 90) u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1638,Z6120,Z1638,Z1638⟩,⟨Z2686,(R (R Z6845 u28 28) u47 47),Z2686,Z2686⟩,⟨(R (R (R Z4178 u56 56) u84 84) u120 120),Z7494,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z7727 u47 47),(R u65 Z64 65)⟩,⟨Z940,(R (R Z5672 u107 107) u109 109),Z940,Z940⟩,⟨Z1894,Z6368,Z1894,Z1894⟩,⟨(R u126 Z3195 126),(R Z7015 u98 98),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5060 u84 84),(R Z7845 u104 104),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,(R Z6548 u28 28),Z2242,Z2242⟩,⟨Z3475,Z7204,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5232 u56 56) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1392 91),Z5988,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2560,Z6713,Z2560,Z2560⟩,⟨Z3763,(R Z7360 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z742 71),Z5510,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6172,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6875 u47 47) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4416,(R Z7530 u28 28),Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z7752 u28 28),(R Z163 u12 12)⟩,⟨Z986,(R (R (R Z5706 u56 56) u120 120) u127 127),Z986,Z986⟩,⟨(R u46 Z1942 46),Z6408,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3306 126),Z7056,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2282,Z6588,Z2282,Z2282⟩,⟨Z3545,Z7247,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5288 u109 109) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1487,Z6026,Z1487,Z1487⟩,⟨Z2620,(R Z6788 u104 104),Z2620,Z2620⟩,⟨Z3860,(R Z7436 u98 98),Z3860,Z3860⟩⟩,⟨⟨(R u76 Z785 76),(R Z5550 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1788,(R Z6216 u104 104),Z1788,Z1788⟩,⟨(R (R Z2877 u117 117) u127 127),Z6892,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4544 u56 56) u120 120),(R Z7590 u28 28),(R (R Z4544 u56 56) u120 120),(R (R Z4544 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4639 u56 56) u109 109) u120 120),(R (R Z7649 u28 28) u47 47),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z5613 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z6284 u47 47),Z1827,Z1827⟩,⟨(R u121 Z2964 121),(R Z6941 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z270,Z5005,(R (R Z7788 u47 47) u104 104),Z270⟩,⟨(R Z1075 u117 117),Z5741,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2024 u104 104),Z6472,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3375,(R Z7148 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z427 65),(R Z5155 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5854 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6638,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3620,(R (R Z7269 u47 47) u98 98),Z3620,Z3620⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u91 Z1580 91),(R Z6084 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2663,(R Z6824 u104 104),Z2663,Z2663⟩,⟨Z4114,(R Z7469 u104 104),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4722 u56 56) u120 120),Z7698,(R u1 Z36 1)⟩,⟨Z884,(R (R (R Z5651 u56 56) u120 120) u127 127),Z884,Z884⟩,⟨(R (R Z1865 u98 98) u104 104),Z6334,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6988,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5035 u109 109) u127 127),Z7822,(R u7 Z308 7)⟩,⟨Z1118,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1118,Z1118⟩,⟨(R u46 Z2149 46),(R Z6514 u104 104),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3424,(R Z7183 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1376 91),Z5962,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2503 u110 110),(R Z6682 u104 104),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3690,(R Z7290 u47 47),Z3690,Z3690⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5399 u90 90) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1654,(R Z6130 u28 28),Z1654,Z1654⟩,⟨Z2695,(R Z6856 u98 98),Z2695,Z2695⟩,⟨(R (R Z4244 u56 56) u120 120),Z7501,(R (R Z4244 u56 56) u120 120),(R (R Z4244 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4932,(R Z7737 u28 28),(R Z87 u98 98)⟩,⟨(R u91 Z954 91),(R Z5678 u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1919 u109 109),Z6378,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z3201 126),(R Z7027 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5066 u84 84),(R Z7849 u47 47),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2247,(R (R Z6558 u28 28) u47 47),Z2247,Z2247⟩,⟨Z3503,(R Z7224 u47 47),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z582 76),(R Z5257 u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5996,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R Z2584 u58 58),(R Z6740 u98 98),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3795,Z7382,Z3795,Z3795⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5518 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z6184,Z1723,Z1723⟩,⟨Z2825,Z6879,Z2825,Z2825⟩,⟨Z4462,Z7555,Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4974,(R Z7757 u28 28),(R u76 Z182 76)⟩,⟨(R Z996 u28 28),(R Z5713 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6418 u98 98),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3319,Z7093,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),(R Z5125 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1184,(R Z5821 u109 109),Z1184,Z1184⟩,⟨(R u76 Z2286 76),(R Z6602 u98 98),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3550,(R (R Z7252 u28 28) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z599,(R (R Z5295 u56 56) u120 120),Z599,Z599⟩,⟨Z1498,Z6036,Z1498,Z1498⟩,⟨Z2640,(R Z6796 u28 28),Z2640,Z2640⟩,⟨Z3864,Z7443,Z3864,Z3864⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1794,(R Z6224 u47 47),Z1794,Z1794⟩,⟨(R u57 Z2947 57),(R Z6896 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4566,(R (R Z7594 u28 28) u47 47),Z4566,Z4566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4586 u127 127),(R Z7608 u98 98),(R u1 Z5 1)⟩,⟨(R u76 Z801 76),(R Z5577 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1816 u107 107),Z6244,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2953 121),Z6902,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4987 u117 117),(R (R Z7762 u28 28) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5725 u109 109),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z6432 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3326,Z7119,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z368 71),(R Z5138 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6614 u98 98),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3570,(R Z7257 u98 98),Z3570,Z3570⟩⟩,⟨⟨Z615,(R (R (R Z5307 u56 56) u117 117) u120 120),Z615,Z615⟩,⟨(R u126 Z1541 126),Z6050,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2646,Z6805,Z2646,Z2646⟩,⟨Z3881,(R (R Z7450 u28 28) u47 47),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4663 u56 56) u120 120),Z7672,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,Z6300,Z1832,Z1832⟩,⟨(R u57 Z3019 57),Z6957,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z290,(R Z5013 u109 109),(R (R Z7798 u98 98) u104 104),Z290⟩,⟨Z1088,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1088,Z1088⟩,⟨(R Z2055 u56 56),Z6488,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3384,Z7157,Z3384,Z3384⟩⟩,⟨⟨Z440,(R (R Z5167 u84 84) u109 109),Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6650,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3641,Z7274,Z3641,Z3641⟩⟩,⟨⟨Z663,(R (R Z5374 u90 90) u109 109),Z663,Z663⟩,⟨(R Z1603 u127 127),Z6100,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2669,(R Z6834 u104 104),Z2669,Z2669⟩,⟨(R Z4142 u84 84),(R (R Z7480 u47 47) u104 104),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4904 u84 84),(R Z7708 u98 98),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),Z5661,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1870 u98 98) u104 104),Z6350,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z3117,(R (R Z6996 u28 28) u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z317 7),(R Z5047 u117 117),(R Z7827 u47 47),(R u7 Z317 7)⟩,⟨Z1125,(R (R Z5776 u56 56) u120 120),Z1125,Z1125⟩,⟨(R Z2186 u98 98),Z6528,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3443,(R Z7194 u98 98),Z3443,Z3443⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5201 u90 90),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1384 91),Z5974,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2512 57),Z6694,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3716,(R Z7302 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z716 7),(R Z5406 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z6148,Z1659,Z1659⟩,⟨(R Z2716 u84 84),(R Z6861 u98 98),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R (R (R Z4302 u56 56) u90 90) u120 120),Z7515,(R (R (R Z4302 u56 56) u90 90) u120 120),(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4941 u90 90),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z5693,Z973,Z973⟩,⟨Z1924,(R Z6390 u47 47),Z1924,Z1924⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7034 u47 47),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z334,(R Z5071 u84 84),Z334,Z334⟩,⟨(R u71 Z1161 71),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,(R Z6570 u98 98),Z2256,Z2256⟩,⟨Z3515,(R Z7238 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u76 Z588 76),Z5275,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1464,Z6008,Z1464,Z1464⟩,⟨(R Z2607 u98 98),(R Z6759 u104 104),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3825,(R Z7413 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z774,Z5535,Z774,Z774⟩,⟨Z1735,(R Z6196 u28 28),Z1735,Z1735⟩,⟨Z2842,Z6885,Z2842,Z2842⟩,⟨(R (R Z4501 u56 56) u120 120),(R Z7568 u28 28),(R (R Z4501 u56 56) u120 120),(R (R Z4501 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7626 u104 104),(R u1 Z12 1)⟩,⟨Z808,(R (R Z5583 u117 117) u127 127),Z808,Z808⟩,⟨Z1820,(R Z6256 u28 28),Z1820,Z1820⟩,⟨(R u121 Z2957 121),Z6911,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4992,(R (R Z7766 u28 28) u47 47),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z5730 u109 109),Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z6446,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,(R (R Z7129 u28 28) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R (R Z5840 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6622 u98 98),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3610,(R Z7262 u47 47),Z3610,Z3610⟩⟩,⟨⟨Z623,(R (R (R Z5311 u56 56) u120 120) u127 127),Z623,Z623⟩,⟨Z1557,Z6060,Z1557,Z1557⟩,⟨Z2655,Z6811,Z2655,Z2655⟩,⟨(R Z3903 u84 84),(R Z7458 u47 47),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4698 u56 56) u120 120),(R (R Z7689 u28 28) u98 98),(R u65 Z29 65)⟩,⟨Z859,(R Z5639 u117 117),Z859,Z859⟩,⟨Z1836,(R Z6312 u28 28),Z1836,Z1836⟩,⟨(R u57 Z3030 57),Z6976,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z294,(R (R Z5021 u107 107) u109 109),(R Z7802 u98 98),Z294⟩,⟨Z1103,(R (R Z5757 u107 107) u117 117),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z6498,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3390,(R Z7166 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z464 u12 12),(R Z5172 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2472,(R Z6664 u47 47),Z2472,Z2472⟩,⟨Z3647,Z7282,Z3647,Z3647⟩⟩,⟨⟨Z683,(R (R Z5381 u90 90) u127 127),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6114,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2680,(R Z6841 u28 28),Z2680,Z2680⟩,⟨(R Z4172 u84 84),(R Z7486 u47 47),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4912 u84 84) u107 107),Z7714,(R u1 Z45 1)⟩,⟨Z917,(R Z5668 u117 117),Z917,Z917⟩,⟨Z1885,Z6360,Z1885,Z1885⟩,⟨Z3121,(R Z7009 u98 98),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5054 u56 56) u120 120),(R Z7836 u104 104),(R u71 Z321 71)⟩,⟨Z1129,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1129,Z1129⟩,⟨Z2204,(R (R Z6538 u28 28) u98 98),Z2204,Z2204⟩,⟨Z3471,(R Z7199 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z574 76),Z5222,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 Z1389 91),Z5982,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2542 121),(R Z6708 u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,(R Z7340 u47 47),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z6162,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z6867,Z2735,Z2735⟩,⟨(R Z4390 u109 109),(R Z7525 u28 28),(R Z4390 u109 109),(R Z4390 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4945 u90 90),(R (R Z7749 u28 28) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,(R (R (R Z5702 u56 56) u117 117) u120 120),Z980,Z980⟩,⟨Z1931,Z6400,Z1931,Z1931⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7044,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5086 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2268 u12 12),Z6580,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3524,(R Z7243 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5284 u107 107) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1475,(R Z6020 u47 47),Z1475,Z1475⟩,⟨(R Z2612 u98 98),(R Z6774 u104 104),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3854,Z7433,Z3854,Z3854⟩⟩,⟨⟨Z782,(R Z5541 u127 127),Z782,Z782⟩,⟨Z1770,Z6206,Z1770,Z1770⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6889,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4510 u127 127),Z7586,(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4634 u109 109) u117 117),Z7634,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R Z5605 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,Z6272,Z1824,Z1824⟩,⟨(R u121 Z2961 121),Z6934,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,Z5002,(R Z7775 u98 98),Z267⟩,⟨(R Z1072 u117 117),Z5736,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),(R Z6456 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,Z7144,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z421 65),(R Z5151 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5849 u117 117) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6632,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3615,(R Z7266 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1577,Z6074,Z1577,Z1577⟩,⟨Z2660,Z6816,Z2660,Z2660⟩,⟨(R Z4108 u117 117),(R (R Z7465 u47 47) u98 98),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4710 u56 56) u117 117) u120 120),(R (R Z7694 u28 28) u47 47),(R u65 Z33 65)⟩,⟨Z877,(R Z5648 u117 117),Z877,Z877⟩,⟨Z1853,Z6328,Z1853,Z1853⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6983,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z298,(R (R Z5032 u109 109) u117 117),(R (R Z7812 u47 47) u98 98),Z298⟩,⟨Z1109,(R Z5761 u109 109),Z1109,Z1109⟩,⟨Z2136,Z6506,Z2136,Z2136⟩,⟨Z3417,(R Z7170 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1372 91),Z5954,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2490,(R Z6676 u104 104),Z2490,Z2490⟩,⟨Z3663,(R Z7287 u47 47),Z3663,Z3663⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1640,Z6124,Z1640,Z1640⟩,⟨(R Z2687 u56 56),(R Z6846 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),Z7497,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4921 u90 90),Z7728,(R u65 Z66 65)⟩,⟨(R Z941 u27 27),(R Z5673 u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1895,(R Z6370 u98 98),Z1895,Z1895⟩,⟨(R u126 Z3197 126),(R Z7017 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5063 u84 84),(R (R Z7846 u47 47) u104 104),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R Z5790 u107 107) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R (R Z6550 u28 28) u104 104),Z2243,Z2243⟩,⟨Z3498,(R Z7205 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z579 76),(R Z5243 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1393 91),(R Z5990 u28 28),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2576,(R Z6723 u98 98),Z2576,Z2576⟩,⟨Z3776,(R Z7367 u47 47),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z745 71),Z5511,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6176,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2815 126),(R Z6876 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4425,(R Z7539 u98 98),Z4425,Z4425⟩⟩⟩,⟨⟨⟨Z164,Z4968,(R Z7753 u28 28),Z164⟩,⟨Z989,(R Z5709 u109 109),Z989,Z989⟩,⟨Z1960,(R Z6410 u28 28),Z1960,Z1960⟩,⟨(R (R Z3315 u120 120) u127 127),Z7070,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5113 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5817 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2283 76),(R Z6592 u47 47),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3546,(R Z7248 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1490,Z6028,Z1490,Z1490⟩,⟨Z2623,Z6789,Z2623,Z2623⟩,⟨Z3861,Z7437,Z3861,Z3861⟩⟩,⟨⟨Z787,(R Z5559 u109 109),Z787,Z787⟩,⟨Z1789,Z6218,Z1789,Z1789⟩,⟨(R u57 Z2939 57),(R Z6893 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4548,(R Z7591 u28 28),Z4548,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4640 u56 56) u109 109) u120 120),(R Z7650 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R (R Z5614 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z6288,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6943 u47 47),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z272,Z5006,(R Z7791 u47 47),Z272⟩,⟨Z1076,(R (R Z5744 u56 56) u120 120),Z1076,Z1076⟩,⟨Z2041,(R Z6476 u104 104),Z2041,Z2041⟩,⟨Z3376,(R Z7151 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6642 u47 47),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3632,(R Z7270 u98 98),Z3632,Z3632⟩⟩,⟨⟨Z652,(R (R Z5365 u90 90) u109 109),Z652,Z652⟩,⟨(R u91 Z1584 91),Z6086,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2664,(R Z6826 u47 47),Z2664,Z2664⟩,⟨Z4116,Z7470,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4723 u56 56) u120 120),(R Z7700 u104 104),(R u1 Z37 1)⟩,⟨Z897,Z5653,Z897,Z897⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6338 u47 47),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6991,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z5039 u56 56) u120 120),(R Z7823 u104 104),(R u7 Z311 7)⟩,⟨Z1119,Z5768,Z1119,Z1119⟩,⟨Z2151,(R Z6516 u104 104),Z2151,Z2151⟩,⟨Z3425,(R Z7185 u47 47),Z3425,Z3425⟩⟩,⟨⟨Z493,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z493,Z493⟩,⟨(R u91 Z1377 91),Z5964,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6684 u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3691,(R Z7291 u47 47),Z3691,Z3691⟩⟩,⟨⟨Z705,(R (R (R Z5400 u56 56) u90 90) u120 120),Z705,Z705⟩,⟨Z1655,(R Z6132 u28 28),Z1655,Z1655⟩,⟨Z2700,(R Z6857 u98 98),Z2700,Z2700⟩,⟨Z4248,(R Z7502 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z88,(R Z4933 u117 117),(R (R Z7738 u28 28) u47 47),Z88⟩,⟨(R u91 Z958 91),(R (R Z5683 u109 109) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1920 u117 117),Z6380,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3203 126),(R (R Z7028 u47 47) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5067 u84 84),(R Z7850 u47 47),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5796 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,(R (R Z6560 u28 28) u47 47),Z2248,Z2248⟩,⟨Z3505,Z7227,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z583 76),(R Z5264 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1439 76),(R Z5998 u98 98),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6741,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3799,(R Z7392 u47 47),Z3799,Z3799⟩⟩,⟨⟨(R u71 Z751 71),(R Z5520 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z6188,Z1724,Z1724⟩,⟨Z2836,(R Z6881 u47 47),Z2836,Z2836⟩,⟨Z4469,(R Z7559 u104 104),Z4469,Z4469⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4975 u117 117),(R Z7758 u28 28),(R u76 Z185 76)⟩,⟨Z1023,(R (R Z5714 u56 56) u120 120),Z1023,Z1023⟩,⟨(R (R Z1975 u98 98) u110 110),Z6422,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z3320,(R Z7097 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z362 71),(R Z5127 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1187,(R (R Z5822 u109 109) u127 127),Z1187,Z1187⟩,⟨(R u76 Z2287 76),(R Z6604 u98 98),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3563,(R Z7253 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z605,(R (R Z5300 u56 56) u120 120),Z605,Z605⟩,⟨Z1499,Z6040,Z1499,Z1499⟩,⟨Z2642,(R Z6798 u98 98),Z2642,Z2642⟩,⟨Z3866,(R (R Z7445 u28 28) u98 98),Z3866,Z3866⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5565 u109 109) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1797,Z6226,Z1797,Z1797⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6897,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4570,(R Z7595 u28 28),Z4570,Z4570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4594 u107 107),(R Z7613 u104 104),(R u1 Z6 1)⟩,⟨(R u76 Z802 76),(R (R Z5578 u56 56) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1817 u107 107),Z6248,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2954 121),Z6906,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4988 u56 56) u120 120),(R (R Z7763 u28 28) u47 47),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5726 u109 109),Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z6434,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3328,(R Z7120 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z5140 u84 84) u109 109),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1206 u56 56),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6616 u98 98),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3589,Z7258,Z3589,Z3589⟩⟩,⟨⟨Z618,(R Z5308 u117 117),Z618,Z618⟩,⟨(R u126 Z1542 126),Z6052,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2647,Z6807,Z2647,Z2647⟩,⟨Z3882,(R Z7451 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4666,(R Z7673 u104 104),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z5623 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z6304,Z1833,Z1833⟩,⟨(R u57 Z3020 57),(R Z6961 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z291,Z5014,(R Z7799 u98 98),Z291⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5753 u107 107) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2056 u56 56),Z6492,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3385,(R Z7158 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z459,(R (R (R Z5168 u84 84) u109 109) u117 117),Z459,Z459⟩,⟨(R u121 Z1280 121),(R (R Z5866 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,Z6652,Z2454,Z2454⟩,⟨Z3642,(R Z7275 u47 47),Z3642,Z3642⟩⟩,⟨⟨(R u46 Z667 46),(R Z5375 u90 90),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1606,Z6104,Z1606,Z1606⟩,⟨Z2670,Z6835,Z2670,Z2670⟩,⟨(R Z4150 u84 84),(R Z7482 u104 104),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4905 u84 84) u90 90),(R Z7710 u98 98),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5663 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,Z6352,Z1871,Z1871⟩,⟨Z3118,(R Z6997 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5048 u56 56) u120 120),Z7828,(R u71 Z318 71)⟩,⟨Z1126,Z5777,Z1126,Z1126⟩,⟨(R (R Z2187 u98 98) u110 110),Z6530,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3445,Z7195,Z3445,Z3445⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5204 u90 90) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1386 91),Z5976,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u57 Z2518 57),Z6698,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3725,Z7306,Z3725,Z3725⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z6152 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6864 u104 104),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4306 u90 90),Z7516,(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4942 u90 90),(R (R Z7744 u28 28) u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R (R Z5695 u56 56) u120 120),Z974,Z974⟩,⟨Z1925,(R Z6392 u47 47),Z1925,Z1925⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7038,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5072 u84 84) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5805 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2259,(R Z6572 u98 98),Z2259,Z2259⟩,⟨Z3519,Z7239,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z589 76),(R Z5280 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6010 u104 104),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2608,(R Z6761 u47 47),Z2608,Z2608⟩,⟨Z3830,(R Z7418 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R Z779 u12 12),Z5537,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1736,Z6200,Z1736,Z1736⟩,⟨(R Z2848 u56 56),Z6886,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4502 u56 56) u120 120),(R Z7578 u28 28),(R (R Z4502 u56 56) u120 120),(R (R Z4502 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4614 u107 107),(R Z7627 u47 47),(R u1 Z13 1)⟩,⟨Z811,(R (R (R Z5585 u56 56) u120 120) u127 127),Z811,Z811⟩,⟨Z1821,Z6260,Z1821,Z1821⟩,⟨(R u121 Z2958 121),(R Z6912 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4994 u109 109),(R (R Z7767 u28 28) u47 47),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R (R Z5731 u109 109) u127 127),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z6448,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R (R Z7132 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5148 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),Z5841,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6624 u98 98),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3611,Z7263,Z3611,Z3611⟩⟩,⟨⟨Z625,(R (R Z5336 u90 90) u117 117),Z625,Z625⟩,⟨Z1563,(R Z6062 u28 28),Z1563,Z1563⟩,⟨Z2656,(R Z6813 u104 104),Z2656,Z2656⟩,⟨Z3923,(R Z7461 u98 98),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4699 u56 56) u120 120),(R Z7691 u28 28),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5640 u56 56) u120 120),Z864,Z864⟩,⟨Z1837,Z6316,Z1837,Z1837⟩,⟨(R u57 Z3032 57),Z6978,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z295,(R Z5023 u107 107),(R (R Z7808 u98 98) u104 104),Z295⟩,⟨Z1105,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6500,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,(R Z7167 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5174 u84 84) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6666,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3649,(R Z7283 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z689,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6116,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2681,(R (R Z6843 u28 28) u104 104),Z2681,Z2681⟩,⟨(R (R Z4176 u84 84) u117 117),Z7490,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4913 u84 84) u109 109),(R Z7715 u47 47),(R u65 Z62 65)⟩,⟨Z924,(R (R Z5669 u56 56) u120 120),Z924,Z924⟩,⟨Z1888,(R Z6362 u28 28),Z1888,Z1888⟩,⟨Z3123,(R Z7012 u98 98),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5055 u56 56) u120 120) u127 127),Z7838,(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5784 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u47 47),(R Z6542 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3472,Z7200,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z575 76),(R Z5227 u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1390 91),Z5984,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2547 121),Z6710,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,Z7342,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z6164,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6871 u47 47),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4408 u117 117),(R (R Z7528 u28 28) u47 47),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R Z4946 u90 90),(R Z7750 u28 28),Z141⟩,⟨Z982,(R Z5703 u117 117),Z982,Z982⟩,⟨(R u46 Z1935 46),Z6404,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z3302 126),(R Z7050 u47 47),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5107 u84 84) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R (R Z5812 u107 107) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2279,(R Z6584 u104 104),Z2279,Z2279⟩,⟨Z3528,Z7244,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z593 76),(R Z5285 u109 109),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1484,Z6022,Z1484,Z1484⟩,⟨Z2613,(R Z6785 u98 98),Z2613,Z2613⟩,⟨Z3858,(R Z7434 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R Z783 u12 12),(R Z5542 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1773,Z6208,Z1773,Z1773⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6890,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4524 u109 109),(R Z7588 u28 28),(R Z4524 u109 109),(R Z4524 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4637 u56 56) u109 109) u120 120),Z7636,(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R Z5608 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,(R Z6276 u104 104),Z1825,Z1825⟩,⟨(R u121 Z2962 121),Z6935,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R Z5003 u107 107),Z7778,Z268⟩,⟨(R Z1073 u117 117),(R Z5737 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2022 71),Z6460,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R Z7145 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5153 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5850 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6634 u104 104),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3616,(R (R Z7267 u98 98) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5351 u90 90) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1578 u27 27),Z6076,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2661,Z6817,Z2661,Z2661⟩,⟨(R (R Z4111 u56 56) u120 120),(R Z7466 u98 98),(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7695 u28 28),(R u65 Z34 65)⟩,⟨Z879,(R (R Z5649 u117 117) u127 127),Z879,Z879⟩,⟨Z1854,(R Z6330 u104 104),Z1854,Z1854⟩,⟨Z3071,(R Z6984 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5033 u56 56) u109 109) u120 120),(R Z7813 u98 98),(R u7 Z304 7)⟩,⟨Z1114,(R Z5762 u109 109),Z1114,Z1114⟩,⟨(R u46 Z2143 46),Z6508,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3420,Z7173,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z481 76),(R Z5181 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 Z1373 91),Z5956,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z6678 u47 47) u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3665,Z7288,Z3665,Z3665⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5396 u90 90) u109 109) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1649,Z6126,Z1649,Z1649⟩,⟨(R Z2691 u56 56),(R Z6848 u98 98),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨(R (R (R Z4180 u56 56) u84 84) u120 120),Z7499,(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4927,Z7729,(R u65 Z67 65)⟩,⟨(R Z942 u27 27),(R (R Z5676 u107 107) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1897,Z6374,Z1897,Z1897⟩,⟨(R u126 Z3199 126),Z7018,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5064 u84 84) u107 107),(R (R Z7847 u47 47) u104 104),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,(R (R Z6552 u28 28) u104 104),Z2244,Z2244⟩,⟨Z3500,Z7213,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z580 76),(R Z5250 u109 109),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5992 u28 28),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6724,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3780,(R Z7370 u98 98),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z746 71),(R Z5513 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1706 u98 98),Z6178,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u126 Z2816 126),(R Z6877 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4434 u107 107),(R Z7544 u98 98),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4971 u109 109),(R (R Z7754 u28 28) u104 104),(R Z165 u12 12)⟩,⟨(R Z992 u28 28),Z5710,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),(R Z6412 u28 28),(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨Z3317,Z7081,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5114 u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,(R (R Z5819 u109 109) u117 117),Z1177,Z1177⟩,⟨(R u76 Z2284 76),Z6594,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3547,(R (R Z7249 u28 28) u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z597 76),Z5292,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1495,Z6030,Z1495,Z1495⟩,⟨Z2632,Z6793,Z2632,Z2632⟩,⟨Z3862,Z7440,Z3862,Z3862⟩⟩,⟨⟨Z788,(R Z5561 u109 109),Z788,Z788⟩,⟨Z1790,Z6220,Z1790,Z1790⟩,⟨(R u57 Z2941 57),Z6894,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4554 u107 107),(R (R Z7592 u28 28) u104 104),(R Z4554 u107 107),(R Z4554 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4644 u109 109),Z7659,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z5615,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z6292,Z1829,Z1829⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6945,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z287,(R Z5008 u117 117),Z7792,Z287⟩,⟨Z1077,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1077,Z1077⟩,⟨Z2052,Z6480,Z2052,Z2052⟩,⟨Z3378,(R Z7153 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5158 u84 84) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5859 u117 117) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6644 u47 47),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3633,(R Z7271 u98 98),Z3633,Z3633⟩⟩,⟨⟨Z653,(R Z5366 u90 90),Z653,Z653⟩,⟨(R u91 Z1585 91),(R Z6092 u47 47),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2665,(R Z6829 u28 28),Z2665,Z2665⟩,⟨(R Z4121 u84 84),(R Z7471 u47 47),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4724 u56 56) u120 120),Z7701,(R u1 Z38 1)⟩,⟨Z909,(R Z5655 u109 109),Z909,Z909⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6340 u47 47),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6993 u28 28) u98 98),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z5040,(R (R Z7824 u47 47) u104 104),(R u7 Z314 7)⟩,⟨Z1121,(R (R Z5771 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u46 Z2154 46),Z6518,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3427,Z7191,Z3427,Z3427⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5188 u84 84) u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1378 91),Z5968,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6686 u104 104),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3692,Z7295,Z3692,Z3692⟩⟩,⟨⟨(R u7 Z707 7),(R Z5401 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,Z6136,Z1656,Z1656⟩,⟨Z2706,(R (R Z6858 u98 98) u104 104),Z2706,Z2706⟩,⟨(R Z4258 u90 90),Z7508,(R Z4258 u90 90),(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4934 u56 56) u120 120),(R Z7740 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z961 91),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6382 u104 104),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z3204 126),(R Z7030 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5068 u84 84),Z7851,(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,(R Z6562 u28 28),Z2250,Z2250⟩,⟨Z3506,Z7229,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5265 u56 56) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,(R Z6000 u98 98),Z1447,Z1447⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6743 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3803,(R Z7396 u47 47),Z3803,Z3803⟩⟩,⟨⟨Z754,Z5527,Z754,Z754⟩,⟨Z1726,Z6190,Z1726,Z1726⟩,⟨Z2837,(R Z6882 u47 47),Z2837,Z2837⟩,⟨(R Z4478 u107 107),(R Z7561 u47 47),(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4976 u56 56) u120 120),(R (R Z7759 u28 28) u104 104),(R Z190 u84 84)⟩,⟨Z1032,Z5715,Z1032,Z1032⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),Z6424,(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨Z3321,(R Z7104 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),(R Z5128 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1193,Z1193⟩,⟨(R u76 Z2288 76),(R Z6606 u98 98),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3564,(R (R Z7254 u28 28) u47 47),Z3564,Z3564⟩⟩,⟨⟨Z606,Z5301,Z606,Z606⟩,⟨(R u126 Z1530 126),Z6044,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2643,Z6799,Z2643,Z2643⟩,⟨Z3868,(R Z7447 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5569 u56 56) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1813 u107 107),Z6232,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2949 121),(R Z6898 u47 47),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4578 u56 56) u120 120),(R Z7596 u28 28),(R (R Z4578 u56 56) u120 120),(R (R Z4578 u56 56) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4602 u107 107),Z7614,(R u1 Z7 1)⟩,⟨(R u76 Z803 76),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1818,Z6252,Z1818,Z1818⟩,⟨(R u121 Z2955 121),(R Z6909 u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4990 u127 127),(R Z7764 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R (R Z5728 u109 109) u117 117),Z1047,Z1047⟩,⟨(R u7 Z1990 7),(R Z6440 u47 47),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3341,Z7121,Z3341,Z3341⟩⟩,⟨⟨Z387,(R Z5141 u84 84),Z387,Z387⟩,⟨(R Z1207 u56 56),(R (R (R Z5835 u56 56) u109 109) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6618 u47 47) u98 98),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3591,(R Z7260 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z620,(R (R Z5309 u117 117) u127 127),Z620,Z620⟩,⟨(R u126 Z1546 126),Z6056,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2649,(R Z6808 u28 28),Z2649,Z2649⟩,⟨Z3883,Z7454,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4682 u56 56) u120 120),Z7684,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,Z6308,Z1834,Z1834⟩,⟨(R u57 Z3021 57),Z6971,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z292,(R (R Z5018 u56 56) u120 120),(R (R Z7800 u47 47) u98 98),Z292⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5754 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2083,(R Z6494 u28 28),Z2083,Z2083⟩,⟨Z3386,Z7162,Z3386,Z3386⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2465 46),(R Z6656 u104 104),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3644,Z7277,Z3644,Z3644⟩⟩,⟨⟨Z679,(R (R (R Z5379 u56 56) u90 90) u120 120),Z679,Z679⟩,⟨Z1614,Z6108,Z1614,Z1614⟩,⟨Z2674,Z6837,Z2674,Z2674⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7483 u47 47),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4910 u84 84),(R Z7711 u98 98),(R u1 Z43 1)⟩,⟨(R Z915 u90 90),(R Z5664 u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1876,Z6356,Z1876,Z1876⟩,⟨Z3119,(R (R Z6998 u28 28) u47 47),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5051 u56 56) u117 117) u120 120),Z7829,(R u71 Z319 71)⟩,⟨Z1127,(R (R Z5780 u56 56) u120 120),Z1127,Z1127⟩,⟨(R (R Z2188 u98 98) u110 110),Z6532,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3469,(R Z7197 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1387 91),Z5978,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2535 121),Z6700,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3729,Z7309,Z3729,Z3729⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z6154,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6865,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4308 u90 90),Z7518,(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4943 u90 90) u107 107),(R (R (R Z7745 u28 28) u47 47) u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z5696,Z976,Z976⟩,⟨Z1928,Z6394,Z1928,Z1928⟩,⟨(R (R Z3233 u61 61) u64 64),Z7042,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5081 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2264 u12 12),Z6574,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3521,(R Z7240 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6012 u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2610 u98 98),(R Z6771 u98 98),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3833,(R Z7420 u47 47),Z3833,Z3833⟩⟩,⟨⟨(R Z780 u12 12),(R Z5538 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1738,(R Z6202 u98 98),Z1738,Z1738⟩,⟨(R Z2850 u56 56),Z6887,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R Z4504 u56 56) u120 120),Z7581,(R (R Z4504 u56 56) u120 120),(R (R Z4504 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4624 u109 109),Z7632,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z5587,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z6264 u98 98),Z1822,Z1822⟩,⟨(R u121 Z2959 121),Z6916,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4998 u117 117),(R Z7768 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z5732,Z1060,Z1060⟩,⟨(R u71 Z2018 71),Z6450,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R (R Z7134 u28 28) u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5149 u84 84) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5844 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6626 u98 98),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3613,Z7264,Z3613,Z3613⟩⟩,⟨⟨Z631,(R (R (R Z5337 u56 56) u90 90) u120 120),Z631,Z631⟩,⟨Z1569,(R Z6064 u28 28),Z1569,Z1569⟩,⟨Z2658,Z6814,Z2658,Z2658⟩,⟨(R (R Z3963 u56 56) u120 120),(R (R Z7463 u98 98) u104 104),(R (R Z3963 u56 56) u120 120),(R (R Z3963 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4700 u56 56) u120 120),(R (R Z7692 u28 28) u104 104),(R u65 Z31 65)⟩,⟨Z869,(R (R Z5644 u56 56) u120 120),Z869,Z869⟩,⟨Z1838,(R Z6320 u98 98),Z1838,Z1838⟩,⟨(R u121 Z3046 121),Z6981,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z296,(R Z5029 u109 109),(R (R Z7810 u98 98) u104 104),Z296⟩,⟨Z1107,(R Z5759 u107 107),Z1107,Z1107⟩,⟨(R u121 Z2119 121),(R Z6502 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,Z7168,Z3413,Z3413⟩⟩,⟨⟨Z473,(R (R (R Z5175 u56 56) u84 84) u120 120),Z473,Z473⟩,⟨(R u91 Z1369 91),(R (R Z5871 u117 117) u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2486,Z6672,Z2486,Z2486⟩,⟨Z3651,(R (R Z7284 u47 47) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z692,(R (R Z5388 u90 90) u107 107),Z692,Z692⟩,⟨Z1637,Z6118,Z1637,Z1637⟩,⟨Z2682,(R Z6844 u28 28),Z2682,Z2682⟩,⟨(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7491 u28 28),(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4915 u84 84),Z7717,(R u65 Z63 65)⟩,⟨(R Z938 u27 27),Z5670,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1893,(R Z6364 u28 28),Z1893,Z1893⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7014 u98 98),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5059 u84 84),(R Z7844 u104 104),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z5786 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u47 47),(R Z6544 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3473,Z7201,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z577 76),(R Z5231 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 Z1391 91),Z5986,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2548 121),Z6712,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3762,Z7346,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z6168,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6874 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4412 u56 56) u120 120),(R Z7529 u28 28),(R (R Z4412 u56 56) u120 120),(R (R Z4412 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4948 u90 90) u117 117),(R (R Z7751 u28 28) u47 47),(R Z162 u12 12)⟩,⟨Z983,(R (R Z5705 u56 56) u120 120),Z983,Z983⟩,⟨Z1937,Z6406,Z1937,Z1937⟩,⟨(R u126 Z3303 126),Z7051,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5111 u84 84) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2281 76),Z6586,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3530,Z7246,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z594 76),(R Z5287 u109 109),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1485,Z6024,Z1485,Z1485⟩,⟨Z2619,Z6786,Z2619,Z2619⟩,⟨Z3859,Z7435,Z3859,Z3859⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5548 u56 56) u120 120),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1787,Z6212,Z1787,Z1787⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6891 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4528,(R (R Z7589 u28 28) u98 98),Z4528,Z4528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4638 u56 56) u109 109) u120 120),Z7639,(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R Z5609 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1826,Z6280,Z1826,Z1826⟩,⟨(R u121 Z2963 121),Z6939,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,(R Z5004 u109 109),Z7781,Z269⟩,⟨(R Z1074 u117 117),(R (R Z5740 u56 56) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2023 71),Z6468,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R (R Z7147 u98 98) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6636 u104 104),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3619,(R Z7268 u98 98),Z3619,Z3619⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5355 u90 90) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1579 u27 27),Z6080,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2662,(R Z6821 u98 98),Z2662,Z2662⟩,⟨(R (R Z4112 u56 56) u120 120),(R Z7467 u98 98),(R (R Z4112 u56 56) u120 120),(R (R Z4112 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R Z4716 u117 117),(R Z7696 u28 28),Z35⟩,⟨Z882,(R (R Z5650 u56 56) u120 120),Z882,Z882⟩,⟨Z1864,(R Z6332 u104 104),Z1864,Z1864⟩,⟨(R (R Z3092 u58 58) u64 64),Z6985,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5034 u109 109),(R (R Z7815 u47 47) u98 98),(R u7 Z306 7)⟩,⟨Z1115,(R (R Z5764 u109 109) u117 117),Z1115,Z1115⟩,⟨(R u46 Z2147 46),Z6512,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3422,Z7179,Z3422,Z3422⟩⟩,⟨⟨Z484,(R (R Z5182 u84 84) u127 127),Z484,Z484⟩,⟨(R u91 Z1375 91),Z5960,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z6680 u47 47) u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3689,Z7289,Z3689,Z3689⟩⟩,⟨⟨(R Z703 u110 110),(R Z5397 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1653,Z6128,Z1653,Z1653⟩,⟨Z2694,(R Z6851 u104 104),Z2694,Z2694⟩,⟨(R Z4240 u117 117),Z7500,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4931,(R Z7730 u47 47),(R u65 Z69 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1898,Z6376,Z1898,Z1898⟩,⟨(R u126 Z3200 126),Z7021,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5065 u84 84) u109 109),(R Z7848 u104 104),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,(R Z6554 u28 28),Z2245,Z2245⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5255 u56 56) u120 120),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u91 Z1427 91),Z5994,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6726 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3784,(R Z7378 u104 104),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z748 71),(R Z5517 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1718,Z6180,Z1718,Z1718⟩,⟨(R u126 Z2818 126),(R Z6878 u47 47),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4453 u117 117),(R Z7547 u104 104),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4972,(R (R Z7756 u28 28) u47 47),(R Z166 u12 12)⟩,⟨(R Z994 u28 28),Z5711,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z6416,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨Z3318,(R Z7085 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1182,Z1182⟩,⟨Z2285,Z6600,Z2285,Z2285⟩,⟨Z3548,(R Z7250 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z598 76),(R Z5294 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1496,Z6032,Z1496,Z1496⟩,⟨Z2634,Z6795,Z2634,Z2634⟩,⟨Z3863,(R Z7441 u47 47),Z3863,Z3863⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5562 u109 109) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1791,(R Z6222 u47 47),Z1791,Z1791⟩,⟨(R u57 Z2946 57),Z6895,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4562,(R Z7593 u28 28),Z4562,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4646 u109 109) u127 127),(R Z7666 u98 98),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z5616 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,Z6294,Z1830,Z1830⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6948,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z288,(R (R Z5009 u56 56) u120 120),Z7793,Z288⟩,⟨Z1079,(R Z5748 u117 117),Z1079,Z1079⟩,⟨(R Z2053 u56 56),(R Z6484 u47 47),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3380,Z7154,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5860 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6646,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3635,Z7272,Z3635,Z3635⟩⟩,⟨⟨Z654,(R (R (R Z5370 u56 56) u90 90) u120 120),Z654,Z654⟩,⟨(R u91 Z1590 91),Z6094,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2666,(R Z6831 u98 98),Z2666,Z2666⟩,⟨(R Z4123 u84 84),Z7473,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7705 u98 98),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5657,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1868 u98 98),Z6342,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z3114,(R Z6994 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z315 7),(R Z5041 u127 127),(R Z7825 u104 104),(R u7 Z315 7)⟩,⟨Z1123,Z5772,Z1123,Z1123⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6524 u47 47),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3428,(R Z7192 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1379 91),Z5970,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2507,(R Z6688 u104 104),Z2507,Z2507⟩,⟨Z3694,Z7298,Z3694,Z3694⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5402 u90 90) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1657,Z6142,Z1657,Z1657⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6859 u98 98),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z4262 u90 90),(R Z7512 u28 28),(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4935,(R (R Z7741 u28 28) u98 98),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5690 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6384 u104 104),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z3206 126),(R Z7031 u47 47),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5069 u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5800 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2253,(R Z6564 u28 28),Z2253,Z2253⟩,⟨Z3509,(R Z7233 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z586 76),(R Z5273 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1458,Z6002,Z1458,Z1458⟩,⟨Z2590,(R Z6756 u98 98),Z2590,Z2590⟩,⟨Z3823,(R Z7401 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z758,(R (R Z5529 u56 56) u120 120),Z758,Z758⟩,⟨Z1729,Z6192,Z1729,Z1729⟩,⟨Z2838,Z6883,Z2838,Z2838⟩,⟨Z4490,(R Z7564 u47 47),Z4490,Z4490⟩⟩⟩,⟨⟨⟨Z194,(R Z4978 u127 127),(R (R (R Z7760 u28 28) u47 47) u104 104),Z194⟩,⟨Z1038,(R (R Z5717 u107 107) u109 109),Z1038,Z1038⟩,⟨Z1977,Z6428,Z1977,Z1977⟩,⟨Z3322,Z7107,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z365 71),(R Z5132 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,(R (R Z5828 u109 109) u117 117),Z1196,Z1196⟩,⟨(R Z2289 u107 107),(R (R Z6610 u98 98) u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3566,(R Z7255 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z609,(R (R Z5304 u56 56) u120 120),Z609,Z609⟩,⟨(R u126 Z1535 126),Z6046,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2644,Z6802,Z2644,Z2644⟩,⟨Z3875,(R (R Z7448 u28 28) u104 104),Z3875,Z3875⟩⟩,⟨⟨Z799,(R Z5573 u117 117),Z799,Z799⟩,⟨Z1814,Z6236,Z1814,Z1814⟩,⟨(R u121 Z2950 121),Z6899,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4582,(R Z7605 u98 98),Z4582,Z4582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34572 ok34572)
