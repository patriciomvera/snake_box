import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s23138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119860189937736) (lf 57349) (lf 57349)) (node (lf 1333122667527847972) (lf 118754235842568) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 5704933395) (lf 140204243140798)) (node (node (lf 5435957257) (lf 126459138850916) (lf 5435957257) (lf 5435957257)) (node (lf 2523156) (lf 8191048005539336503318) (lf 2523156) (lf 2523156)) (lf 6241869853) (lf 3408183)) (node (node (lf 1269787) (lf 1103512760656707606) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 828759099599880230) (lf 106115691421873) (lf 106115691421873)) (lf 134155788370116) (lf 3416479)) (node (node (lf 10625756967207516225552) (lf 792710503452475400) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166964745) (lf 972885278631592004) (lf 48933166964745) (lf 48933166964745)) (lf 16040730801) (lf 9371954890327439704108))) (node (node (node (lf 4630585349) (lf 9371972920119112007752) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511147) (lf 7969660049559096819724) (lf 103915728511147) (lf 103915728511147)) (lf 119311307530437) (lf 3326217)) (node (node (lf 10403094675) (lf 134700240912392) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 7674566195271317061658) (lf 105015642841255) (lf 105015642841255)) (lf 123710025195679) (lf 3227975)) (node (node (lf 18143888187405) (lf 1103473179177041956) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 7969849215037097885734) (lf 5570617411) (lf 5570617411)) (lf 135805726941351) (lf 8412535038512355262492)) (node (node (lf 123708011454609) (lf 747685501624123400) (lf 123708011454609) (lf 123708011454609)) (lf 114362699792580) (lf 2023603) (lf 119858981978166))) (node (node (node (lf 581639) (lf 123159932829786) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 7969732107153134878732) (lf 7449485359) (lf 7449485359)) (lf 1549291054346960968) (lf 3211543)) (node (node (lf 117108525670547) (lf 1103463281961631756) (lf 117108525670547) (lf 117108525670547)) (node (lf 21072691242) (lf 7453223284083444187168) (lf 21072691242) (lf 21072691242)) (lf 12986944728738600517712) (lf 3178841)) (node (node (lf 6936696433977169445004) (lf 1103490771766001706) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907571876035) (lf 104465953521726) (lf 125907571876035) (lf 125907571876035)) (lf 8121032777) (lf 136349911810076)) (node (node (lf 1351717) (lf 91266444738568) (lf 1351717) (lf 1351717)) (lf 6375989323) (lf 16712130791) (lf 8486529194683838267446))) (node (node (node (lf 647215) (lf 125358553464916) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 7305604288900155785236) (lf 16040583343) (lf 16040583343)) (lf 12765570287955625001034) (lf 3227943)) (node (node (lf 10805764245) (lf 1103478675661520916) (lf 10805764245) (lf 10805764245)) (node (lf 140200686117039) (lf 6494001601647080685604) (lf 140200686117039) (lf 140200686117039)) (lf 6913024035) (lf 3285391)) (node (node (lf 10805829787) (lf 1103490773510832196) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106338197510) (lf 8191246185913173721150) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13503584176538181550126) (lf 109962706092076)) (node (node (lf 127005875364007) (lf 882809985133166600) (lf 127005875364007) (lf 127005875364007)) (lf 53331750412361) (lf 893021) (lf 116561118134336)))) (node (node (node (node (lf 548883) (lf 116561655005256) (lf 548883) (lf 548883)) (node (lf 1342097980676988962) (lf 5682263784414951669772) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14698569923) (lf 3195139)) (node (node (lf 10805715085) (lf 139654620758136) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 7010510428015306260502) (lf 34638307581975) (lf 34638307581975)) (lf 15101305051) (lf 3391803)) (node (node (lf 120407194837147) (lf 134702523695130) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557171377) (lf 8191147093527231856678) (lf 106115557171377) (lf 106115557171377)) (lf 1892455) (lf 3383707)) (node (node (lf 12953329823) (lf 747678904554258440) (lf 12953329823) (lf 12953329823)) (node (lf 44535120437257) (lf 972888577166475338) (lf 44535120437257) (lf 44535120437257)) (lf 15973613744) (lf 9371981911925203976236))) (node (node (node (lf 2483200005) (lf 1736788) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 6125012663782550487052) (lf 103915728511141) (lf 103915728511141)) (lf 121510330671253) (lf 3260685)) (node (node (lf 12013723795) (lf 134701314785288) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 7969741122048971030554) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140202699612319) (lf 3162443)) (node (node (lf 88521223397517) (lf 1103489671851704356) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 936839988938145830) (lf 15235326147) (lf 15235326147)) (lf 1071983720075411622) (lf 9150449837458353291292)) (node (node (lf 2886000675) (lf 792723697592205320) (lf 2886000675) (lf 2886000675)) (lf 1663051) (lf 1108019663920054450) (lf 139650191573046))) (node (node (node (lf 1206988890464952324) (lf 139652607492186) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 4228243495) (lf 7969759128750899150860) (lf 4228243495) (lf 4228243495)) (lf 123709622493385) (lf 3326231)) (node (node (lf 117108525670533) (lf 134702523580428) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 828753601639006240) (lf 12684992669) (lf 12684992669)) (lf 123710025113761) (lf 3391835)) (node (node (lf 8117414157133615890572) (lf 1103489672657010736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907571875973) (lf 999906881764573252) (lf 125907571875973) (lf 125907571875973)) (lf 16040681643) (lf 125354795368476)) (node (node (lf 6778363941) (lf 855780690384781320) (lf 6778363941) (lf 6778363941)) (lf 7449862223) (lf 16577781943) (lf 109964048269376))) (node (node (node (lf 1695889) (lf 8486529211176512684116) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 828750302298767380) (lf 106114751783085) (lf 106114751783085)) (lf 122610245066955) (lf 3457321)) (node (node (lf 14563942551) (lf 1103496267847827476) (lf 14563942551) (lf 14563942551)) (node (lf 864796144030826654) (lf 7969759141945038684196) (lf 864796144030826654) (lf 864796144030826654)) (lf 15369789603) (lf 3359091)) (node (node (lf 10671579287) (lf 1103496271203270726) (lf 10671579287) (lf 10671579287)) (node (lf 126457260597442) (lf 7969930293024530235454) (lf 126457260597442) (lf 126457260597442)) (lf 1958063) (lf 1409068)) (node (node (lf 126456052433063) (lf 999903577189629960) (lf 126456052433063) (lf 126456052433063)) (lf 12396644407632502259728) (lf 1810621) (lf 126456722931776)))) (node (node (node (node (lf 1597573) (lf 123158724870216) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 6272559594774731063308) (lf 1417261) (lf 1417261)) (lf 51132995624981) (lf 3449251)) (node (node (lf 14027071633) (lf 9150621011627589025888) (lf 14027071633) (lf 14027071633)) (node (lf 1396180759362191382) (lf 855766399552307222) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 15101304989) (lf 3408193)) (node (node (lf 981871590655615122) (lf 1103472079396962336) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 869299194305118368) (lf 891813892429758502) (lf 869299194305118368) (lf 869299194305118368)) (lf 57731273252903) (lf 1026926274868150279)) (node (node (lf 12953329821) (lf 855766396733407240) (lf 12953329821) (lf 12953329821)) (lf 57730333810761) (lf 811091) (lf 8265006136212335362102))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 7674539165976971395084) (lf 792728653582860428) (lf 792728653582860428)) (lf 9003002017000365523092) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 134703328296968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 891813891624452122) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9371954918371161129118) (lf 3211601)) (node (node (lf 121506572230805) (lf 1103500666968145956) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 7674737340853250474026) (lf 15235375299) (lf 15235375299)) (lf 66527500755045) (lf 8412616103305648078876)) (node (node (lf 12013838499) (lf 90166933094408) (lf 12013838499) (lf 12013838499)) (lf 14698504387) (lf 2023543) (lf 9371900852629469298742))) (node (node (node (lf 774704907479523460) (lf 139653010145376) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702695) (lf 999900281742016524) (lf 11879702695) (lf 11879702695)) (lf 14564368585) (lf 3326235)) (node (node (lf 1252017190627065862) (lf 1103503963892465676) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4362592303) (lf 792721502327144480) (lf 4362592303) (lf 4362592303)) (lf 1013431976714764496) (lf 3514795)) (node (node (lf 4228128799) (lf 134701986414640) (lf 4228128799) (lf 4228128799)) (node (lf 1026930679425286276) (lf 999907981276201030) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15973564586) (lf 9372062967922403770396)) (node (node (lf 125355869642914) (lf 96764002959368) (lf 125355869642914) (lf 125355869642914)) (lf 16040730831) (lf 206716307161192) (lf 116561118134336))) (node (node (node (lf 113261375897744) (lf 125358956118106) (lf 113261375897744) (lf 113261375897744)) (node (lf 12953460909) (lf 7969714097152671875092) (lf 12953460909) (lf 12953460909)) (lf 999920078253867210) (lf 3457325)) (node (node (lf 14564139157) (lf 1103473178237517846) (lf 14564139157) (lf 14564139157)) (node (lf 9371810785588483047582) (lf 101166076461092) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1859779) (lf 3424633)) (node (node (lf 14966579351) (lf 1103503968455868496) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 972881980096708670) (lf 44535120453701) (lf 44535120453701)) (lf 17114718415) (lf 139649520484396)) (node (node (lf 7046750245) (lf 972885277557686280) (lf 7046750245) (lf 7046750245)) (lf 15101206735) (lf 1720444884563640414) (lf 9371954901322555981888)))) (node (node (node (node (lf 106663500726404) (lf 139651399532616) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055082509) (lf 7231790286609372577804) (lf 26941055082509) (lf 26941055082509)) (lf 12544200349672429731908) (lf 3178761)) (node (node (lf 1543675923) (lf 9371981942711529554020) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 6125039693076896153626) (lf 135802505339063) (lf 135802505339063)) (lf 69825498701915) (lf 3195205)) (node (node (lf 1286173) (lf 1103489671583268896) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 999900283486847014) (lf 1597507) (lf 1597507)) (lf 131407143526599) (lf 9371720694350722990108)) (node (node (lf 123708011454621) (lf 720660604922314760) (lf 123708011454621) (lf 123708011454621)) (lf 114912455614661) (lf 2007251) (lf 8412616117599299239990))) (node (node (node (lf 13221798021) (lf 1867876) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 7010483400919983849484) (lf 1433647) (lf 1433647)) (lf 66526963769429) (lf 3178773)) (node (node (lf 5704425477) (lf 134704670638088) (lf 5704425477) (lf 5704425477)) (node (lf 16711622839) (lf 7674737332057157451802) (lf 16711622839) (lf 16711622839)) (lf 53332690018385) (lf 3391829)) (node (node (lf 103914654638221) (lf 134702523793446) (lf 103914654638221) (lf 103914654638221)) (node (lf 55531042021381) (lf 855780693203468336) (lf 55531042021381) (lf 55531042021381)) (lf 7047274569) (lf 119857237147676)) (node (node (lf 15235080355) (lf 891803990382395400) (lf 15235080355) (lf 15235080355)) (lf 5436465223) (lf 8523800679) (lf 139650191573046))) (node (node (node (lf 253969) (lf 136354877866086) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1071933684510949388) (lf 12819226795) (lf 12819226795)) (lf 16711885001) (lf 3244321)) (node (node (lf 12282159251) (lf 1103469879568367636) (lf 12282159251) (lf 12282159251)) (node (lf 8523341879) (lf 8191210140623480274976) (lf 8523341879) (lf 8523341879)) (lf 1013430876934635680) (lf 3539303)) (node (node (lf 6375596059) (lf 134704671424600) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 7305793463174249873470) (lf 1630279) (lf 1630279)) (lf 69826438291535) (lf 8486322023603420708908)) (node (node (lf 125355869642884) (lf 111063023042568) (lf 125355869642884) (lf 125355869642884)) (lf 14966972615) (lf 136905708437720) (lf 125357211287616))) (node (node (node (lf 3288473613) (lf 125359358771296) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 792714905257377812) (lf 12282388643) (lf 12282388643)) (lf 999919527894007962) (lf 3473717)) (node (node (lf 972878685320429716) (lf 1103496267982045206) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926223028272) (lf 936838889426518052) (lf 175926223028272) (lf 175926223028272)) (lf 13134568226422340206660) (lf 3187075)) (node (node (lf 53330676293661) (lf 666609712007053320) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852103) (lf 7969885260326791331908) (lf 48933703852103) (lf 48933703852103)) (lf 16040911023) (lf 9371900847131911159852)) (node (node (lf 3288637449) (lf 108858631045128) (lf 3288637449) (lf 3288637449)) (lf 15101206673) (lf 140204310388927) (lf 9371981922920320254016))))) (node (node (node (node (node (lf 155653) (lf 125357748158536) (lf 155653) (lf 155653)) (node (lf 1333122666856742920) (lf 122052770775048) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 14698586323) (lf 140203706269886)) (node (node (lf 3288604689) (lf 136354743648356) (lf 3288604689) (lf 3288604689)) (node (lf 20669825044) (lf 720658410730946582) (lf 20669825044) (lf 20669825044)) (lf 6510321749) (lf 3424567)) (node (node (lf 6107144219) (lf 1103469879971020826) (lf 6107144219) (lf 6107144219)) (node (lf 106115691389105) (lf 7010555472807673069606) (lf 106115691389105) (lf 106115691389105)) (lf 134155788370084) (lf 3441021)) (node (node (lf 10805829789) (lf 76972793364488) (lf 10805829789) (lf 10805829789)) (node (lf 57729259986953) (lf 7969930297422576746566) (lf 57729259986953) (lf 57729259986953)) (lf 1949904) (lf 8486529189186280128556))) (node (node (node (lf 1409392645) (lf 9150620998433449492552) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 8191020978444014092300) (lf 97318390292621) (lf 97318390292621)) (lf 117112149942421) (lf 3178765)) (node (node (lf 12013707411) (lf 134700509380616) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 7969714100451206758426) (lf 105015642841239) (lf 105015642841239)) (lf 140202833862863) (lf 3260743)) (node (node (lf 51129505521685) (lf 1103475378200330276) (lf 51129505521685) (lf 51129505521685)) (node (lf 13356277955) (lf 855775195645329446) (lf 13356277955) (lf 13356277955)) (lf 131407143297191) (lf 9371765730346996776988)) (node (node (lf 8265006124671624773776) (lf 792721498568917000) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 118760746303684) (lf 1859795) (lf 123157516910646))) (node (node (node (lf 9740205138888510980100) (lf 125358956118106) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 6494001588452941152268) (lf 3154468903) (lf 3154468903)) (lf 1549304248956297300) (lf 3227927)) (node (node (lf 10537312389) (lf 1103466580496564236) (lf 10537312389) (lf 10537312389)) (node (lf 21072691226) (lf 8191093047033168429088) (lf 21072691226) (lf 21072691226)) (lf 123710025212113) (lf 3227993)) (node (node (lf 8117288054694580748428) (lf 1103500667370799146) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125908377182403) (lf 891820490707484740) (lf 125908377182403) (lf 125908377182403)) (lf 13282196222757368004680) (lf 139648446742556)) (node (node (lf 303139) (lf 1071947978161569800) (lf 303139) (lf 303139)) (lf 7449731147) (lf 16712130743) (lf 9371972910223507357750))) (node (node (node (lf 9961593105864873607174) (lf 126458065109076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1450033) (lf 7674539170375017906196) (lf 1450033) (lf 1450033)) (lf 122610379350219) (lf 3260711)) (node (node (lf 12416376981) (lf 134702523645972) (lf 12416376981) (lf 12416376981)) (node (lf 140200686117023) (lf 828753601907441700) (lf 140200686117023) (lf 140200686117023)) (lf 15504023779) (lf 3309935)) (node (node (lf 10805829783) (lf 1103496271069052996) (lf 10805829783) (lf 10805829783)) (node (lf 127007486189767) (lf 891817186803892286) (lf 127007486189767) (lf 127007486189767)) (lf 1958119) (lf 8412616112101741101100)) (node (node (lf 100067236438178) (lf 891817184522125320) (lf 100067236438178) (lf 100067236438178)) (lf 12396644407632502259728) (lf 25502253148) (lf 9150539929242110165056)))) (node (node (node (node (lf 9518817198302440767492) (lf 8412670170690432434248) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745468587) (lf 5903624713299868942348) (lf 11745468587) (lf 11745468587)) (lf 14698569875) (lf 3260675)) (node (node (lf 11879456909) (lf 9371981937213971415130) (lf 11879456909) (lf 11879456909)) (node (lf 1396149973036613654) (lf 792716004769005590) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14832853205) (lf 3440955)) (node (node (lf 120407060603027) (lf 1103486372645683226) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557105825) (lf 792724800862027814) (lf 106115557105825) (lf 106115557105825)) (lf 57731273482279) (lf 3408255)) (node (node (lf 15100813471) (lf 792714901499052040) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745221) (lf 972891875701358672) (lf 57730333745221) (lf 57730333745221)) (lf 1704112) (lf 9372062976718496792620))) (node (node (node (lf 4630683653) (lf 119860995244116) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 828747003226963980) (lf 97318390243469) (lf 97318390243469)) (lf 9003002018649834406084) (lf 3326221)) (node (node (lf 14161207443) (lf 134701583253512) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 7969786158045244817434) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1144037465621479630) (lf 3195211)) (node (node (lf 121506840682651) (lf 1103490771363348516) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624729795) (lf 972868785957175334) (lf 13624729795) (lf 13624729795)) (lf 1108012517094375590) (lf 9371810766343270563868)) (node (node (lf 10699552938607316860963) (lf 101166075904008) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 181424653688898) (lf 2040053) (lf 116560447045686))) (node (node (node (lf 1206988891270283277) (lf 125359358771296) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 7449468967) (lf 7969786150348663422988) (lf 7449468967) (lf 7449468967)) (lf 136904298930389) (lf 3162395)) (node (node (lf 954848892909928580) (lf 1103489670241091596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565801250972) (lf 7010510433512864399392) (lf 105565801250972) (lf 105565801250972)) (lf 123709890961617) (lf 3162463)) (node (node (lf 1302559) (lf 1103490772168654896) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 107764488405060) (lf 125908377182341) (lf 125908377182341)) (lf 15235375275) (lf 136349911810076)) (node (node (lf 125905692565667) (lf 891809487940616200) (lf 125905692565667) (lf 125905692565667)) (lf 14027448523) (lf 1144050661371723958) (lf 8412616123096857378880))) (node (node (node (lf 1433759) (lf 9150611997831264501844) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 7010483405318030360596) (lf 11879702701) (lf 11879702701)) (lf 122610245066907) (lf 3195179)) (node (node (lf 14564139159) (lf 134700107366420) (lf 14564139159) (lf 14564139159)) (node (lf 1144019871287656622) (lf 828759099465662500) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1892579) (lf 3252619)) (node (node (lf 12819095707) (lf 1103500669249847366) (lf 12819095707) (lf 12819095707)) (node (lf 126457663258823) (lf 8191291221909447508030) (lf 126457663258823) (lf 126457663258823)) (lf 17114718439) (lf 123156845821996)) (node (node (lf 1035927981531652258) (lf 104460584468488) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1513262256791027728) (lf 16376365244) (lf 136352327729216)))) (node (node (node (node (lf 1335443) (lf 125357748158536) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 6493920523659648335884) (lf 26941055131685) (lf 26941055131685)) (lf 46734814781461) (lf 3514795)) (node (node (lf 14027202705) (lf 9371981940512506298464) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 891795196571336726) (lf 101717107957927) (lf 101717107957927)) (lf 14832803997) (lf 3440961)) (node (node (lf 119857371906203) (lf 1103473178908606496) (lf 119857371906203) (lf 119857371906203)) (node (lf 869299194305052832) (lf 909828290939273254) (lf 869299194305052832) (lf 869299194305052832)) (lf 61029808136231) (lf 1026943867054456839)) (node (node (lf 15100813469) (lf 891795194289242120) (lf 15100813469) (lf 15100813469)) (lf 48933703852041) (lf 203417570787410) (lf 8412580088802280210486))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123788) (lf 7969687071156861091852) (lf 846773498580123788) (lf 846773498580123788)) (lf 9003002018649834291348) (lf 3260687)) (node (node (lf 1220629) (lf 134703462531080) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 999900282681540634) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1144037465621381278) (lf 3244369)) (node (node (lf 88521223348365) (lf 1103503965503078436) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 972870984980430890) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57731273498697) (lf 9150485866255372320796)) (node (node (lf 15235063971) (lf 792724797103849480) (lf 15235063971) (lf 15235063971)) (lf 119860593516738) (lf 8523817079) (lf 123157516910646))) (node (node (node (lf 85771571798148) (lf 126459138850916) (lf 85771571798148) (lf 85771571798148)) (node (lf 12819243183) (lf 891789699013197836) (lf 12819243183) (lf 12819243183)) (lf 16711885013) (lf 3440925)) (node (node (lf 1252030384766599174) (lf 134699570495500) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8523358271) (lf 999900283084193824) (lf 8523358271) (lf 8523358271)) (lf 1013431976714764448) (lf 3391845)) (node (node (lf 6375612447) (lf 134702926594110) (lf 6375612447) (lf 6375612447)) (node (lf 8412670170696942895236) (lf 108864000032838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15168258218) (lf 100067101294636)) (node (node (lf 1026915284114751620) (lf 104465953177608) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13893198023) (lf 206716307161176) (lf 1572928))) (node (node (node (lf 1187857) (lf 126458467762266) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 6494001592850987663380) (lf 11879686289) (lf 11879686289)) (lf 999920078253867162) (lf 3375413)) (node (node (lf 14564139169) (lf 1103478675795738646) (lf 14564139169) (lf 14564139169)) (node (lf 1144019320927797406) (lf 7453340379872779288612) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1859747) (lf 3449251)) (node (node (lf 14966841503) (lf 134704133898320) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 999903577860980798) (lf 48933166964805) (lf 48933166964805)) (lf 17114718383) (lf 116559775957036)) (node (node (lf 3288653833) (lf 107759119400968) (lf 3288653833) (lf 3288653833)) (lf 15101206729) (lf 1720444884563640382) (lf 8486529200181396406336)))) (node (node (node (node (lf 872488965) (lf 8265123239698251857992) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 7305577262904345001996) (lf 59926403915789) (lf 59926403915789)) (lf 12544200349672429731860) (lf 3211529)) (node (node (lf 1812111379) (lf 9372063008604333998182) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 828750302701420570) (lf 101717107859607) (lf 101717107859607)) (lf 12913153249393756454942) (lf 3342661)) (node (node (lf 18143888236565) (lf 1103496268653133856) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 101166210678822) (lf 4765294659) (lf 4765294659)) (lf 131407143526567) (lf 7084369465202851627036)) (node (node (lf 12953329809) (lf 101165404733448) (lf 12953329809) (lf 12953329809)) (lf 119310502125765) (lf 2007219) (lf 8486403093894271664182))) (node (node (node (lf 73735) (lf 1884262) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 7305631306099873546252) (lf 3288719403) (lf 3288719403)) (lf 66526426865737) (lf 3195157)) (node (node (lf 10182981046450943836164) (lf 134705073340424) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 891797395594592282) (lf 16711688377) (lf 16711688377)) (lf 53332690018337) (lf 3424597)) (node (node (lf 121506840682637) (lf 1103500667102363686) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953868501719538221060) (lf 891809490222497840) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 66527500738633) (lf 123155772080156)) (node (node (lf 12013887651) (lf 936839987327189000) (lf 12013887651) (lf 12013887651)) (lf 6376005711) (lf 8523800631) (lf 8412724203990356328502))) (node (node (node (lf 385041) (lf 139653412798566) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 6125012668180596998164) (lf 16040452267) (lf 16040452267)) (lf 1117015867454554312) (lf 3277089)) (node (node (lf 12282224791) (lf 1103472078591655956) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372719) (lf 855771897110446112) (lf 106115691372719) (lf 106115691372719)) (lf 1859683) (lf 3309929)) (node (node (lf 4228112407) (lf 16443179112) (lf 4228112407) (lf 4228112407)) (node (lf 12027628456416746422278) (lf 7969876249829001691198) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 69826438291503) (lf 105564659515436)) (node (node (lf 6912663591) (lf 114361557975048) (lf 6912663591) (lf 6912663591)) (lf 16040714439) (lf 136905708437688) (lf 126456722931776))) (node (node (node (lf 5435957261) (lf 126458870415456) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 855785094202769428) (lf 12282388627) (lf 12282388627)) (lf 1810525) (lf 3506485)) (node (node (lf 118759605059732) (lf 1103500666028621846) (lf 118759605059732) (lf 118759605059732)) (node (lf 175926223028256) (lf 972867686445547556) (lf 175926223028256) (lf 175926223028256)) (lf 13134568226422340206628) (lf 3219847)) (node (node (lf 10625612834976808796176) (lf 693631310173929480) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874311) (lf 891820485338775620) (lf 57729796874311) (lf 57729796874311)) (lf 17114718415) (lf 125355869110316)) (node (node (lf 7046832165) (lf 1071965570347876360) (lf 7046832165) (lf 7046832165)) (lf 1008921229322158224) (lf 140203773386943) (lf 9372062987713613070400))))) (node (node (node (node (node (lf 548869) (lf 126457259802696) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 130849266532360) (lf 1400875) (lf 1400875)) (lf 14295916739) (lf 1148553160883421374)) (node (node (lf 5436088337) (lf 139653278580836) (lf 5436088337) (lf 5436088337)) (node (lf 20669825044) (lf 738672809240461334) (lf 20669825044) (lf 20669825044)) (lf 6510321693) (lf 3522871)) (node (node (lf 10404368998033204142098) (lf 1103472078994309146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115691389089) (lf 7305703377987562766374) (lf 106115691389089) (lf 106115691389089)) (lf 1099004218327990436) (lf 3473789)) (node (node (lf 106113677910173) (lf 693635708220506120) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852101) (lf 936857581124190278) (lf 48933703852101) (lf 48933703852101)) (lf 1949872) (lf 9150611975841031946284))) (node (node (node (lf 2483134469) (lf 9371981927318366765128) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059301) (lf 666609717644263436) (lf 103915460059301) (lf 103915460059301)) (lf 121510599237829) (lf 3195149)) (node (node (lf 14161191059) (lf 134700912082952) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 7010501423015074758682) (lf 100617327796375) (lf 100617327796375)) (lf 140202833862815) (lf 3293511)) (node (node (lf 10477894764999764770828) (lf 134702523777060) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624713411) (lf 8781505954281794551846) (lf 13624713411) (lf 13624713411)) (lf 1108016365720846534) (lf 105563585773596)) (node (node (lf 1335331) (lf 87967909806088) (lf 1335331) (lf 1335331)) (lf 118761216090310) (lf 1859763) (lf 125356540198966))) (node (node (node (lf 9887652997286160605188) (lf 126458467762266) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4228243499) (lf 828753600296828940) (lf 4228243499) (lf 4228243499)) (lf 1549304248486494280) (lf 3277079)) (node (node (lf 14295474325) (lf 1103469879031496716) (lf 14295474325) (lf 14295474325)) (node (lf 12953559213) (lf 738678306798600224) (lf 12953559213) (lf 12953559213)) (lf 123710025179345) (lf 3277145)) (node (node (lf 8117414157133615939732) (lf 134701583761450) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377215173) (lf 909834889216999492) (lf 125908377215173) (lf 125908377215173)) (lf 16040878283) (lf 116558702215196)) (node (node (lf 368677) (lf 891806189405683720) (lf 368677) (lf 368677)) (lf 6375989319) (lf 17114783975) (lf 9371981917422762115126))) (node (node (node (lf 1302673) (lf 136353669906516) (lf 1302673) (lf 1302673)) (node (lf 4362477615) (lf 7969687075554907602964) (lf 4362477615) (lf 4362477615)) (lf 121510733439179) (lf 3309863)) (node (node (lf 14563860629) (lf 1103486372243030036) (lf 14563860629) (lf 14563860629)) (node (lf 140200551833775) (lf 8191102056431446442020) (lf 140200551833775) (lf 140200551833775)) (lf 1876195) (lf 3342703)) (node (node (lf 12819112095) (lf 1103500669115629636) (lf 12819112095) (lf 12819112095)) (node (lf 113263121064130) (lf 8781541996272953114686) (lf 113263121064130) (lf 113263121064130)) (lf 2089199) (lf 8486403088396713525292)) (node (node (lf 126455515504802) (lf 936853181466918920) (lf 126455515504802) (lf 126455515504802)) (lf 1513254010252492816) (lf 2007261) (lf 9371900858127027437632)))) (node (node (node (node (lf 1204357) (lf 8486457146985404858440) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 6051198665889813790732) (lf 11611234467) (lf 11611234467)) (lf 981901281160872082) (lf 3285391)) (node (node (lf 14026940557) (lf 8486529217773582450784) (lf 14026940557) (lf 14026940557)) (node (lf 1396180759832092710) (lf 7305766419586253045782) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 14832853149) (lf 3350935)) (node (node (lf 120407194820755) (lf 1103500666297057306) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288670369) (lf 855785095410728998) (lf 106115288670369) (lf 106115288670369)) (lf 61029942616135) (lf 3441023)) (node (node (lf 123708011454623) (lf 855765297221763080) (lf 123708011454623) (lf 123708011454623)) (lf 48933166948361) (lf 974947) (lf 105565330604086))) (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 7010456379322219577356) (lf 103915728511117) (lf 103915728511117)) (lf 9003002018649834406036) (lf 3162383)) (node (node (lf 12013756563) (lf 16443179016) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 855785094605422618) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1008928926708908190) (lf 3244363)) (node (node (lf 86322065875085) (lf 1103492970386636836) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 999890383721447462) (lf 14161600707) (lf 14161600707)) (lf 1108016365720617126) (lf 109961632350236)) (node (node (lf 11208532131) (lf 882795691481792520) (lf 11208532131) (lf 11208532131)) (lf 1486237360290619458) (lf 2007269) (lf 8412670160794827784246))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 792710507210866700) (lf 7449600047) (lf 7449600047)) (lf 15101272277) (lf 3195163)) (node (node (lf 1237015) (lf 1103492968776024076) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 7674593220167616217120) (lf 1564735) (lf 1564735)) (lf 123709890896033) (lf 3318163)) (node (node (lf 2214846491) (lf 1103500667773452336) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276696404162) (lf 909835988728627270) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15973761226) (lf 9371972895929856196636)) (node (node (lf 125905692565637) (lf 972874282441244680) (lf 125905692565637) (lf 125905692565637)) (lf 14027448519) (lf 2039929) (lf 8486403099391829803072))) (node (node (node (lf 1695903) (lf 9371972926716181774420) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 7305631310497920057364) (lf 12953460911) (lf 12953460911)) (lf 122610245001371) (lf 3244331)) (node (node (lf 12416458901) (lf 1103466581167652886) (lf 12416458901) (lf 12416458901)) (node (lf 1144019871287656606) (lf 7969786163542802956324) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15504007363) (lf 3375481)) (node (node (lf 14966579355) (lf 134703462809670) (lf 14966579355) (lf 14966579355)) (node (lf 126457663250626) (lf 936853183077679166) (lf 126457663250626) (lf 126457663250626)) (lf 16040911055) (lf 125355869110316)) (node (node (lf 3288653861) (lf 891820483057057800) (lf 3288653861) (lf 3288653861)) (lf 123709085573321) (lf 2089087) (lf 139650862661696)))) (node (node (node (node (lf 1597587) (lf 126457259802696) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 828743704692031500) (lf 26941055131661) (lf 26941055131661)) (lf 48933972254741) (lf 3547567)) (node (node (lf 936845490254913676) (lf 9372063005305799114848) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015777091751) (lf 936831192845123606) (lf 105015777091751) (lf 105015777091751)) (lf 1008927827197329564) (lf 3522881)) (node (node (lf 119857237680274) (lf 134702523744288) (lf 119857237680274) (lf 119857237680274)) (node (lf 869299194036617376) (lf 936849888703545382) (lf 869299194036617376) (lf 869299194036617376)) (lf 108203214782563847118798886) (lf 8412490002516081475612)) (node (node (lf 106113677893777) (lf 936831191234035720) (lf 106113677893777) (lf 106113677893777)) (lf 57729796874249) (lf 2023669) (lf 8486367065097252634678))) (node (node (node (lf 11074183301) (lf 1785946) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 6125039685380314759180) (lf 846771849111306380) (lf 846771849111306380)) (lf 1777753) (lf 3293455)) (node (node (lf 5704425491) (lf 134703730999304) (lf 5704425491) (lf 5704425491)) (node (lf 12953526455) (lf 7969849208440028119066) (lf 12953526455) (lf 12953526455)) (lf 1144036915530023070) (lf 3260753)) (node (node (lf 103914654638229) (lf 134701181108260) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 101166881767472) (lf 1613893) (lf 1613893)) (lf 7047274597) (lf 116558702215196)) (node (node (lf 11476983971) (lf 101166210138120) (lf 11476983971) (lf 11476983971)) (lf 1695823) (lf 8121147495) (lf 125356540198966))) (node (node (node (lf 94567664820356) (lf 136354743648356) (lf 94567664820356) (lf 94567664820356)) (node (lf 16040468655) (lf 936825695286984716) (lf 16040468655) (lf 16040468655)) (lf 15101272265) (lf 3178785)) (node (node (lf 1252030385236402182) (lf 1103512759985618956) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 69823350956087) (lf 7674701306558673305632) (lf 69823350956087) (lf 69823350956087)) (lf 1013431976714698912) (lf 3457381)) (node (node (lf 2080595991) (lf 134703329247300) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 1071965575314260038) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7315693613) (lf 7822239236948668891180)) (node (node (lf 125355399856260) (lf 107764488110088) (lf 125355399856260) (lf 125355399856260)) (lf 14966972619) (lf 206716307046488) (lf 119859653066816))) (node (node (node (lf 1140957193) (lf 136354072559706) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 828753600833699860) (lf 12953460881) (lf 12953460881)) (lf 999920078253801626) (lf 3391797)) (node (node (lf 101165808402580) (lf 134702523662358) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581121) (lf 855774096133701668) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 3506553)) (node (node (lf 8191210140627843104918) (lf 134704670769240) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 1071961172301643838) (lf 57729259987013) (lf 57729259987013)) (lf 17114718439) (lf 8412670155297269645356)) (node (node (lf 7046832167) (lf 936857579513495560) (lf 7046832167) (lf 7046832167)) (lf 123709085524113) (lf 1720444884563509310) (lf 9371972915721065496640)))) (node (node (node (node (lf 1409359877) (lf 8486529204579442917448) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292772) (lf 7453151215494289850380) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 12544200348022960848916) (lf 3227913)) (node (node (lf 1812127763) (lf 134699569741832) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 7010483408616565243930) (lf 135802102669479) (lf 135802102669479)) (lf 123710025195727) (lf 3162439)) (node (node (lf 18143888236557) (lf 1103503965234642976) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 1071957877524906022) (lf 5033730115) (lf 5033730115)) (lf 127008828350631) (lf 100066027552796)) (node (node (lf 15100813457) (lf 891797393312530440) (lf 15100813457) (lf 15100813457)) (lf 119311039013063) (lf 2023651) (lf 116560447045686))) (node (node (node (lf 188423) (lf 2031736) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 7674566187574735667212) (lf 3288719399) (lf 3288719399)) (lf 66526963769417) (lf 3227925)) (node (node (lf 10537312403) (lf 16442523656) (lf 10537312403) (lf 10537312403)) (node (lf 136352328261814) (lf 936833391868379162) (lf 136352328261814) (lf 136352328261814)) (lf 53332689952801) (lf 3490133)) (node (node (lf 103914386137229) (lf 134701315325990) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940559313576148996) (lf 972874283515314224) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121032805) (lf 125354795368476)) (node (node (lf 15235113123) (lf 972868784883023880) (lf 15235113123) (lf 15235113123)) (lf 7449747535) (lf 7986798647) (lf 9150593966940080570422))) (node (node (node (lf 647185) (lf 139654620758136) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 828747003763834900) (lf 12819226791) (lf 12819226791)) (lf 1794139) (lf 3326241)) (node (node (lf 100615985488019) (lf 1103473178103300116) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691372703) (lf 891800694129475616) (lf 106115691372703) (lf 106115691372703)) (lf 6913040483) (lf 3162479)) (node (node (lf 6375596055) (lf 1103500668712976446) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 7674737351848366751806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1648386740300070990) (lf 8412580083304722071596)) (node (node (lf 88859811120685952352403462) (lf 122058139484168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040845519) (lf 1121531563521802424) (lf 136352327729216))) (node (node (node (lf 2214731785) (lf 136354475212896) (lf 2214731785) (lf 2214731785)) (node (lf 100067571941522) (lf 7305766418486741418004) (lf 100067571941522) (lf 100067571941522)) (lf 6510321755) (lf 3522869)) (node (node (lf 118759605141654) (lf 1103503964563554326) (lf 118759605141654) (lf 118759605141654)) (node (lf 175926222913568) (lf 999889284209819684) (lf 175926222913568) (lf 175926222913568)) (lf 13134550210374361710628) (lf 3375485)) (node (node (lf 10625756950164884652048) (lf 720652908340805640) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453641) (lf 7969930296323065118788) (lf 44535120453641) (lf 44535120453641)) (lf 140203773452495) (lf 8412724198492798189612)) (node (node (lf 7046733833) (lf 972891874627551240) (lf 7046733833) (lf 7046733833)) (lf 6107603027) (lf 140204243271902) (lf 116561655005256))))) (node (node (node (node (node (lf 286739) (lf 139651399532616) (lf 286739) (lf 286739)) (node (lf 3020251171) (lf 5534689831825006821388) (lf 3020251171) (lf 3020251171)) (lf 14295916691) (lf 3162371)) (node (node (lf 5436219409) (lf 139653412798566) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 828753600967917590) (lf 1499191) (lf 1499191)) (lf 6241820701) (lf 3359035)) (node (node (lf 87421711769747) (lf 1103473178505953306) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691323553) (lf 7969786164642314584102) (lf 106115691323553) (lf 106115691323553)) (lf 134155788124324) (lf 3359103)) (node (node (lf 123705863954589) (lf 720657306387382280) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874309) (lf 972886378143219782) (lf 57729796874309) (lf 57729796874309)) (lf 15973613744) (lf 9371972904725949218860))) (node (node (node (lf 4630618117) (lf 9372062992111659581512) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 8781316788803793485836) (lf 95119232770189) (lf 95119232770189)) (lf 119311307415701) (lf 3244301)) (node (node (lf 10403111059) (lf 134701180551176) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 828753601236353050) (lf 135802505322647) (lf 135802505322647)) (lf 140202699612367) (lf 3342663)) (node (node (lf 88521223397525) (lf 1103486373316771876) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 891803992664358950) (lf 14161584323) (lf 14161584323)) (lf 1108016365720846502) (lf 105563585773596)) (node (node (lf 2885984291) (lf 747687700647411720) (lf 2885984291) (lf 2885984291)) (lf 118761216090308) (lf 1728691) (lf 126456051843126))) (node (node (node (lf 1206980094371930116) (lf 136354072559706) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7449468971) (lf 747674510937079820) (lf 7449468971) (lf 7449468971)) (lf 1549304248956297288) (lf 3293463)) (node (node (lf 14295408773) (lf 1103472078054785036) (lf 14295408773) (lf 14295408773)) (node (lf 12953559197) (lf 6494001599448057430048) (lf 12953559197) (lf 12953559197)) (lf 123710025179297) (lf 3342681)) (node (node (lf 8117414157133615939724) (lf 134702523875376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111478853765) (lf 936856486981271620) (lf 117111478853765) (lf 117111478853765)) (lf 16040878251) (lf 123155772080156)) (node (node (lf 827429) (lf 101166881308680) (lf 827429) (lf 827429)) (lf 7449731143) (lf 17114783927) (lf 9372062982216054931510))) (node (node (node (lf 1433745) (lf 139652204838996) (lf 1433745) (lf 1433745)) (node (lf 4362477613) (lf 6125039689778361270292) (lf 4362477613) (lf 4362477613)) (lf 121510733373595) (lf 3408169)) (node (node (lf 12416458903) (lf 1103489670777962516) (lf 12416458903) (lf 12416458903)) (node (lf 140200551833759) (lf 747687705076613156) (lf 140200551833759) (lf 140200551833759)) (lf 15369789635) (lf 3482023)) (node (node (lf 14966595743) (lf 134703328591940) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177416278210) (lf 7969903271426765963326) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1958095) (lf 116559775957036)) (node (node (lf 126456052375714) (lf 972881979022753800) (lf 126456052375714) (lf 126456052375714)) (lf 1513262256791076880) (lf 2007229) (lf 125357211287616)))) (node (node (node (node (lf 1335429) (lf 9150539933640156676168) (lf 1335429) (lf 1335429)) (node (lf 95669055742114) (lf 6124985642184786214924) (lf 95669055742114) (lf 95669055742114)) (lf 1744981) (lf 3318163)) (node (node (lf 11879587985) (lf 9371972933313251541088) (lf 11879587985) (lf 11879587985)) (node (lf 1396180759832092694) (lf 8191210135125922136086) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 15101305045) (lf 3375425)) (node (node (lf 86871888846994) (lf 134700510019610) (lf 86871888846994) (lf 86871888846994)) (node (lf 869299194305118384) (lf 882806693175001126) (lf 869299194305118384) (lf 869299194305118384)) (lf 61029942616103) (lf 3539327)) (node (node (lf 10805813393) (lf 81370839941128) (lf 10805813393) (lf 10805813393)) (lf 57729259970569) (lf 974931) (lf 105565330604086))) (node (node (node (lf 10000375941) (lf 125358553464916) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123812) (lf 7305604284502109274124) (lf 846773498580123812) (lf 846773498580123812)) (lf 9002984002601856041108) (lf 3211535)) (node (node (lf 14161240211) (lf 134702925594632) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 882806692369694746) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1144037465621479582) (lf 3178833)) (node (node (lf 103914386186389) (lf 1103496268921569316) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161633475) (lf 7969786166841337839658) (lf 14161633475) (lf 14161633475)) (lf 9076870067985174806694) (lf 8265042150715703230492)) (node (node (lf 11476967587) (lf 999889283538255880) (lf 11476967587) (lf 11476967587)) (lf 14698537163) (lf 2007253) (lf 9150539923744552026166))) (node (node (node (lf 95118293049477) (lf 136354475212896) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 855785093665898508) (lf 11879702699) (lf 11879702699)) (lf 136903762026697) (lf 3244315)) (node (node (lf 10256632915856606773254) (lf 1103496267310956556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592311) (lf 747685506053357600) (lf 4362592311) (lf 4362592311)) (lf 123709622460577) (lf 3440993)) (node (node (lf 2214846487) (lf 1103503966308384816) (lf 2214846487) (lf 2214846487)) (node (lf 954873085387358340) (lf 936857586492899398) (lf 954873085387358340) (lf 954873085387358340)) (lf 15973761194) (lf 9371981903129110954012)) (node (node (lf 94569074278532) (lf 999895880608120840) (lf 94569074278532) (lf 94569074278532)) (lf 14966989007) (lf 1693419988264484952) (lf 9371846814931498893376))) (node (node (node (lf 1695919) (lf 9372062998708729348180) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 7674566191972782178324) (lf 106114751766673) (lf 106114751766673)) (lf 120410684874907) (lf 3326251)) (node (node (lf 14563942549) (lf 1103472078725873686) (lf 14563942549) (lf 14563942549)) (node (lf 1144019871287591070) (lf 792723701350400036) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 15504007331) (lf 3408249)) (node (node (lf 12819095703) (lf 1103500669920936016) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 8191327250706466537534) (lf 1646665) (lf 1646665)) (lf 16040911023) (lf 136350985551916)) (node (node (lf 2617548809) (lf 936856480001851400) (lf 2617548809) (lf 2617548809)) (lf 14027448521) (lf 69826438225983) (lf 8412724209487914467392)))) (node (node (node (node (lf 1597603) (lf 136352864600136) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 7010429357724455305228) (lf 24741897609229) (lf 24741897609229)) (lf 51132995510293) (lf 3383707)) (node (node (lf 1204243) (lf 9150621013826612281444) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 6051252716781923729434) (lf 105015777091735) (lf 105015777091735)) (lf 1826911) (lf 3547567)) (node (node (lf 119857371898002) (lf 1103486373048336416) (lf 119857371898002) (lf 119857371898002)) (node (lf 869298094524989600) (lf 972878685722574886) (lf 869298094524989600) (lf 869298094524989600)) (lf 108203214755541699262988326) (lf 8486276978811053899804)) (node (node (lf 123705863938193) (lf 82470351585288) (lf 123705863938193) (lf 123705863938193)) (lf 57730333745161) (lf 2007267) (lf 9150449851752004452406))) (node (node (node (lf 13221666949) (lf 1835104) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580074636) (lf 828750301761896460) (lf 846773498580074636) (lf 846773498580074636)) (lf 53332287332425) (lf 3326223)) (node (node (lf 5704491029) (lf 134704133701640) (lf 5704491029) (lf 5704491029)) (node (lf 136902151184567) (lf 8191210137324945391642) (lf 136902151184567) (lf 136902151184567)) (lf 1843297) (lf 3342673)) (node (node (lf 121506840682645) (lf 1103512761596231716) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042054213) (lf 7969849220534656024624) (lf 55531042054213) (lf 55531042054213)) (lf 8121032807) (lf 1277980)) (node (node (lf 12013854883) (lf 855775192826560520) (lf 12013854883) (lf 12013854883)) (lf 5436465227) (lf 8121147447) (lf 126456051843126))) (node (node (node (lf 94568470151309) (lf 139653278580836) (lf 94568470151309) (lf 94568470151309)) (node (lf 11745452199) (lf 972854492306014220) (lf 11745452199) (lf 11745452199)) (lf 16711950553) (lf 3211553)) (node (node (lf 10671546515) (lf 1103466581033435156) (lf 10671546515) (lf 10671546515)) (node (lf 4228309039) (lf 7969849211738563002400) (lf 4228309039) (lf 4228309039)) (lf 1013431976446263456) (lf 3408231)) (node (node (lf 4228112411) (lf 134704134553680) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276696404100) (lf 114361558171728) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1957999) (lf 8412535047308448284716)) (node (node (lf 1026915284114751620) (lf 108863999754248) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16040714443) (lf 136905775325369) (lf 123158187999296))) (node (node (node (lf 2214731789) (lf 139652607492186) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 747678908983590932) (lf 864788446912544912) (lf 864788446912544912)) (lf 990912328639266970) (lf 3424565)) (node (node (lf 118757994446996) (lf 1103486372377247766) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738356162593) (lf 891802893152731172) (lf 35738356162593) (lf 35738356162593)) (lf 57731139018789) (lf 3539321)) (node (node (lf 1318945) (lf 134705073422430) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 7674737355146901635140) (lf 40136939708425) (lf 40136939708425)) (lf 16040911055) (lf 8486457131592242069548)) (node (node (lf 7046750217) (lf 972886377069330440) (lf 7046750217) (lf 7046750217)) (lf 14027399313) (lf 1720444884026638398) (lf 9150620994035402981440)))) (node (node (node (node (lf 2483101701) (lf 9150611991234194735176) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 7674512144379207122956) (lf 97318390292645) (lf 97318390292645)) (lf 12544200349672429617172) (lf 3260681)) (node (node (lf 10134659219) (lf 134700106678280) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 7305631313796454940698) (lf 135802102669463) (lf 135802102669463)) (lf 140202833862875) (lf 3211591)) (node (node (lf 15944730714125) (lf 134700912672800) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 7305766428382346068006) (lf 5033746499) (lf 5033746499)) (lf 135805726941383) (lf 100066027552796)) (node (node (lf 15101075617) (lf 84669374873608) (lf 15101075617) (lf 15101075617)) (lf 119311039013061) (lf 2023635) (lf 1490998))) (node (node (node (lf 319495) (lf 2080894) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 7969714092754625363980) (lf 4228259887) (lf 4228259887)) (lf 12691900407449987481672) (lf 3162391)) (node (node (lf 14295408787) (lf 134706147213320) (lf 14295408787) (lf 14295408787)) (node (lf 4228210715) (lf 972862188887408666) (lf 4228210715) (lf 4228210715)) (lf 53332287299617) (lf 3539285)) (node (node (lf 121506572181645) (lf 1103489672254357546) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853827) (lf 999895881279586352) (lf 117111478853827) (lf 117111478853827)) (lf 7047258185) (lf 126454307012636)) (node (node (lf 8338730055520019054755) (lf 999890383049900040) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5302214727) (lf 17114800375) (lf 9371954895824997842998))) (node (node (node (lf 647199) (lf 123159530176596) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 7010456383720266088468) (lf 16040452263) (lf 16040452263)) (lf 52232909840411) (lf 3359011)) (node (node (lf 100066162565266) (lf 1103475377126588436) (lf 100066162565266) (lf 100066162565266)) (node (lf 140200686117047) (lf 936836690403262496) (lf 140200686117047) (lf 140200686117047)) (lf 6913024067) (lf 3244399)) (node (node (lf 6375858207) (lf 134702925938750) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106405347334) (lf 7969885257028256448574) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1648378493358686254) (lf 8486367059599694495788)) (node (node (lf 127005875298467) (lf 12348882952) (lf 127005875298467) (lf 127005875298467)) (lf 1712209) (lf 136905573990584) (lf 139650862661696))) (node (node (node (lf 3288473609) (lf 139653010145376) (lf 3288473609) (lf 3288473609)) (node (lf 2523172) (lf 7010456384819777716246) (lf 2523172) (lf 2523172)) (lf 6241869909) (lf 3359031)) (node (node (lf 118759605141652) (lf 134700241584150) (lf 118759605141652) (lf 118759605141652)) (node (lf 106115691421881) (lf 828755801064947750) (lf 106115691421881) (lf 106115691421881)) (lf 125909316706469) (lf 3391869)) (node (node (lf 87046201075363972919820304) (lf 747674506507681800) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333745223) (lf 936856481612562500) (lf 57730333745223) (lf 57730333745223)) (lf 140203773452463) (lf 8486511174787770613804)) (node (node (lf 7046832137) (lf 114356189265928) (lf 7046832137) (lf 7046832137)) (lf 5704933443) (lf 140204243271870) (lf 1638472))))))
set_option maxRecDepth 524288 in
private def p23138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16dc61c46f3806e2eba375c08119211ba61dd8c6a8dcf0924647436187820d82372c5ab17751b8e0a78cb68dc3053c63f46dd8772322236dc3931789010e01d804286bb01041ae435b80820d6a1afc04106bd077601f81dc81a300f406840d3807a034a06ac03d01a9033e01e80ce8d071bcc34145e38e02178a361c6eb0d8518f6375863c8da31be463a46078df2181a354c6f90db91a5e37c86a88d2b1a5c34a467d8d2e19f235ec6d10d791b5637386d48b271c242c941ab8e1206aa346c68d0dc91b1e34686c68d6f1a3435b469b8d1a1a6a366c6cd0dc51b1636686da8d331b84362465b8dc2196a304c6fb0c11197e37d86988bc71bfc2f1460b8e0a178a2c9c6e90b2506ae32f81aa8017182c00546098c12002a303c6070015305e04e803d182d331e2e085d88a0716b4281442d8b5e10b2283c5ad0a0d14162d68504886716bc219442f8b5e10ba215c5af085510c62d784308bb716ac2ed45dd8b561772662c5c117c12efe1958bbe998709843354cc189e20062338c6e70ce1050e162822e8283050c2f4814098bb055c01f828918b92ed62648bb4997f02240294cbd8d5e0f9a65dc167096532e62b286028c971be43254cb78132033a65ac01506a932ce0b68642996312fc1f14caf81420062656c16300e132ae00b8354995306b40ea4ca781b202c2652c06500d212d2319c3cf0b0d018e31980629947024c1e680708c87024c1e780708c6300ec031803b0c621bac3218c79019d328617b817a993f01c4045808f0291327634e861898ab31540c04c9b863e0eb264cc0931929325e35783e88d571bec3554c95849e01c260fc27300e11a860318c1f01a118b6031862d0c621be437586190d42010c002835a992709440384c9187120f8a647c157191d320e01d8c82991f0274646c2890c19322e00d80488c6b018c31a86cd0dc61582643c3b700760c7c6434c898076321e1be835c990b023411b4c83800a010a640c39d07f518de31b806298ff00ec0684c7d85ea09da63dc2cf02f531e614381e298ef18743594c758c5a018a639c4b707d131c61918427069d31be138831298db00ec010838f008531ae25e83e898d317bc2b04c67835e08ca353c68d0d4d31960d781ce98c709542c14c1b835a306a630c03b00ea01140218c5f8c3a189a62ec09d019d316e12982ee98b30b4c17c46898e021a2262bc03b00fa053c0bd80cf18ab308432c462b8d6e1a343154c53879a31461918364989f022c11582769857022c1158c2a989b1bc43494c4b84a2078a624c5d1188f178c37787010dfd19a63738668981f018c60780428c27184c35e4c4584a23022621c5b30ba11b2638086c8988316dc2e8828d03ea0be2378c6f30de130fe31a80628d730fcc26c46878e021ae230bc2f90c2e1a1a61ec16b05e52e6e2988b9a98770b6416147078e121c1c2fa463b8c761bec30d4c3985861a1c38486ed0ba119ae1e880708c5f0824031862f0cd519863758660986f196430ec6eb0c39183601e860c986b09fc5f782c298671c243434c3180da0bca617c27f185b300c2e846258df618925cfc5930bc62e7c3744c2b80620142614c63100c5309e37586a086c30c7c1b04c25879601c2611cc1f00c51836306806298431bac3214c1f8c861bac318460d8c1a18ca31fc6f90c7d30760318c0f981e186260dc25d052a078a60cc1c710f1191634e86548c1b183432280ce982f0554067464d8df6193234ec6f90d3918be37d862e982b0c1c1774c1380ca09da331c6450dc2198a332c63f0df21862307c6570df618ea0ecc60f0cc907460e8800f03b130460538116981f1be43164c0d80ca019c1794c0b84ba30260d681e2980f0c8c1b44c0580222e6600b81ce8dfb1bf42f142ed8b662e62175c2ed00d60baa342c56b0bfd185630a868497df2fbc34346f5836e06e42d445d98b56113c2ec46138c261bd22fac5b30be92f965f2868698071bbc33ac7010ce9300613182f897ff02440d14bfd80de12ca5fdc1b30031185e30b868e97f306bc01881d297ef16ec2fa4bf58d1e19fe384867e97e711645f0467782f20bea308c67705f618443494bf18e0e2fbe384867297db0a04381c5e30e0619da5f5c3df0b052fa60ed828c8d771bcc35d4be78b7e17fa5f2c7090dd92f8e047827697c316ac2ec428f8c221a0c14746538ca62f7e379867697bb09d4136807097b70b1c2f546cf84b2083a260c4c10de21bcc36745018b5a14025ecc5bb05aa0a325ebc00d002a0d3a5eac1af044a083a5e9c3d917652eae1958baa97a320c45e7c53d105d2f365e689fd06f627da5e6cbc513fe0dfc4fa4bcb80ca01a42564bc987b205c42564bc7858a17aa5e2c39106f227e2000c005000600041dc837906b603445e1c6a317831b8432247038de61c0a0d9c1b1036616a25dfc3d306c92ef62df84aa977717642e0836c9773160c2c58255176f0f740384bb5879e2ece0b384ac97630edc1f34baf802a032a365c6f90d95177e2d585de975b01ac0d14bab87a60eca5d4c4cd0bd52e9e26185ea974b0c945d144af879a0e641918366895712bc03684aa97470f2c1d94ba1859217aa5cfc7090df92e760da820e9737174427d86ef0da71c0436943ed87da0fd40384b998ba22e5e2f986ed172b1c243834b938b6e174a5c8c405080e00625c7c2cf05812e360da825703d5) (ReplayFast.packedGroup 6 0x2d1e271850293a327444e0452d8cea0a12294c52d0b3a14a254fc377168d28ee11481ce945f28bc54f811f147528be090811b145d36ee2d685ea933316cc2f845f585a617d24c3c1551b7526160e3827e92fb376c2ea497b92f6261c4bc811d130925ee4bd897d023e26624bdc121023625ea671cce30175386e5a189d6867b0084021833d0cbe186a18bc2c504e20c5a5a1c37d07122d0a15bc5c3056e176a69ec31b1a79386636a827e9c2f197c19d4e158b7e2f82709c2d517ee384617c8e0f8d2a1c3a4e8c1ed13a126a62f58493069d268e0fa89a8934326840fa89a2958f07dc0ff8ac694f312342f5498b94f2262c0fb8a7295d707cc0f78aea9c1b138c2954a398bce28e2641c61f0d460df4641835a8a9715242a585249c170c6c1b9835a9c13124c2154ad187b60d9a567cad103e62b3a703c4eb0a49381619283b29c07171c2ff446b88d6045a700c03d02ba30fa6ffc325006e00626fec46d175537ee12181dc9bf300dc1a88355084e0e926fbc0ab01bd37d60968d7a8cdf0824337868d0abd37566ea855e9be7065c2ea44f98dde1b4c27c4c7f8ad617142fe458f874631fc1d3441b8b1e106a6f8c49109a937be2e382df0c0137b60b28d969bd716cc2e74d0f9a1e05126bbc4e519ca35dc2a64de989c614026b8c5030a0200e46b84de789ca082c2a7434186820d2400c4cb5801a32d26f2c2d505f5378e2268d6c9bc326d4587837716212f7e5ef827e8bbb114c2ee46858b8a1a126efc5c10bb537762ab85f294d3158c2c24a5d94d2297408e8a149bb71bbc6ecc6750501375e33e86f70ba51b5636a86789bab1b3461f4dd38e0609fa6e8c6ef155b19d413f441b88362a761408a6b8cfa1afa51ccd430469182e30586d509f128b65168aad14d6047c51c428f851e1c32516ca2d1539322e30a86f698bf006c0218c5f191528c6090811b1461297e2b28586945b297c0908a2c955b046c08e8a16947f047c51f4a7b955a293c08f8a7a9b9f095c0da81e49b9b31b46e5c665019d37261288dc29b8f06ec0de85a89b8b08ec61f4dc3835a07926e0cc390592014a6dfc08f061a09da6dec51306bd36ee04e86a09b730f043684db783fe2c6a6dac079010625f26d9c16b021d36c62dc85f29b5f023c6d6c16500e136ae0478da982ce01c26d3c3db06d53696127821f1b4706bc10747078e0e1bb269dcd3b06b5368636386209b3f02440448a1e9b3b006c0234d9b88be0eb26ccc25304ed31de63b83e4996f00ac65b4d9784b201c26cacba5143918ee1c684150c76010a6c9c099013a282231dc63b01751a8601e86a09b2300e400c4d8f8b9216a26c6c3c70a1a0d726c5c169014e037a6bac3d31ae9308e0a78c2301a936260b5825905d1361e04580549b0b2f7c3494d8388ae177a35dc6bb0e19360624785ea9aff123c2154d7d8b86176a6bdc0a1021d35e6201842a9aef096c5ea4d7586560d9a1abc5ab17410d361a6801106ad35ce01c83569ae30c941a74d6f8cfa09fa6b6c48b080610b26b5c403086135a604784d102ce2ee2193c5a30a06140401c8327069d359e272854c9acb0d142804d638b66174a6b0c25905dd357e06484309abb13a427380189ab7100c2384c1f84d6307a0c3c5730ae201c40c383f909a935662b98070832f313417d4187832e061c0384d57818a10b26aac4e50a05354e13885869aa30b346a7c5650bfd353662385d29a970f3c1fc8070987b096461e4d49811201c2676c00d039d2f0e191839b06c92ade0bd8ced00892a3e0198052950300d40ea4a7f94fe05545474a7f950229fc0ae8ab69503056c0ab815f15012a3e0ac8157151d0d8601e83611786033a6a3c023007a01dc6a286e30c7e188a6a2c1210089350e2d681d49a8313ac2a64d3f8922052269ec02106ee0d7469dcc9d008534e600680529a6f05a4053810e9a6b115426b4d338b5206cc00c84e703ad34c60ad8289019d34be0508161024e043a696c07b004e0122089c10f022602bc2384d2b80660152660c4f3198134a622e84ac8a3f0f3c25945198a32147c2d44d27892617aa692c5c70bf90c2e18585ea9a470f341b34d21873a0daa68fc253011e0c1c13b446187fa118268ec3bb0da1346e0b780709a330c242f54d1780360e246824d158726344e0218d118c421adc1f44d0f805e0152686c57b0bf9342e18182e89a1313942804d078aca1542682ccdb0085340e1238c289a0301bc1fd4cff82e60ba267ec02f00a533e6045803119f133ee12981730c8533e61158054976f05cc5db4cf786360d6a67ac56700e133ce04f80de99e300e41a74cc382de330a677c17d008e33b6312865699d72eec1a94ce9854e0a8c2d44bb784c22eda673c3d906d53396272855299c718f43134ce18646337e1ec836499bb192c0824cdb8c3618940234c71806e31c266cc3cd06c9335e13f86750d220be266ac4bf02f9334e5e0800a99a30f341fd4ccf827a17aa666c08d027e014a665c323069d332600b8350997f16ac2f54cb7882a02ea648c1190195323e191836c991300c40294c7f879a0db263ac13300a531ae1f9858a98d302340294c39811a01525e2c32306a504e609c813b0bd52eee19483270b512ebe0ac86d08e13199460b4705877a0f92380c28d0cfe19ca37fc09107f50ac60178133197d0aa615485a105611bee1e48c688df3)) (q (ReplayFast.packedGroup 6 0x76c5ec46118c2209fa7a2c7bf0fe2224c16781db16453a6621c8e989123076c4484f43881611ca771c5d118863b8a66bc2cf19ad3d060fa81ff13693cfe24885ea9cff39fc4cc4f3d88b603da3b9c491178d1d863b9843b0ec13cee6c580f69e73072477a4f378b3e10aa178c06700ca0bc23d0c47f0f413cd612982f09e670b5417c4f3188aa1ae2797c4571c29061e24881870bf9394e1fe88649c33120c41744fb9c3213ea276c4ed1ca5197635b865c9d0b16cc742421d84c60872315c62b07c53cb62b58c7f0b0a3cae67d85829e531a5c3114f2782020512792ce7317e32fc413f4f23818a114c2164f21831e025228ac1db0a293c7e1ea84ac9e3b140401c81ce9e37116470a4b97972e174a78cc06d07f53c5e2e285fe9e2b2e546ee4f1388b23bc2788c3410a013c3e2818f0d8a0200e45cccb99069d2b6656c84769dab01a4259484190823b52785c10102813c2626085d29e0f003c00b834e9b1f16b42718d8e901b14dc2a0880c902f16dc146481184ce0be2404c811102e2024432481190be204443e4b6b8b6616dc2da87c495b30f542594ad595aa2dac25f8ad895ab12ec25c8ad495af2b5c5b484bd16dd02ee05d860f02f9206621e88189e0b124c062845108653b460628ed09e07167c2108be09c2338442f94f018a56149c77fc3db06c93bf675582d51c213bee0e08c2e9df306cc0e74ef7838a09fa77acdd118853bce2298ef18576177a776c5551dd93bbe24c88709ddb07246e944ef8b9213bc2d44eeb893221f2734c4931cd13ba63eb847d0fa921de2d988769dcf122c201842b1ada0c9401b83509dcb16cc771c5b510b53b865df85289dbf11442164edd9096121439e4edb82f2379276cc48b080600e401a84309dab3b544154ed785aa335a76ac47d10593b4e21c88368d4b1b343524ed18322052221bc437066e1062767c1931be1210623f848310813b362ca85970a492e6e26e85b517353b2e2de859298c7318c2c54d7d857235f2408c43b10213b266e88b929d8f16fc2fe4eb18b6a3ac2762c3df0aae161a761cb470a5216245c18c448663005c00883309d83024c13b4ebf87e6160a75ec59908e538fe1eb807086630cc41928e3e9d7710e405b8dd69d733ae439a848510593ae624184870e753ade13185849d6b098c1174dd78836375a405c0b70836202a759c1c104fd3a1e1e58e869d6314c42e84eaf8872212a405c80b0ba532be215842d064a32ba740c2cf1d013ab60b582ee9d5716ec16a85f29d53060c0384ea7983e161a5f7cbef05813a961698c4317ca0b02601c2811806310a751c5c50a5d3a8619883250a013a7e0de81af0a0539fe73f870c9d3b2fc42f94e9b82d2029c0884e999ba2175274bc6ef0ba93a562718e938b821492748c67304fd202621e8808901714b437746db90161b6a747c4991c413a3601c81d49d1700440ea4e898b2a17aa743c3d70b0d389671280fc9d0b1c1c2e94e8382f210e4740c197172539fe3788c429cfb058403845e38bc61bbc6214c23807a308a61ac2d31869194e32982849cf702dc535c41f14d60a123e4c4370f9139e605080ca902f10dc21c88169cef05840d14e5f923e25dc25e89729cb316cc6a64c47988e1752677c0811cb113e629884f8990701dc6774acf8102320a563cac7159d38c603e817c86c305741b04049811e397a012c0250091389e01f8e309c3b0e0c70e4b799c4e2de26dec3c71b79398603d80469b5f094c6d74d458046351268bc07b1a2d1ba604286e899370efc64d4c61803631820dbc1b71cc139461db8e509c9f05b47274e7582da3902028c08b00a138be0118e2e9b6b01fc6da4e7385aa2fda6e0c08d1b811b8e01e86e288d705b42354bd584b22f52666c02f19992e7612b8b9c9ce30f74737c25b00e139b61ec8bc29cd7100c734c0c50861399e22484d085bf0b7c7014e6584a207a2731c013001a0752730c29303cd397e18681a29cbb06b40f34e5b8cca010a712ccf301fd37ee046805689630f740b985fb09612a8e0d48dfa947f00d4065473988fe121c39c4a33946628fc5514bcd891e10b25c1c5c909c61492405cb8317991b6e5c189ff0db62802398c80b016e1cc25c1ce25170511ae057846a9cb30e4c6584e578bd2083411a41d3835e074a72ac40308e5394e27780189ca30c741d64d2585de34941744e4f87aa11b42584715838a071c38a4e4d89222e82725c1ad03d5392612881e480a3088c019805089f316d426e84f90ba1391e23f83fd083133be0118cee87cf05f41f3865c9c8b158c2944e43844209da720c46d022138fe0e785049c7b16bc2d5845a956f01dc55b4e2d8ac20c0c7164a338242046c5194e3b8b3e2f8271cc59f0b4e0aca71bc15d01a138d60f98b2696f705740674b7796ee0e241c78b8496ef2ddc1ca8b7a9c670e3c4b04e2f824238ba718c1a90c1138be03b80469c5b17b41784cef824233ba70ec37b1c39012610c804887cf1adc1f346138c261752715cddb0ba138a61bf838b13d92de67148b79072e2dea714c38d071e2e1a4b5ce2712d60e344b04e2786ee0e0c1c08b8096572cac0f98b3c9c4b0e041c1837d1715388e0f78af69c431c1c6214e1f93f20dcc4f94cbd8da232f26ebcdd705012e0e5c18393072a2e1a5c1cb83072e2e12334c6ef0d0e107a101c6790cd2080a70ec37513dd) (q (ReplayFast.packedGroup 6 0x83c0de854c9c6312ec0a98e309f4f029c73a463b803a18ea7d2c31b06e6105419d4fa3898a26a27d0c08d0796014c00883b29f3f13942a74f9d8aca16127cdc5650a9d3e662458e549f2f123465f4e5b80fa1b8c00e8e5a9f2b04640874d578926355a76fc493018a3b7a7c9c48d17b53e4603e817b186e010a7c7c10118753e362288b169f170b1c0874f89800603427c3ceab1ea22f62791c2710b0935e6291884080f3124c791402580f200926a2c0771a89042e246810a9a77122c6bc46fb849a1bea567c3890042010a370cacf06fa2f043708009000634ea134c26f04d201c26f5c4891bd53e162e2857f0bfd3e0e1fc8f6c9e5b3cb43424f81812219aa7bfc1a11ed93df62268bcc832f065c2e84d598ae235627bdc4a31a193de612a8daa9edb0b8c17080709bd7127c26a47078e0e37aa785c54f173a14ba4fbcb7913e227dc5004e9d8ade1622273c59f0b4202c21a1c4e706861402735c64d0c35378e29085a89a7f0b1c0cc8d3e9a67125c2694c3582e60bba203c3cb07f50cc62018407022d012e025849306611fee27481cb0a051f1e0b0811686630cc41648dba81871f1c3fd404b86620b246dd8d0901861234198804b06620d3c0e68d5480970c940258d66949703140c9844d09a60504235842c90230b4c74e827e86630cc45258f0c8663204461a8331086a03146b64c3590120cc25f7c44d09a5292e40880c51bc520462728f690a0517de0e288108a0b05dc78543319e1a13941988a4b0a090cc62fb8f0d06960cc442e840309ca16b428181c119da12bc69985b115d337442e9433186623c323b7c5630a9d1d6e10982c08bef13947868f6d15d21d6c78680c31eda1f74272833108061dbc0e282d317de30d413f8205020219cc2a78473172a155c24b85f686630d2c1984a4b9eda292a198c3311aa91d6e0618f6d1e1a1d6c597cd6315db1bbc33a8ef68eb713943ad8ae98a0a292e7358f688eb713941a5875b0a0631942a7855705a61fda524c205058129061698810909f20c4241884e8f9f1f3c428421984322cbc525821715d90866520821304322922520ca41042a2ba27bbc2d305853d0e24187d08217042c7a14f1d80de3c727bac24f04aa153a7b9c4e5168e158c7b8cda50a9d3dbe127820e9edb124c7864f1980ca3c62729c4e51ca6140a7b5c06b18253c367868d54866331941984f69866231947b3c4e51ec93c760348276818716b41638f3f058e16b469380c29cc3009c73040c3858e16b406185ea895f16940d88f1c8187064425780c3058e09c4119831304b20c5c15a82f300ca209a786c4e51e193cf60b581168187355479e80c3039e005c274834f0a013cf62468d55095e0504676811702d23cf2676c01319d93d9601c85009ec70c9400c4f61864a3a1c1d94f5f81320342198c4e50a9e154c2b3833107653bae13882369b0f0b1c6dd4b97865e0eca52bc4e514ad21d6775887485570aac07582b2895f2e5c2578d870062073c27485009ebb0acc15e4b2b965628027adc107028a058c05847c7859e1f1a7a4c2d305f520464088f459b0a09fa790c4e51ca7359c2a981af16792c865908b3703e6279a5cbc5ad05923cfc02684af172e141a4fbc37513ed361e25785069adf394c43a4109821211ca5cbc22b104d2e2606d817494d717244e785a88f2f0b4c3cb46bb8d76107a437ca6b10dd2bae00e80428f931f244d58aeb15c51f8e16987e2970f0abc05585a8895f00cc2578d87170d275e1bd839513ad2e1e2578b350b152cf62a98569041d2ce622684d8939f09e44e74b35806630e2584c17101f9271e1608be50ba91f263e489c694af3d242a749cf84f600624d4c3cf07f512be257822b009a0b242d68f3f104f209c2c5489b967227ac0f98b229117222c58481ff137d222e0fa81f7139d210612f81e4904f0fec1e885848fef16cc5cb47e58be217dc2dc82d30fed1e5e16c8796895f00cc25747cf890620ca3e4c1f903da26d2334c10903060512257c2c90b5a140c27389a88097159c7a4820d0416139402585031b4a089c2808341095e01c41fb8f20895f041c05e81830281012e2d682c91e7e159c2b18f490a92083410582050aae046427282110cd232fc6aa8493038236941138501064e162c0f28bd7095e0fec03280911ac2045c0a080b31afa09f42d485b100961f9441387f90a721f3a025c5b1040a20342eb804b0f921f963f2878f050a19cc5ca82d90be51f963f2852d0e151f9616985f28f933d1441387c90fc9209e142867318662e3c3d4480d93be2cd40f98b1a8cd316b41648d270cd11afe2498b9100320304216404b970e2e2418f804a8cd316b41648f3f0ace158c7a4854909ca08442808503044e116c404884100720d3c19183191b4a07045eb8335040a046402586bf0b160fec0328091022e0504059866917de1f72334c5b30cd11afe35f88270a72226a35fc80d0d7e391c29b888a8d7f35bc35f404b94ae2cf45c3804b171119a62e9866910193d6606d80f69eaf060c0ba4f558b4e0aaa4e3cb0115d6271a7a9c27d177518b6020862c9ea31a0c3864f4f892232fa754c0a3014a16a20c7c18f1d513d067a08b0103ee271a7a6c16d0965012e1df807907563ca40254f4b9402318452b4bef84fe0b4c5f74f49859213942d6855307ae14041928a7907652fc65f88eaa9e8f) (ReplayFast.packedGroup 6 0x162c2c1856319ce1b6c2b3899d17ce0194549c2731525271665289c5096526762c1856319ce0f8470e899d16fe0ddc4ff499d86fa0dc44f943e1933a160c2b3858b0db627e45bb8be707c2307c549ca3b13ea00e46aa834c9477112c25949f5869a2e646aa43e1933a2e144fc8b770db6160c2b18c630b1605c40b9816702da2a4c55d8b5308422c9c1f081ef00722bda210c5ab036e10847f743e18102052c5b18add013a092414489f518ba18345298c2107c204747fc49f580ca27b46278e2293db31bc02a499d97ce1b6c51d89f5070e27b44ce8457095526764ce89c58b06159c2c5844b0942307c4e28545205126765f3858b0b06318c2b39019197e3d344ce49c59ca60d324cec99d203e15244e284b302e60afc4f150299ae20d3280fc4770966167c2d180650bb6154c15d8e429477162c2d58b77147617ac80cc42515720d34675cd55166336946724ab988c63f8251dc5830ace0e545bb8be70bd2115c51d8421096612ac0b9816d16ba11dc55c8549057e2cc251dc34d1aaa00e4783858b147635520dbcdc91aaa06dc0f5800f002e0d4a0dbc5ab0b86176c0f281b7001e33aa809c49103263cc2804c69518b128ce5c98be5171d28865198a208893112435c4e7388922f32532ca651ce53ff6122860c94e707dc0ff8a729ebb16842d285249e8b0fcc22a83a495c307dc0ff81fd15c1296e03a8c5e93f714444fd4a35823e28d2517ca2f14b5269e259848908ed268e4d189a68fd704740be420384060a0a3f0c5e10f5714f47fe472d846a0c36045805285fb22f44b9837d12d9060e0d68d7881a7404c4ad87ab01a60c3413181770b5e060c81182fd0fc1060e3d580d3061a098c0bb85ad0b56060c21c88830fd6071c17ecf4505f9060e39687ab01a6023c80f9029086a40240c190191eb940be2368bb281a71eac8189029202616ac45e88ff12a2007404c807f01a5407e396902e81a7010c30c863f203e034c4af8287060a0af27aec5950b3616ac6d7830d19263d72818c72d0b5616bc1b78808a05f16ac2d78808a037385c30d472d886a1eac0c9901b205e10ec05b90170e5940be2d78828a05b16dc617502b857a256a814c7ab2026039c4ad5027838e07143be47ab8f5616ac81384391079409e3d588370bca16ac41e843508761ae43ff4865845607423d5c435016603dc07f90130b5e40a43d585ad0b5616bc4328861204e400c43350298b5616bc43290130b6e17443778675204609fa36cc6150db1409e14b85651c05409634e86c0a04716b42d781c710c14086352835e993b32747d6452f8aaa14ba80fc15b1ebd203e0408ace8e6716ac2d7880f016e1cca80ec5e5031605cc269501b8b5616bc43280b70e95065e2db8196978b16b42d78bc494e3063c038816d14e140661f7858307b60e9280bc5e51ad140567bc8582a0272f3c80885ab1079404621a85e50b5a10ec21c853d10f2204c6b4c3f318d635a435c4bcf8b5616bc5e78864a01f0fdc2c54c9f8bca179c64f4bcf8b5a16bc5e7500d8bca402e1fa819d09b13e960158fa4a01316bc3a380b710bd401e2e482b2a00b13ac2a75003838e3bd228ac5bd0a292f9e2b2858317ce1612800cfd11cca16127ffc4eb0aea153a75ac0a11ce9349e1678b8f05f2081475a46f58b5e0b24693452f839213ea150c5a90a5e1bd41504cc9801e3322150c25d0542078a7fec1c709f53de61ee8f7899170b642db853717d2322c6214b0b87ba0f546a04aef8b8a15d429349d195de27444d84aef961607cc0f78aee96172b9c0fc8b0a932700ec01e8041132505fe25e817e950306b45404ec78b5e122c2f54be79d8e33ec5f34ffb8932266205dc099029e02ea7fcc65902f93efe2498fbe953700dc2154a6d85b20b023b7c4eb0edd28ae5368a9b14553fde05080a508e53d5624984309c1f158c6a04a718bce17940a24a6d824228aa514c121023628a23fcc59f1ea91e563fc82d90f290dae1e6836a8c2f2e3c167861694cf3db43004a659c1e3792530c44b17c1296e52d8a1a946f28dc5074a219442299408e8a7094b729b408e8a60946f296c08e8a66945728dc08d8a2a9537047c54d4ff5838e07143ab4ff383e6291a7f8c01f00853fbe0f481e5053a1bd27f6c01b00893fae4d8838115ed3fa604e80d09fcb13947f24fe7813a04127f2cf750c853f8e16381469b8f371c1074fe187aa38127efc14f1f210ca619483509fbb371c3674fdb8732314a7ecc01b00852ce62478b389ea7003400a83509e9f005c00a8f5298ab053c62a80ce99ab0b247a74ad7810a335256acad515ad06d60da825703c521a644688690872225a7ebc3d306560db2658c37919611a96352855e99a70a447e2803d19a53f566108f5e9fa7122424f84729fa3097c0f444fb985e163427d4dd7816e121c6eb4fcf84be392a7e6cdd11ac53f2e1db83e49f9300e478081df039d399e24783f31ccd3f1e24b8e129f8b0a34148815b01a13f0e1ea83b29f8313ac2934fbf972210aa743ce870ace153218ac18905ba0c527dec3b108e131be1628c6e9f7700e47b14fb988be2a9a147c5bb051e2fda7dbc161012230927dac161021d002e18e802d001530560b28c149f67007404d811b00fa39ae0828e6b00853ec60ae8f5e9c170f147054faf8772382a7d6c3bf063e0d6a7d5c39919c13ea61c68d04837b)))) (q (q (ReplayFast.packedGroup 6 0x1b1621a800b04e609ac13886c511c601c42cd859901ae02c44bfc16101ed238e2d585af07de0fc440446c5886a16b473185e504221b1425b84d909a236ac1da80d311b623a400f88d98102345243ec1e3124a217e0f789388d8b16ac2d7880906de1b142cd859910be02c407380d311c5217e73b81190252318406988c08d8b16b473185ad01a6236c47488d90a8712fc60c43eb8b5616bc42f901110f900b61ed836c801709c4139800d0b5a398c04b8015002616bc13588a713420a1c06c88a1005a22dc2c08989117a0fac452814f019e191c362800b07e60d5445884f70a8607940f888a88a8722f42d685970b2a14242928543073a22e475790228017025c1388273001a268406c88a1050e09ac01688b713120fac452814f019e2f0445e8581007a16b473188a7002a165c2ca85ab0b5e0d4c45884f7103e070c29b800b103a22d45df852487d722f44d085ad1cc6229c00680150b5e0fac1a988b109ee204a1f5c0d90b2a166c1f78daf031e0ab407689aa805b16bc2d68cb507d60f7c13889a101b2228401e82870b5a398c453809700260844458802d117a160c7bc88bb02ba033c32086251a5a227411188ab034e182418d81f1116635e445443eb92fe229413889a1050e025c4c5809f014222844518155019e192435b83ea934316ac4d043eb810a0fac25f88b9137703c4456498b87be09c413989b3113e229445d86e90d66308445685ab057a0a1c06c86e3114124762d68e63123a007c4c5491d810216b4731800d042226ec021861b0c42189435b89c5123a351402988d0938b0eec1f249bb91d607f446d49b38b3616645dc817102da02c24d5c59b0b3226ac0b18161016126b630e80429357068c4cfc455202d262e00e88da931326244c5899f12ce25844d2c3831161267e1b78824932b373c6e482349317262c4c4897f06de16b42d7834d12c5262e2cb8581132e26241b7898b18a622c24c5c3cd06de0d944c7821f132a26241b785ad0b5e0d344c5499593120dbc2d685af069a259a4c4c97f0b2e09c4108899f071a0e3c4ba8973132a160414389a501d603c4079898911d6247c6a3899711a526964cf838f12b5268e06d8ca2933f267c45e49a1857a22b24cfc375116625fc1b78597116e16044cecbbf0a99265e111854e932b16ac815498f802e004451c498b83fa24a24c4c8a1071e23fa4c1c01119b125fe4bf8387071222f24c0c033178925fe1b785ad0b5e0d344b38395116120962d685af069920362e087cb8ac63f023cdc00906b51e663c18af1163607bc4ef47838f0607dc0f889aa8f072b8c0fe89b48ec739940da876e8e1f062c26b46c38d861c3c4c081f512fd1c3e0fb81ff14851b0e5268ff3130512be7a0880c836f2f9c2d58045036e2e9c1f04309958e26844d242b7895e07420dbc045036e2f845f384c507c1075e4c581d7131e07cc53b4219815a043a0ebca7303ea26220dbc2b7008a0f3c24b8be70b9a16742d885c10b860f843738ce7096e13242628d4b0bbe052c0b884a10612153c2a985570b023f841d98d71002e005400881eb1b8203dc15d80cb023233540eb81b713ee08643b187650a6a3d2a0dbc7830f961e643cd82d3036e3aac6da870f0d2a0bec0be86590d86111a3c1cb791c522742184c04517ce0f8426285df0b3a1b9c1fc87830612390a3c1c783008a2f9c1f0859d0dce352c0b884c5099203da3dbc7b9059e1fb23c1c5c30b822e344ca82b7008a2f9c1f084c50bbe0aec05985850a92155c2e185c1171a339c729834d03a21edc4fb8b790f0626b41c58fea8f0707445c68824856f01145f389970f060ada4cbc3cf17c2298478c8a3a8f0701145f383e108962f9c02283e10b3a1b9c6a584a10b82170c2cf85e9092e16ac2158ba50a9a154c2ab85810f062f1c7298cc916791e0e5c68783132b08943e6c7cd104b27440fd81fd03e226ca3e6c9d115c2268a3c1c5e9085610b401b80b3171a2e946328e530f6e20944ca89d10f9a14fc3f98783038a3c924cac9d10f9a14fc3e048258f9a226429f89d08f9b14e44e847b78f961e643db879b904a265441047998f3626543cc47cb8f9a1f2c4cac53513a11ede7558dd90e151b9e7ba84218ad216121f0c3cf1e3212ca15bc5ab0bd63b1c2478bbc836f17c4804870e808b1ffc2c1856319ce1b6c22985830ac6339c1f08be70dce05cc022842107060dec4f2858b18c626740db89bb0a220a243db8887056e0b4c3f446e798c6160c2b3856319ce1b6c4ce807117ce2712022c6e70b06158c67383e1008a0e0c1bd8994808b1b9c2c1856319ce0f84022837d132d1b9e2c1856319ce1b6c4ce856718c62f9c0b889c500e110862c185670b16158c67383e10db62674022837d17ce10844f58bb702e62a4a210c5830ac6339c1f0804506fa26742c586db18c61b9c14489c10842277a373c5830ac6339c1f0804506fa277c2c585830ac6339c1f086db0ace318c4ce8dab008a0df44d2814f010a0ee40208be70842270412486e7133e05b451d8c1f13ea00dc614898f18421b8a022c5830ace318c2c5856319ce1b6c4ce8dab13fe2b7c5ab8abb17722edc0a5817102da2db454a8abd164e011452a803313da313c57c81ef08422ca2022c09d00fa006c08e8add008a084463e8c56964f0a1c144900116512b7631386291842196c63d8c169577) (q (ReplayFast.packedGroup 6 0x250c2cb826b0252243415f895d1f3630520a3c14701b123164c480d90422296c0fe88d2918707f4475423583fa07bc49e414783fa256a06cc989028e020411a80d904d6231c46188cb159e188435b83e5076a0eec6d588d0918708d446188c4918f051c108808118bd051e4c48235118a087c2cb88c7028e233a463c21114b5231611a8211118e01d44c48c5e8ca30eec16bc4b911b108d61158235118a0b5c1b78389130224a216bc8c5046a194411580d904e609ac46681290266241446d801d01360f7c01d858307b63de40218d49195a36bc4998619029623bc49383bb0c7e1b4416b80ce919b231411a86510456088c49180d90076002c2d7826b0e66236c00e88cd001e23541ed8f791af2352449989210086052c1dd8243183923562cb854e919b09cc02948c5846a0f7c328822b01b2002c2d7827312560df44628935119a0e8446a873111b61cce01780ca8e6316b42d787330a7a1cc246ac22b125609ac13980d90ca208d446288cd12520c6c010837d0446248c0948133120a236c04d8043057e186c4938e2702ca30544908571192523361be822b06a624b45478119025204cc7bc890511b624cc04d801d08be056473548c597d608d21a9c0330b5a16bc1a942358456088c2cb82348ca308ac1118597010208d649781478b02153a06cc26b04e2036403e80751222313c46240d99312051c11a85ad0b5e09ac13880d9125e258c627821f0072263c1aa40d9828e002c2d7821101b2194446189191196318408c8121147e239a461c21f131e16b42d786c580720d52328c5af122224a44638c610232048446d84b1806e032a06cc1470b5a16bc1158929006603641a9c32506a903660a3822b125200cc1118923122200ec00585e50b5a16bc2cc826b125a0edc36280430006007446d80cb025a04644828477057e0d3406c8355029a249c798832306a6194431b8105048e117c49b84b112650d4e49586a706a51b161db86190c421a7435b86e919de24cc4988e6d01b224ac1a9cc87126a142428881e51241051e11a826b04e2084401086c5028e08ac49783890086187431086b306a63f2c4964353845624bc111800b04d61a9c35b86e912660f541a988c312690d4e22e846d06a62412461c3b31756005c18c892b0ede07941dc835d0e1314444904353829a16bc0218fb30c32187c46d864b0cb600bc065811915ae0414498809d01ca23ba0a3c21104e209ac11a86c50042002c2f285e70b5e0d4c46788c70712087c4c780430c421adc37488d10e120f747e588cd0766117423688c3028e05347d98a3f11811c2638288d486a7002c108898900421c241a9892e8e1300842d7804318c2186c08c81210c4a28fc69688e88d8b0084488891b189e0e2446283539a5a26b431342358b2e160411a8709122108d636289890b02165c2ca826b04e208441a985270a4a0f3460f88c9073a08d44948c4f035a350c465803518c2048447342358b2e265c0108235035a31146a180351eb108d60a585e7046a06d402182870c3218fc06d80d511dd23262cb899c900f17bc40343538b02165c1a98dcf0a9d0d4e2c0859706a61c2610f854e8d8b16042d685970b2a16bc135834d0732149406c81e51d1a0d4e49a81f7124103662d685af001e32aa005c5ad0b5609cc138800d1cc6002c06c809f01420d4c15e80ed017a0a1c36288ef120a244460b807d1782187c4c48fd900a6231a362c5ad0b5e32d4005835301b202f4076800d04e61c2436281fd12cd1c2603e807500a62312362c2710b560d4c15e828701b2028404f800b0d8a1c2242fc1fd11fd1b160fe86c48e1309c42d58353057a0a1c06c80f10142027c005890d131223ec3848ff08d8b0e347f886190c7e23fc60b890e86a70364005800d04e60d4c03e8075122a31d4464435381b2027c005827104e616b47318925003e1b1460f885f076a005400685ab0b5e03f44c5895713a20d4c4aa89c5071227d242fc3b5017a03bc0d18959096e0fc446c89568d8b01b4005826b0026036404f85ad1cc6249405089090d8a36bc48a807d11ea025c4e2861f02aa2f0406846c58b2a166c15681e310bd036600585ad1cc6025c2cd85ab0b3209c406c814b01ae02c40b080f5057a0a1c36288db11de244400e80cf00fa1bee5e0861f1312010a362c26b002603642cd859901ae02c40b5859504e216ac005816101ea0af415981e50a120a1c0b68097003e1b142c089890df618647f8807d10fb07f448f46fb829618fc35480cf120223dc37d88fc8d8b03642cd859901ae02c413885ab0016058407a82bd050e05b40a586c5012e17942d789ab09aa116c1b7887d0086372c47c491d9af2160a43ec0d90b36166406b80b1001605840b685e70bca3d6c139836f12390366362800b0b5a398c009826b12e20364075887c92e316b4731800b0d8a307c4c589ab076a00540068971125e236c00e89b3076a16b42d585af06a624a41c489f5159d25c600586c5183e262c4d583b50b5616bc00f897113a2262402189f58c421adc639845a93a3002c00f83b513670dbc63b804292e3002c04b86c5183e262c4d5827311f2274430c863f1c6e26cc4b849ed87b6160a4e8c00b138b26247f849ab810201f448d80f312ad262e2d585af07de0fc422d46c58d8a002c2d68e63126207f44ba48e382b607bc4ae82951275) (ReplayFast.packedGroup 6 0x3724468829d05260a1c284851b143616a41c188cf144605b45048d93182e37343248bc114321a9c30f887d0086102c00286dd06ba287c1df8d948cc314744bc40af92f202bc28ec1ff142502be4bc807d0cc228240b68a230792233450b814b00d600ec46081fd141a28540d68c09119e372414e8293143614742d480af10fa286460e8c6c91a301ac2918dc2919f01f40a58383078a18b4370824d047e287c513858114251986466897911a2286c1e38661119d23464bc88d10cc306b433048d1813a23344bc88cf077a0f0c50f8a1d0cc20cac0a5806d00d625e460482871b9a28641cc8364919f02740a5806b0c6123364bc8247048228445098da50cc1232e291802c919305bc06f466183fa2832206c23f049a10322b0c23b048e10365098a2701260f4464943ab854a16a45dd80ab1722103212bc3b703bb0c741d540878a12021c50f825714220944509825f144e00f411c8dc50da21b3432a856100de01ac2f685ef144612cc25b84c914160bdc0c0408784a2284c12f8a27007a08e404383bd1ba9001e0ad803d051230a43068661000e07720d4c23904a2094c5078a1703520a240ee8663182d231e0fe8a24918b07fc51245fb82e617ec2a489a70969230e6858a14917f054411f86d0916f091461448a39146039c50a48b581d62852454c23d0486284c64c8a10914b0f442fd84c50965228e4bc80ff0536227650781f7144921f65dd8d9090bf34a4728482186fa25e23e2c29b14291e5e0fb81fd141e3024506466f848e19ba3cac29514291e460fa8a248f171b342af47819b9e2842398c2c90d9d1bee164804d02911b8e2168d571af518ce0388d590c663432304c5550ee1150e5158a5c87d71e5416787c487cb1f0c16787f486a70b4c16c8792855b0b4c3ca40c38f2e030a14bcb930f8509ae16c879083731e2c3c084390ef1051e03e817a821312340844049802e06e428183548017012400588a5028e03b407981ef913e034c45c4147809222b2005c04904e2002c14389a081b30c6c6c6402987720f92005c177009209c410880d9005207bc4d088b7114202140a7800b01ea227c14a8d47013222bc44e822311563ff415f83b50776228c60f816d1175002e138804903de228401488b71342051c06c800b0b2a166c2f3827304d603c4156835307d626540f28297002e0ed41b643eb83be24721a9c5950b3607bc13880491342051c07882ad114200a445b800b04e622cc1dc829701b2179c4ca8029055d0a5e0a780850b5e088c399812d11560464451809d182e183461082470cb222fc0be8bb7097a22ea0f7c147009207ba014c0d90092165c2ca826b04e2160401482970a4a07a414d88ac852f268c4d04029931216040a380d9009216b42ca859b04e609ac138821100520f341ce82970bfe0fac1a98bc5134222f445f88a7115e22c415684f701e2208444f85ef0e6229c445d43eb989e08d4450889d006a351c44f4297809209c414b4353873a260a14bc297134100a62c0814701b201242cb85950b36179c13585251b9226540f281e9034a00a414b82ac805303c445088b31326229c44f802901321b8c320860906360c7c458835311690a5e14a88ac828f0a5c0a342af8ac6160a0a3c177028e03f214bc0d902ee012400585e50b5a16ac13882bd05360a5445c80f7115e2a0445382af052e13642a188b6855f16bc1118733115604b415f88a2852f012445e8581114e05dc45c85e50b5a165c2ca85e70b56265429288c91e620e6445884f7179e3abc441422b87b608aa11ac5ad195108ae6bc8523002e0db206cc0491152012406c814703df03ac4564147809222e445680e301a6227a06cc14701b201242ca859b04e208444d088a111662274157814f00ee351c44f80f11172035432486a70d6e07bc45b8581131236f445f41ef877232c20a3c0d902ee01242f285950b3616ac13582710422051c15e82b3114222746a3889f01e222e40f784d9116e12fc45c83eb117907be45c85970b2a16046518cfb117a149c45f901d1176143c25d887a828f01242ca859b04e20abc4d040d98456012445e81f1114d0126024807d028e09c42d582bd046a0a5c14a8287118a036400589891fe2186431f81ef0b5e23c43718c1711ba241c09687328093051c13885ab057a08d414a804901b207bc48942358092036443e8147046a03ac37d885f01b11bee06c8147046a03c4461807d01b209c42d58147057a0a1c00f86fb0dc508d6462822301b208d40fe8944846b23142d58271028e012406c82bd046a231c07b85af00161ccc09688cd00fa232a466c917057e240a465c5ab04e2051c06c82bd046a231c46581fd12bd232e462804901ee16bc0058733025a232c15f88ec9197054406c82710b56051c15e8287003e1bec06a48c781c60a6c4654235809209c42d58147057a036405980f70536034c0f7893a809309c42d58147057a0a1c462822301b2002c2ca859b04e603b407980e70092062c0c988c7046a0acc64983b507e2034c47d88e312ba25bc04c80811ffa250a11ac2950469231e46f88cd1f6a235a024c1470b5609c407682bd118a088c06c8273118e237c024812911ae233615f88e5052a232e0f788dc8093012473b816511ae0afc47248c7828e09c407988c5044609cc0698943118e012473b8165121a0afc4ae48c78446))) (q (ReplayFast.packedGroup 6 0xa9412541d9848230a20d4c3d9144a14740578c931cca024c50f8005942a0a1c14d8295140e001450b40d5940e076402c81a90d462f0406a82870f2d07664bc88d11426094446a41a9815e01cc46c8a1f11a2284c3358a27194601c450d83cb02020c7c50e410187063632043c1531b71018e049866a80c302bc29282550c85001e00a81d91436018c5048007076a0f141df8a2304862872003c361144e021c50781011446001c5058f790ac1001e0038101144606a411e8a0700c2025c0a786a086c3001c0808a2300c628241b08a131966287c0438a0f00c2076450d851310421a946de4361810e15da003c087141e076450d823d140e01842bd837b144e144c0038361142d15ee0378087141e040451181d9143608f4503809700b223644688a1f1426232c12a824f019e289c50886470a2623721bdc087141e08f45038061012e098450b815b19190d861298560810f0d841bd82511426234411e8a0704ba285c0ad808686f70d841288a1311a208f4503825d142e056c0308097002617e21b0c979047a281c0808a230352018404b80130c62056c50b801306f50a9e1ea902e85130f54121c46d076506a6057807311b201c41e78a1e8203004c0d48a0f0486097463c81a9141e090c12e823d140e057403080970c1a004c08042438352283c0098a1704860a244688a1304a20406080850903c90a2650b8097047a281c121815d1151090e0d48a0f0f8a284c4688287047a281c0ae801303ce021c0f141a98f22284c0ec8a1b0486289c2898289047a281c05781a902020a1c3304289847a281c04b824f04a6284450b82890cc62dea121c791142608f4503815d00c2025c12a82a70d4106a611e8a0700c2057404b86a080c7018c0d48a27047a281c0ec8a1b00c202bc12a82a7048601c40498a1f0772261a121c1a9144e08f4503815503b2286c01e8061076a0f5c1e88637143a287c353831f10420d6a031ca1300c615da0d4c063141e08f450383610352284c468824312f20a244768a1683530d840ec8a1b00c6283c289823d140e093c0d48a1086c3076450d8063141e144c11e8a07015e0d842bd88d10202284c330c2891186285a2bdc063141e158411e8a0700c6283c1218a150512285c0ec8a1b078e0554030803d187e1b341b08513015e38b2121c1d90486286a1b0c1d914360f1c0318a0f0a2608f4503815500c2025c143860d0203076450d823d140e025c057807311b201c450f83cf0796288c1b08a1c80c7004c031810111a23924509410180c61984009857b020119860ec8a1b015e0f1c1e283b9144e288c50f825f0c86149636e897880c7004c031825d06f71e540f1406380c62892121c3c7020308f450381551189018e50b810103b2286c11e80af0a4a097c03183b50772090c0384063847a0764080852504be0a9c2848a0702aa286c01e8061012e02bc31b80630d4e2f043308b7b14460f74038824306f60d7418f8a1d057e1524508452589ce3d7429285a3016107664678a0f047a281c0ec8289142e25e44768287015e28543c88d0b142523b612981f31425233e4bc81d9050e004c62586dc919708f450380af19f6024c50b8c930512283a0ecc1d907b2288c11e8a07076a05741e68a1f11b2231604b88a980c218320ecc9790606283c36e8013015e076412888a883b308f45038097118a09541288253049e289c5078a17142228942878aa303b2191c69846638cc62a8a462c23d140e018404b80af00e201cc0478a0b029e1832454c781144e148c0f247c584a219860098c788bf318342bdc28703cd15de3c88a0e8ac31e44509423d847a158450982510a35158646289788a8f14247eb423d847a146e5078303944a0bbe0fb8978854f02bc03988d900e20f4450f423d8f8a0a9a030c239002608f403081e28487287c049866080c30c0c51382ef143608f40308097015e2304143827b0a3614242ba857704862894055840b140e12d45118b7b06c2192450e86a70a920d7c508837b0ac2287a28dc23d0472004c0f24303847a08e400981e3049a0c0c50b42ef847a0bbc467823d002a09344658a2686071e5411e42ef847a08e4153c01303c5092e1b08a068487146c6f1423d941e08f450980af04720a9c4bc8249142e36bc50580711152287c1218a110496289c030805b002a004c46086cf04de0ba46b0827b0bf215d4055802d140e1b8450d42a7941e22a450f8243142208f45098249142e092c513805b0472025c05788c107ba288c2bd82f3182a0bbc143827b14160bd41818547097a2e1c1538c55140d15ee125857b144d22a61258a27015e0f4445445618ac2090c50745f98bf2151c2d448e98bfa239e2ce854c8f030ef41e38a1f1946286a36ec8c5142500160ad803d11b2001447486190c3a1a7431f80cf0012239c513822b14360ee436e88b70a121e02474c8d900860e54512400582b600f446c80050006007c0678a0d0c9230846e486a70a121b7450d8523144e239e1de824d1851238e1db83e28cd7095433548df80fa010a46ec1d915452366040897891af0dc467b40af92f2289405788d583ee283a468c07f12f1233e3ca8a16815f28944bc806b03fa07fc5068a15142630246e1829b052a281c0578a0b1b7e087c3b748cd873a2efa057c97900fa285c0a5806b118202bc513866103fa283450a81ad1812) (q (ReplayFast.packedGroup 6 0x127c2fe441989e23f0a190c8d714760c8420c4a519c9a0152526c4890bd5292e2458d6a94872984225859f179928f618481210d8528ee1dc835a947311740824a2b96ea2c942888b64944f05146e08140944b13742fc489780b2010a332c665120d208e0a9817c8893123c224481f903e225c29f8822903f14e429a881e944715342a9825b1b8d287e2498432943b16746b24a1b89d206b42814a19977e383a50bca17023e04745374a17800a046c51e43ab8bfa0bca152c2a5141a0eaa50ac5a908d311a41ea8b9694272b4c528811d156521064208e490b0928465418a9105ee2a2a507c959085d28362d484098816102400c4a0b814a28fa268c60109a6231426845dd8572170c2ee4a0980620752503c3f90b0d27d61cd8d7493a313cc106854e8bc739641c885e2938b05040a4848d1e7908ee11d8c28936707243c7498b93161fec1a049af8aaa1da23a0c2c90e8126b658584ac935717a422a8d68934f171c24f860084f709ec653487d90fa0bea4d1c5751a8126862da85370ba1265e16989968c2707ec62c44378a76184c21b498387ae0eca385c5e90d221c2c17d89830be9266616782810ce619f433a867f0dee1a44620499785f63134621498b931614024cac1c71559263e00a80110195262e6ae81cd0a0d1cae3fd8f108e47196461089068e371c8c38d872a93132f5c258471b85b21c6a4c1c1771a651c8e16982cf0e4525e65ca8db092e321443a1891510650916124824515fd1ca65c681eb04be3e7a14dc29b0e5125be08d8f4892bf0af425743e585a63a121a9c35307c9232605488c88e071c0c23b47b98b6e16cc3dc4959817e031c00c47eb829a1faa462c0911189255e0a68fb28dbb008436e48a582e6229221bc483086d255629e9002922707cc6db43f5873a244a1bdc3f506f5235e1dc88d6928b089c5fc494389d62bba49dc0751fb1050e1388142926311548064315856a0c52496c48b1ab5191e0938646923b05a4608491b811a2a3a3f2c9990fc9202e243880a923312445254669891a19a2277c27909dd24562438eba92270f3445a490f8a9a154c1ed8e6e921b0e64668430f88da0c3a484c03517f51fae03b87ea920f05547f44903842a3fb231ac033064a0d422f7c16b1b2d0c0618085ea81b30dd406c415f82be17bc31a490187de15b41b18ec291fb386c5a7425d98fe097434247c58f8a08da47dc4531c7601e247cc683051923de2de8be891eb09d480748f184e21f1477548ed8b823a547068b4704be302204ac04d012923761d38c8f074923662018ede91ab05e453248d19bee33cc21648cf867e10aa465c44d1aad231e0598f268a2b137428a48c587a2078a383c5af1b010bbe16282ee882f105c27c447582a605443834113822611d2461c4a700e212a453344a7894e343213ec0a904f9230680a858a916b133c37f48a999da28fa451caff057e2c3244ec44b0bbd21f65fa828c90ef16dc624482183922ab226dc4db0b1a37742a7480797ba02ba3e2c1d118ce07523cbccc10aa51b861dc86e08f2b053c0be47918b4a09ec13c8f108f1f14c43c0c5b5185d1c0e087811502da11c21e1c3c303b9097612e8cfe8df7121c73d42df8aca0b7a34fc3c509760d6c812844080bb1a7c30d835b00ba010a36ec38d0db338c461b88de8c1f2b5c3078cb68c77026c31d46d58782366a352cbe90db21452335c2c51d8d198e05081108cc300bc634464781420584088464385a61e3a318c5530c1b0f5c7024605894204222fcc1c7081a0a122bdc4ab02e61a122bbc1c7185d15867b38d548a972b940fb89ae8a4b383c3b78bab0a95148e138858a8a4315a467a451d90ee16d479688728a370b240a2440d8daa13f21bdc19d1a690d8612f8e3e86530f546d4430f82da3c7a181c8410a9d0bbe138830e854f359c194854c8537121c05b8a9d083d0a567e684351aad09463818ef6848706d45d58528847b05cc25941e58776057c36841e384c236b20eccbdb04ed06a604181d8815f0b1c1894063810a3472030c0331ec5001e6d986cf022e123437d40058a36001c4bc80af03c6285c11f840d1426287c0028250800f001c28d806312f20794506823d00c2286c4bc83bb077a288c5138523035101861dc83c7078a287c5138061144507960d6806300ce25e40f286dd00c6019c05780930f02287c51383b90a46286a003c0070606283c0f1c79512f2302c121400792f222740f18a13000e09464bc8c450487231c50641e3800e25e40fc81f303c628340d68a0e83c7018c033897903e6078c5074007942e0c0c0038a0e847b287c04981f91425051e26382a6800f0a1c11e8a0702b6018c039897900761b4461486551842001c12186dc800f08f4503815b00c625e400380af143e367c0498a0b1426305c17b8a091f2a051a125c1ad10f9090e0028978847b22d400380af1146037a06ac36f177d018e512897903fe284c51280630a1208f2031c979000e02bc460806303ee07f411e8a0f141a28546498c45035a0a7414d8c1b076a0a4c06a887d14320e3c1218d3d1435090e50b8a2707b20d8c5118605100d018e057825500e2018c11ec97903ee07f45078dc91419018e0578063143e25e41eb8a1d07b6286c64386a70c420f74511839511b20bbc5078521008625e400388c10006008400f8a19141a31140d6887d050e) (ReplayFast.packedGroup 6 0x277a47ec8fd13aa2a7c4ed49df93be2d5c1be8b5293ab2d0c1b889d495f301bc6184845891a36ea268c5c709a111f6422847d10992a662e38a3a8fd316d43f4496f9eee25bc1404a378876375a3d0c7a10f3910762c8841c812b15fc04a41459e760512481c43d10f5204e040804287cb0f9440948c986d20cb4215481f80ea28da40ec81d103d1b8603a8902809306b4024417f810a05fa352c07d0dc10a8e15188c88c6318c42a745fb8b7a1a92003c16b000d0f761ee85fa946f009c7d448bf810622fa031c15300c5012600780488dc70cc4371417f82a605fa3a2c74708721d1251ac199092234fc0508fe28a370314249851a919f11442168451119e2562433ceef10f1041e08380d71ead141e162850702850fae7698866855b0ab41f54a29946e28a451a8a9895cb3abc430487390e6126443d4abd9c32212a535c53d15f121a629e85cd10d1201e3d184830f390656033806500d20654179880693af1d0c24388328e4b1f44243872482bf0f240af490f94d635b21bfc37f13c524060468232900b275c4ed8383169d1d5e0b08bee8ae716cc2f945279e9e0d3a276c6730cfe2f621f2c43b10c10dee3ad875685ff13b4293419d950206720a4c031006a0522152c2e50ae6380a149c40908e1077e17f85ea833b0dec0ce81df05260a944c58ebf002a00b47a2437b833a077c14982a507e6262c75f879112020f9406e83f306f611540b98b2707490a960ce81df05260fcc63582a51ed60d2c2728455121d0d2e1f982ae854b06740ef829307e623d4152806d15c90a966318071031a35547298c05076612241a5429383be0674402848f06860a4c15287fb172225647be434b89421352149c00d06962af414942a5833a20145c182a4957b0d0c2d685010b46167455e4b83868617246f48b4709c63f22402c2a5033a37a427188050646158c5c14ae987f20fc468d490f91ba0e94034890e8607373c18148c58ba61bbc431c6751d65077e0ef819d10c613a61a2845109d1218e4628ae910c610e429b887a95d32e5c0e088c51dca2ba25cbcd550339218e29b8862971b0fbc507c5210b050b7615a82dd01b60aa2462c19d03be37a43c885c90b5a138c1a488c50ff6283429248c5833a077c5a38de9069231943b748058a0233c428146f39e322ffa283cc89046513a61a185010b4613a450741df83be0a962a0853710090a4e2838503069635720f0cf230a46231417741df8b9a06740258de9168e00e427185c905260d0c78081df03c10a4e01c84e30b9216b4783834f064e116c1918e0d1b1e1bcc152829301f5287e2e382e7143d1d6e6b186f70d2a1bbc34482d31f9a1d6c62c4b878872218a556c4511ada2ab469d46bf867e1afa5c2c40908f1243e7eb890e96f735b47cc848b1fee34dc7da80fc90d314dc4344af98a6e1fca572c3f3033e2dd457c8d3507ba2b925bbc00d00a92c9629e8b2496eb067c7984b6d858e3b420cec19d161714f45854b258a6e2262585c53710a510c6216839f0861207629e8541103906760ce88f18b9223c257ccbdd0b152b3e6878fe294d7100c2458703014211da478c76f0ac61f2c7918b9c8e1f019476a4685858a23c22bcc2e705ca15fa2b6ce730862122c25544b58b5e100c2d4419d8ac6160c2e48e07159e067422885c9073234ec29243e5983e162a0f0c5af172229aa0cecacf0e1e07842b683e51e5a05cc2bf819d00d22ee21f2c5630b061a14567856d07e615e424b83e4833b12cc25a807108aa06741f6457f87de0fdc038418f88e217942d44095831e01c460f80948adb2b3c2b68c7f15f22c942e986f70d2a15fc585456d8af20fcc1bdc37b0ada160a387c5c90f9515e62e68bd10a7a3aba1bdc3f308aa0dec2c1870f0af12d961728070967b37e41d04b298a7a1e1a593c22b200d2c962d98af887cb2c2c1f28af8961714f43f34af98a7a2212577ca9b195d2b96261858295c30c8c77f4adf89662b760b68476941308bc504823295a7002c7b54acf8a7a15044014a9b953610b2563c5b308fa12647844abd921210c255dc17300e12ace24985a7139e0d1c6af44d1891213421f6c48909b2134c25083ec955b0cfc4ac461384fe361462c457f8c263f3224ec49d075e11c22bec57f0afa01c2551c2dd00e12a7633f8816889b113424784d294cb126453249ad836a3b8226dc20509b515e62bc8070837b15940de8d4e8af731fc2bd89ac903b14dc40e42a18aca160a0dec1bd0541048e4be81231be5289e0338bac943f129430049199e7a02ba465c1171fc511ae2498919119603142268193143e1364269803308d6289a54ac2591a9d2a4e2b28f22950732e47c18a82830f0b1c24681870bd52a2e2b28cb90bfa167c2ce85c708e636247cd4187893e16642ca8605030d29be2b2849f147629bc65c859f0b8e3e6c6c48fd29507067c6f54a73838e13747658e908ad713ac78544199ef6352c75341bd84b206f45398fdc8543341c20c8f9a846b31fc34281730ad617142758e0f0ede2c2c5d58a730766365c7518f0b0542004413982350bce32142c34a818aca3e74540858291d315942c18f9d11d2153467d859d1a9d2a062e38e0314ef33ec2fe4a738b3e2e5c2348d0c94e310247de801894df122424f85a30b3a11c42a28a3a94cf33042d44a5d89ca3e6a52ac45317c1134624f84d11477))))) (q (q (q (ReplayFast.packedGroup 6 0x6843b78e0f0ac607444a28d53122a1a143ce80111db22e8a0d0c1c10f021e9a0c6c53d031a040c0e0902d0206070427d854b03421e9c3b782e9040a2d3a0d0c10303821e3a0c6c10305ce1dbc707856303a2251416282710342354c1058685140e3094008818d174631bc2448a4d094230f475e42e78206070427d8103038240b408181c10f4e152c75886710dde182c29642c18382374a11ac5651d7d040e6aa8103107106f61a38432828b287c2e38d590bfa380c2518b64824716bc20184ef1559040e3d58955028610440918145037a1cdc173848b107e171c08185c7054a08d46a783ed059a0814160868b0d121bc43488eb10cee2132081c7d5046a353c08187db059a0b0c5f28eb085cf048c2d78145028620fc20b85c7054a15942f58d4f07da17f41738221179618ca20bc1450246171c0ce8d55054a15946a784a7059a0b9c60f80710b0e02342bc8231121e081421a89c6837b0b2c30485c7037910460918955028a050c20c82cb0e0d048e0918eb9028a067420888291da6106a208c19d0e7626fc39a4123828a06740a185550e4a10444eb84170902121c41589a709a20b3421a8122882f17840ce87350e722a642688575086a1cfc20b897c8823310c37b86950dde1a2433a896f18861bb45ca85b30e6a300c26d84110b2515560a28955033a15542c686f917da02dc41446f98e6a2fb420a8c468aab15543b48419907e171c50f84188ae31bdc34a86ef0d1219d44b744db9d4a0b4c26d44198aca0a9420c85fc837b16bc76381bc828b14f437c85710286173415e853d038e1eac49281450b4b16944d1878f0f4d1c2e22e8baa8df314f44aa85710f510fb61f68f9a8c171c7405b879c8b1b31242c6860a832f1ea43ef87430b6e0b3c0cb86f9023638aa12cc06b04b22b6228ac5350a291c0e20187028c0b28742ec450785a61c2a0afc24d02bd13e61388506886f10e421b44a593de13e2171c04d159d050e0a1826d91d23e742b2827104da09d42c18c2505c617fc65c8595095212922b8c1c7205906867918571034231bc7b683f90a4505164c28b430a95050e0a28605033a09c40a181b50f9909461288f230ac62072428c851106626fe0e38e988c0b26fc41f449d8922127430249bf92aa310c37786891aaa05140a1820503c20ad453687b48f132c9433cc5631e4519c62d789da862f3fec7628ac684a309c4635421d856a07820a2cd55028a087456887aa843b25540a2cd55028a215a0fecbbf062d05166aa81450eda06743c441459aaa07f44df814515a22ca40e28ef70cf2158c3b78671040a08742c241458ed214f41288aed165e124c1638435018a06440a24aed95da16cc55e8ae5164e3532128caed1dba2c9c1284aed869626b24dfcaed16162bb46aa87c3137e1e1a5a1c5b718592c2e297877095db35545b6478995da310a0fec1fd1aaa2c2a0fecb6b1aaa07f45688b43038e2e6c297878896872d0c3c34b6d98861bbc33a898518861bbc33a8ef70ed907f680181fc96af265437741fd9aaa07f2057c191015d197632e86e88fc31f8455e49df93be212a422c2c910890a4e7b182928e8f12ec3a34b5589ca154c3068f9e96a73b4c4144819903221fa567c49316d9232e5bb88ca946b066424882c7159d232e0cc8491146a232a5a7c78d1d4a1ea22e7c0bd01ed106e05b841b1bb6173a5a1cc2d1ded06860c681a0960f0b341604a0182da01c24dfc1c520591d9e07f80fb02c6037a2a5c5550ea507f63d28c430dde1a246458a6d040a1dbc42941f18a9607f40f889be8487158c3b782431c1d18c64e681f7160d13c6106863087db13c42b283ed1a0d180e1e883cf0c05120e241876685c30b847c245a58b4a1684500820b1f352cce0bc887c964f155441c4a1b9436079a58fc5651a0e15342ce87f0957f037c07b4a9581e627f250ac2e3021d0ba62ba900518fe3c5c10582e884bb09744a149a38b8a13ac63f8a1513451fc654a8a00831711543f8818a953f16742cf8a9f157d28062b28b1f1a9d1cb6106872c894b23a40de8a010b3a3e6a174c4a505d115462a7855109e20eca58fccff0bf92b66290854e95a3182442b4abf9d5a30d423943ed9f860ecc301806d1a49062e038818b07d92a7e13082590a9d28f62da8880940315947ce85831ede1c3600b8ba2837b15940de85fc84d71c34169826a921f3b9c48749f7998212d2302c60500e123e66d3836b0b0502c608680b091a3058c46847f188aa17a480547bf961238923dbc40908e51436287850d163d0cce2cf859d06651c363f882cf0f7d190e32187b68be716ec2f988f90e19190e16c864293e720bc2aa87668e5b1cb41174831906221ac19b885490630cdc4184703802a122c1d8870291132b64239487590ea22224f7c3370ecd277e19b882c872327cc4ef839707160e444f749d593ee2de471489d493ff2afc59982bf16e127f651e81d693f735d45688d6693e7277c4f9838d070a27fa4f9c9f307262dfa4e2c9c50625277e4ef89fb070e0e2450049fb93fa0e3c5c549ad8ac6383c4d6876e862f158c2b541e183c20c5a4f8c9f11369276e2478bc68a23276c287851116a9276e588850d1639270e4ed89b90a1a270a4f8cb1106fa2c524efcb8116fa0e544f841a1834235624edc50f13f5001600e801b0009060603e818093ab2de470f4805900a) (ReplayFast.packedGroup 6 0x38141fb8195014e139405585c90b86167c0d78ad9021206b47cf85811aca004c258817b073e075c361811f04da27fc55581f5155109b62728d6504672d4c41e417b9aaa34242728d65035e0e7c2b6817b0e8a1d2a0bdc4e51aca342419a89ff033a1d4416e829a81b70a7c25740ab9a12355401c85ad09ca1e441fb85a9141a06b40d78e3901b62b62053c3cb09ca35546848e05064a00e40538233011a0e7c5f083f71aca0e641b783150b5a02ac679809f01c601ac00c872b121212c40d6846503b212ba055cd091aaa00e427285ad015609f450681af05ea362c6848d55032a13943b78f9f15b215a42c0814b02c6392c0a0830902f618c44fe874682f70a7451081d70d8612a43188077004601041e2817b1f22195445f89cc815709f42d685a9015609b213ec1b104f908ce0468d09073e029c5f08d55062a0f2c70283f7032a13946b280390b5a17c42048a0d090e11cc3718d550bd23e7c2c08233056d1b8e2a486bb9b4a16122f8cd091aaa17c427285ad036606bc2378ad902ea03ec0c482bc8be300e419284e50b5a3aa400c8909096206bc2378f5715b115b66aa81ad035e12d42c08f9e832b00e46958c890396065214ec9e716e207fc59b40a7811a139468483991aaa0c5420b80a71c8a0a740d78f9f0b0215b42e545a3995a0c4c2d1429d873239141cf83cb1c0a3eec14e86e70afe035c2f845a38b4612d22f8c17509ce172c07685de853b0434373857e814f31140d68a690e5102366848d550796381418a84e50b5a40a42c986ff08063e64243808d035a3eec05080a718120a7407a408d9aaa0c541e58d091c0a139481485f10b5a100c7cc84870b86105c02583fb0126023424586ff1e321aec6dd85c31f3212bc14f830902a6122c25782b50d860c2414386e31af60b2c54a81d704221d040118d47033a284455b471d861227f40eb86c30046338c6a246bb87960c541fd80930c6117c66848325079616b42728d551c0a40a420183151f32121c1b28e4507f6024c24586ff1e32105c2e58cbf0be218c64458a03165a07cc59f45f188a63e64245840315de004c7c58309096a09ac25d8b2b0c6207d40ff89bc895312a42f889f903ea26e22f8c1ff1c6912a659d89cb03ee2c12243c5a9036602b47dd431589ca0c5420b851f0dce352a18ac3cb1a1238142368d5500722ae419a84e508d2125c20b85ad00d6059c0b884a11e320e7c24385850aae158c6dd8dc1062a392c254856d896a3c4c32144b5913612d40ff81f7160512d64e481f5136d12a62e581b31f763aa407b43159b76359403585ad0f2216a42d885c309520c546e181c10596050405984b516562c840ce884f10de17c435d87e2896b12d41428673172a1f9442e44a98b5a1e442d485c31b7635940e0872b039631bc422884101623ae405984a9061212d43a082850ce62e543f287ed02f2225225ac19d1cfe0faa254cb2b16420674437829b85a60a6c3f144879a12355401c84e50b5a16042f5854f039f089474f81ce882f32e42b283d51a12160c2c28e0509523f92197c041077e30a2064c1c7038a1d72060c4030192105c00c8195073603042b64243848617242b18e0f0b5e12d419783b10dea121a25ac5c909d61c7455984b50d7d1c7637a85c903f9090e4d688d904851be64ec89dd08be266a35fc5250b92090a345c86711091a161c88d2313a910860d7820f1b4a10822a8c56511d23e741508093079615443428f9b0b3a29dc6a74685849e32542548a8b091a368c081455191d20a841e58f9d0aca2e8c2a880171edd145e29a84dd0a2d19de275854f043e0742319c3b70dd5182e1b880288c1318fc34e83c50f3638da2f0c0210086203c03e8acc846306d473282308b4b38ec21744799e32043c28f84788b4727f438d459380ce34022c6c48d1111161e58883c5163115ae0ce82ec8aab358462d823289f7285c5508a171462298a05ec0bd03450b7647a8d5509ca0c0c37382dd09e315fc50744db884e03f2048c09101e91216201848489a316d443d44858b5e3b6477c4303835a0c0a224c3f3090a1122253c5c90ede2e743e544a3912605e43a740c981920d1c7aa448789d6288c5d5856a890b2304733448389061daa0fec1fd1c1d1206481881488373c1446c8edf068e168c2788b9088330fe412c8ae8882f1afc7df4411935a2072174c59f0b460ba2136c2bd0ecd094629d852e832b12340858a70809b01342e684f5032a09442084195809a063427a841104da1bd479181950aae158c290818518de0b3443487f70f110b8e00b8e8a83c70a0446382c2833328d44658116809b13d4026814995260fb2026c18d09ea01340a183ed1cc609c433580af05c62be479e8f2303c6146a026c4f5031a10441388143015e0b340268195104e05242ab82ed10a1052673182c704e2354c4e883ef03aa282402780351bda2712026ce63058e09c424881991c9a05242cc85971a861a14743801713a2083402685690f2e12741d9441189ea0fb60e8814285d31fc47cd42c1948e144c52941a196c6144c59141979ffe06d44a1418d89ea040c0d0818d032e14c441d8737106e1214160876f0ac626bc10f8584832f040c0e0902d0206070429787a30e3a1e343a989150f3a16bc3c787a70ede08142d28ea5032d068629e81a105cf16dc77d81028343063408187a30e3a)) (q (ReplayFast.packedGroup 6 0x2c340d48b1d07ba02b46fa8006836300945648e6d162210740458b0105362c541dc803b117e186424340a980760094564827b070a0a6c58a807305462c340548a7501fe00747368043162218641dc841d011622fc58040a984f6019405480df04f20a8c586802515920e1414d8b15006e03946ff89cf162e2c4c1db81b1023212c419f87fe8363054414d8b1515ae09b432c8b010842022c522402580d2019c6d58b0100ca352452289b5070a24ec30d862504f6019c52d8025042208545718aff0362083a254c45d0951128613d85a10b4e019c49c8211042a1282254ce51162512866e38afe890f26d41c2893b08f509b601d88bf04d9120e1778a748553198c553427b8552291413d8b11136a0a6c58a83b9070a01cc63b893a883b29144da801b05362c541dc838500e6108431386ad0d660f8c25b8bcb08ba01cc0328e2f008e326c20e42a9936a022c154427b84f611ee522808b095d09ee1c2829b162a01cc4da847b0e0a2c7413d8fd708d33f2c589427b85362c5413d838500e624e428c846916260edc1f184b70aea1c3a23dc4210d6509ee14d8b15163209ec25e8ac904fb023c13e446381c22a1a210c3850c3a24ea12bc6330d621aac12b427b96320a6c58a83bb070a1084359861d04f62c040458449853e2912210c38505362c5403983e280c700ec03186ae870f00ec4da438585362c54034836f070e2c5c1c28379161e3144588441d94ea0bbc589438785362c54034841d16360e1c5e18b0e883b0a6c4f84357936a2c4418ac38316350c261c78b1a85eb0e5c58d42ef8232047455380a11c810b7673a8aa685b3296c10a854915fd0b2e0a981511632229458642b78c12039454342a99b6e2c0214fc93b13690a6e049827d960209ee48989b484db1abc677426791d617aa0fac1c51481037606e81f5109e071413e8807033a09ea0fac0dd038a03740fa826d04ce09f440385c30c2617dc6a887ce84fb03740fa826d04ce335a13dc0dd0b9a14bc13d8abd0dde218c6aa41f583ea037475c847b1b0e2af413bc04d0497067429741f588f63ae41638cbf109d03760fa848308f63ae41ab884f0496067413d86ef0cea037413f424b9d7211ec0268d87157907d612581f504f609dc377427b909e2d4c2ea42778cea213c13f81c11aaa1f820fac84f04da0674403853d157a35540e0827f19ae0b3c33981f5153909b67a187d68497120c75c847b06ad09265aa8d0883ef1af420e41e588421dba0ecc31d0daa3ca402341d7879e2aea0e5c45d0955066e2108502832b074449a817b838e07143c241758b760a347a88bf6821b138c2e08f01181201bc12f83651d2903760e08142814f029c17740b1833a3ce2055c4531989029e15e819b18dd012e0468ea100960ecc034806d141d012e046858b1ee602ac0538467011a16b402580b10a463e4c68c830b115234dc07a40b1809602ac053846f008a105c7278ea1011a16b4058810b01b60adc78e84e51e1a16a406e85cb08b2237206ec5ad0b5216c40e085c3107a067461740db839a072c00c40b18156029c23385ad016208a42f540b18156029c7b58ced021d00160028042809702ac053846708de105c04685ad0162160c2a285011aca012c7c98d19061634dc26d80f4809708a41658079009502c605384671b7502ae04685030a8a160a053c4e50a061394280808d082e16b405585e90b06029c1eb8f9908e635c42cf85a708160abc1258fd7016238e43fc80eb074902c663182290bd202c406d8bdd0c85036e67c80651ed6076468c830b1416150c3a182d90e3d02c62d3859f049602c47b58d1901b902c65ee8bf3057a0372055c08d082e16b405583d70bd6029c7638465055e35c40588bdd01b63c4c0c485cb02ea09f42d440dd93a62c340fb8b4081b70abc16e40b1811a02ac1eb82af1b923b1c6b885ad0bd6119453c80a70a0233e420b80b104221cac60f80d702ea036c06e871b04f603bc46e40dd86de323c1d280f313a6318452740db82ea036c64783a501e603bc53d40db82ea323c1d280f30552190a058c08d01560f5c1578dc91d8e35c42d68a79014e09542ab8cf90a02098c20b827717c601cc67684b101b602c451684fb12f628a4002824900760dbc021861903ca23740758a1281b712c41b78a7f01ee27d44c980b1145a13ec4bd8a29145e001412483b9181d02c6058872705a61d0a058c72705f21a3c39f89790e8502ae0468582814f11a42318d55011a105c2d685831b76151411485490ede372405381710156346415482b70b52172c78981b68157118c6aa808d18c636ec1148c13014f0f5402284170965011604685830a8a105c1eb85011c0a01146b885ad13562932022c58307ae318c2c58045011e230473e8f98808b162c28184490b0616b4526822909120f5c26a84a1008a2f7402582ca811b0f2c2728d09062a381404683f309120fe481486e71f321d5c612408d9a1235541e58e05062a139404680a70156172406d8fbb0162027c05086e70afe05d40768841055102c62cf84e50f2202c42bf8f75021902c606e80b0821b0fdc08684e701ba14842c2410d87ee13946848d55007204342bf852115b2379c63240db814e0f2c6848e05011a355418a83f70156167c2728d65073e004c0d681af1f3e2b642c081090962036c4bf8417062a02346848d550796) (q (ReplayFast.packedGroup 6 0xe0d18e30800303bc00083a50051000658a8279161e00040778b17097e2b240c08b1902ce00dc00383d900e232ec64785c5001100060c08b19162a001c00180e1150e00041de83b7163a2c4c2b48328801315f417080bd05fd00060018279161e00dc0168009162200040aa8aa7024e39e2004c1811632059c58a800707b226d404080710472261c6978aa6800303bc58b8b1500520dbc00080090c32204c4da40098d3a18fc1ad800901a1000e58a8ac9010a060458c80ef00520dbc4da8003027e291449d826501fa18840b886b705de238c5894003936a2c5456480ef00520dbc08c8265148a000c07e4265810a24ec30d86251b39000e08c89b503022c640778b17162a00a41b7812d154e053456b86590cae187432688df0006041422e8bc9074906060778b17162a00a40c08119136a09941518ac884cb099423142a386de197471842658302046458a83bb01de2c5c25c802906de05744da82650c7e0a8c0688ac900061b620c0cb15077603bc58b84b90052060456480e1150e0a8c4da826586de0992151c15d0c7e1b2c483849b154e1174323426581020eec25c8c9683032c540778b17097200a41b789b500c71ba40a980850d661ad4031861d0cb624ec7f88181148a09945718c2b16010a6e40786210d6e1baa13dc9b50c3a203a13cc33501de0e9c014413f800e33f2077cb15005203bc0728ac9136a2a1c09f8b1107362c3c40786190d2e0a6c58c827b04f22a9a14dc80f0c421adc25e83bb0dd509ee1ec830f02da217c58942798cca203a09fc0ef15920394543829b136904964da861d024904f667e8a44824b24ec52284af19f21e62014c2a3005203bc5644029827a0494016898f0052336413c4029936a04945878b1504f62c3c58a880f0c421adc03e802916222efc234413d936a0ac40928b0f023204fc58a813d1a2e291209fc2b1136a01f419d813d827a04fc65f433b824a2c3c4da80210232001c52280470c4e187449d8cd11bc10bde30e8c6d16350ac6151802d08b50aa6276828085472c5c0928b0f136a0a7e1c687fe84330de43ff4125936a049410c8b1085371a9458a421996360e0c3ff41bb9cf22a9a0d1c6451f5904960168037199500b6059840f03762c5410c8b17005a0a7c54382a3136a02040d180c501fa1cbc0bb84410d821a6431f861f120e24ec7f886530249068e0d18b1105360c8c0dd8b1504322c5c01684b919be2c6214dc9b503762c5410c8b17005a068c5888b0f1a760a6c153c80f0c421adc319827c853f086458b81bb162a0a7c151c39313690a7e10c8b1703762c5401681a316220a8c58c84b9018a2efc14f42a399c234ec5e4429f96262c64496881b1d363ee20d1c219162e06ec58a83790ffe00b610c81bb074a08640dd83a7018a0dbc10c81bb162a001c2118429067e2a3c52289b500f624ec31086b7034600b43828b1c834726d400d88cf162e001c49c836309de068c3288b1883471efc0b38cbb00e20b840d1429b897e12e45648bd3163109f65df8b1284f70e244da421988a2109c58781bb162a103c10c8b11177e26d458983890042203c18e901a8433109c58781bb162a103c1b8831b136a008480d880e8377001c0dd821919a209e66f087fe84db0dcc3ff421983762c3c10c8b13063a103c003836f018a33f4522802706761a6c310829e8433001c1e583fb1f1a001c1e583fb037610d469d8bab086a0e8a0ddc007084e108c48681bb06de2c6c10c8ba5079608ec136810916f509b60b38b0884772c4400380710a4208e458e8511078e408210cc1bb136a0dbc003890d1622109c58b84290846103c5898219163223a42558add0a3d086618f869f02fe2b241588a448377001c01b8f190b260fec61283d1054d05fe1c080a88223241c55340a9993a24ea051cfdb162102266d7858880e703a45434025877a0eec58e8f791631001e23d8007163209f4564815305362c5425e83bb070a01cc1f186b50cb605f40448a7504fa2b24012806502320474154408985362c540038b1904fa2b2425e83bb070a01cc01181210c56011a012c02501522a9c0448a45023a047c5648a75011e028c01a87c8814709ec01280a9154e0224522811f14ea028c0038f9919210226003827b01523e64553802502320224564811b14ea028c39940a9804a046413d8065043100960548a45004a2b240478b01136a0e142508c60804b001c58c815305362c5425e8073004a05f2054c29b162a001c58c83bb04f6022c04489b516022b2401d80a905462c3417b817f117e1952054c29b162a001c58c8089159212f40398a870f2a009632c861d090d001e13d838505362c540398025159208ec0038b0f136a178401086190c36187c32586250cb6044455381bb1cc23e440be8a45096e022c5e58b0108ba0bdc0828b0d013a02a20ddc1bb08f504460038b0f070a0a6c01289b50bc2186434b826d04f62c5403280ad022239d425441bb800e2c3c1c2829b004a26d42f086190d2e09b4564827b162a019408e81bb154e2c4c056811108ba3942136c119000e2c3c14d8b15136a345c23d4007800e26d211dc151029e2c34054c2a3150d001e01280a9000e03f20ddc121090506c64ab8aa6800f09ec0128ac91cda2c4420e808b160200ec0548a87029e0a6c58a83b900e6121c30e823b15fe06ec2d380650362) (ReplayFast.packedGroup 6 0x1f4718863b16322c3c7d58ba5162211741c0895680bf11745d2404782ee000421a80f8805f020c6504027804e0c8c25b8b15000229d44da801d010200bc1b283b516360e54689402f962a26d4040800114ea007425b800706de0e6c02186190c3e188431f865b0d6e00bc1f483b5077a323c038856f163900be25b800114ea00bc58c84d71f62058c543402f800229d40b8816702da2a1c5648aa702361e52013c027161e12dc58a89b504ae2c4c22a8bbe804f2c3c58a84b7136a0e9c153401b81fe000600080270036011c543809f005e2c5402f89b5011a027202fc48f01c21362017c02f16220f340508365005e2c4402f801b004e00041968d7f131d02861f98000808f009c02380a1154e029433280bc814b017c587801b014a2c5a023c05f161e006c58b8047014b0e344da4047808e2a9c00d8b17000212dc483864917821b1c30f8441081e26d4013893b013b1ccc52240479a5e006c06680fc8043008446f402f80be2c3c00d8b17004e000425b8373005e103c247842b014a011c54384410d821a7431f86091f5a241c58c82dd1625011e000802f00be006c69d8b0f162e0dcc01384b7000e038474d8ac9154e26d4010807d0086187c32d87eb027900be00d8b17004e001c67e8a45013a001c0138cfd148a00bc58a8359000212dc0238a8701a2161c2648ac902223ad455341118e461faa023c01b162e017c5878373004e26d449d86190d3a382c58c8fa7008d0346013801b162e017c5878373000212dc67b86a317821a644838447154e040c0508a3e805f017c58783b9005e26d2065c16b16190276589817f1369017e02f8b1100362c5c4da8381013a2c544da80271236291401b893b0c32187c31f869901a2103c065809f0142044454340d180362c5c00084b70881027602f8b1100362c5c013800706f20274359861d19fa112204ec05f1622006c58b8379077226d400084b701020f8a02fc9b500be3f6c58a405f813a291402f808d80362c5c1c9893b0c421adc30f865b00ea009c00084b707c60eec1de83b716322c745898e7505b22a9c58087eb004a2b2202fc027000e04f404f8a8701422a9c0aa809700362c5c0688bc10c3e26d417a893a8037023402f801b18e22c3a00dc001136a0274522801b00ea049c58a84cf098a2b2458c812f16260f0418e811d154e04d417b86ac826b02845898027075a04ce22e8114823b04740ec412f811a017c5df412780be02344da802f076e09f204ec007004e33f2046c9b51622023458a89f1077200bc5878081004e000425b8007151e2914688893a811b017c013808d161e109c4c4408d8002133c56484c5163226d403e8b1106ee008402182b70c31017e22a8000805f000425b829a804f24e40008027148a001c0178a50804f000408c8027161e26d40468ac900be2c54093826480bf0274553812f011a2b244da8027161e00042488133162e109c1cf805e826701d408c84b7000e3f6c58883811276186c30f86250cb605f4718815116322c341e785ef19f604b657f86e1160102760468ac9136a009c5878001096e1fac32c861d184224ec093809d05ea2c5a04ec001098a2c640728a87013a38da093c49109b237c473689f0811b009c58781190002049c553846302aa00242648b19120e19043268fe708ba117c5d28b12801326d458a8b1b00360e54004405f9b760d32013c027005b01d44da40278002009c58b802d150e046425b89b51a2e2c542678ac90f2a0bdc32c402d811a009e0168a87004e26d4023caa7000212dc1c6893b0c3e196c3f580e11591009e08c804716220dcc01380091369011e0938ac9004e046400084b7008e188c31486970cb605f402f8153163237f40ee8b12805b00040138119096e011c314865b0f2a064c564402987e62efa004c93b00ea336a000c00900022b2409b8135000724e42f5400180062c3c01480090002291403b802702320dbc68289b48003002409980008013001c67e89b5148a00a41b7893b0c322c6c34e80010012000c58784af0f3234242c08b1d0cee03647eb8b1080130024016808d81ca2c5a016c08d148a00b4004812d000202345228133999a24e4667412d813e1cca046cb1b0012000c21a8029074626d45878b13063a00041b7881f127601d430c8a5b067a1a5c10884f509ee2b8c01a80e103a62b2457f811d042a0f0c5538b01163a05a412a8ca280132a1c589808d162e002401a8798811b0004014836f073a26d458880a91f5a291435184af0f322f040468c2a81df0084588803d00fa053c7ef8c6d1a7a186428886d1114a0b445864009950e00a41b7802d136a002405e86190c7e241c0dd40bd936a24ec257879918562912004c003161e0084014836f0232207c5228133025a2b24553866511bd000e000802906de00b401b839f073226d45888003150e002458980a91f5a2914351891b17820236096811080132c6c19283cb06aa023411d816501f9000e0008037005a001c04f8003064a0f2c6608355011a096468d4003800e00a400080e115920e6458889b5073e2c5c1b78b13001205a469b811900062c641e7807109660a946c54009962600a40008399162226d41b78009123602a45224009800e00a400080e115920e645888b13136a0e7c58b836f0232000c58c83cf02e201c43df84ad09660b9424687f908ed)))) (q (q (ReplayFast.packedGroup 6 0x203c30c869d11ad00a60028ac900462c540428003161e2c640a984bd005205f408c89b50712018a014c003161e09ec32c402580062c3c1b78371177e2c42011c0051592008c466802e800b000c5878023000e00a4522802507ea2c4402089b51636001403582390a422c7428880d9078e34f402c89b5184e03f46144005804600941e588b506de0fd45888003161e000453a800706523edc6568b190b0e2a9c543809b000900960018b0f000e2c544da803b0102203c30c802d16220f4c0128071065239f40b28b19154e2c341dd8baf049a09142a48b1c804b008c58a802d16220f4c7eb80e9150e000c58789b5101e18740358b15136a020401d800700622c340ad8e9d004a325445b8afe80630984044402d804601cc1dc8023005a000c58789b5101e186431f861d010200ec0038e371632131c1878329154e08e40aa8c28805b000453a809900e500a6001802906de2efc6f040298002000c53a8029154e047c4da8c6104220292014c023000229d40748a870132051c58c815d00523edc11c80310b0e00b43504031919a008a014c02301d22a1c0a38b1902ba000453a8099007a000c5878007162a002403d811900520eec58883d3177e39f41b78239183a02f2014c3710772001671b86490d4e33da001c023000229d40018a45019a2c440148b15001201ec090811f15922a9c4da89f1000a18640748a870c12051c58c4029804603341e5839f0195000e1928023006600a4001845106a9000e019800700a634ac3fd8061006238142468002806300c4011802906de0e7c58a80cd1622049436f83b9163600cc003805307aa0f5c58c810b163a144429488730ab9000e0038d2b0066000c02940318066001c0298d2b12723932014c033000e014c69583250dea0d3a011c0311632008c52283a901fe00a2018c3d5000229d40468aa70136008c5228b17000e0274587803100ae015408c8011136a32dc31d83b30c72016422e8cdc8063000453a809d161e00ac1ea808d154e008c5228b17000e0844023801100620ecc4da8ae308ba0e344ab8ac9065208e41058aff034e0824336861d01fe010a023c09d161e008c522800700a604640238ac90276000a023c00114ea2c5c0468aa7013632dc31e814d0c1e2c5404f8171008d000e1648002813b008c5228007127234ac55c8ba1151d02360118a45000e027458c808d023234e473a408d811a2c5458b809d16320f542368e05161e000453a80bb150e026465b86390d3a3ebc05040bb813a034458c409d8752023458a89b5010200a2046c023148a0ea40038939011a2c6404e8467017604646fd89b5005201fc03e8b0115920c2c1168ba91ced02ee04e846f004629140468b19162e02ec084816112362b244da86dd161d02ee0038023148a02ec029800d021d02ee0118a45011a2c641d48129159226d403e8028813b008c522808d16320f2c58b800114ea3e847028bab076604a45878b1106322b2420a83730d3d0236236816d0512005408b4023962e000453a8023013a2b2403b8121020a002458c808d154e11b45d28b0f082a034454380bb096e0c3a068c46d1239023604e8ac9020a2c640008a750242002458b809b029a011c0b8809f0c7a32dc0468b0f0cae2e943268a38813f196404f409d962e000453a89b500ea0344588838112760354553811f0c760274004805f161d03561d48101163211b45da83a902022c6423689b5162e0344588838107aa01d458a800902323e9c5d98111150d03461d48101163226d419580d501a1044625b8111163211b473a80151f8504461dc8609192d04161d48101936a01d401440ff963626d407ec07f160233e43c14029962e2c4c0008a75136a00740148651162903e60008a7502c605a40d88ac88053125c0008a75136a007400383cb00520fec1b780430c321a7431f86a91f622a1c07c890d1622161c58d823b06be052c0b785110c5a2c342a4824481f30f2c58b8001161e382c58880ff000e32b411c8569163a0f242a3855e805326d40008029174a35b407c4029962e000453a801d161e0e3402186190d3a382c0148b1081f30fcc814834d09fe1e62070cc9d0085034649d8bab0512117404e8aa6819b0e6c5df40cb805e22d4564409d800229d408f809b0c32186c3258625013a0412052c00114ea2a9c08f89b500ea007401d809b161e345c31d8b15162e23345888de10636318449d8b1b0c321a743038101034a2c742a282070dce083c57f409d800229d408f800702b2055c58c8b0d07aa37b46d7812c805f26d40528b11000229d403e80cd0c32187c34e865b005e04640908a451f42246c2368de11632182469b8a86805f001c0688b0f1636036458e8581059602745808c25005e032a068c3cb000e0c941cf828907f62c6425b8822819b01f40008a75003a2c4418a8042814b000453a8aa70136046c0a689b5003a01f405286590cae18743268043020a017c6f040a5962226d403e800114ea0074553814d02360f2c003817d096e0fec1b7839f00862c3c30c861d0d3a18fc04f890719ee2a1c0b88586811b000453a811b162e02344da409f800e30941e5809f1602325412988a2813f000453a809b029a193c082845d000e309404e8b1d013e02865d58b10813f053402083c70351027612a8261160200bc586408d800229d40a68ad7162a) (q (ReplayFast.packedGroup 6 0x22606380bf0e06273c4fb40879cba08c2042c47f08c1020616389c480f71a4c600403180623552039c8910f7901c60f082bb00e609c4807807080ef3c8c29183d10b263c6437f8c6f0aca0bca038c077015e01c203bcf230a4607841388cc3060a3424413807113160e7c2e740718a463c8c6aa81cd07a21fec16284f904b601c42a481891b7631bc24a81d70bde2e12039cf2304e213a441380a70aca3032031c56514ba359c1028b07082d01862d684e503363e4c124405d8ac620343b1858480b737a4476839b064604345a3402785822962001ca6f093e2a0c001849f1bde1224037806900da067c6f583cb0c060f4401381128007127c244805b030e017423883af0912127c02d818700ba11c416285eb0b2a18040018a3b11863dfc2a4826f120237aa02ec59f08162854300405b89123f4c2cc8bc680b308a42c2405788060c9a02ac59d1e1d014e7b2850280a313142c540479d82160a022c29d008a1ffa020c5b91c2100f62b0803d0b160fe4272850118d601042f484910912123c26584cd09862a3c023898901ee10640284045808a0e5c1c08b6280a313943738d5514d2370c2c285211f3a3a1c5c485a2808f13942808bd7022901062728d550b5a17ac02081cf0aa501161bf89ea808300f42c2858b07f2148427286e70a0231ac02290291ec2075c0b58e54807b13942d68f7519d600f475f85010ace18340c58a4c807b33ac2728d550a020114814870717aa3e7c2b385811b5e2ce2018c6bb1f3d00be7b98a68805b071c0e28786805705ec49240298e2a409c0bc80c8804f0eac0cc859f0939008e01c8351089e1b12010cf1d1ed6325200ed00115cd006e169856a800f0b5470840058922040a001c49f147609843004001936a00841b7800114ea00740038005161e0e6458a80810086188435b800308d10016010836f136a001456489390036186c013401b800229d400d8b17082a26d40018b13063a008400e836f1c2d006e010836f136a001c0018b13073a0e6c58a801b161d00863ff8023162a001c0108b0f136a0014564838d07ea2c5a013c93b148a04e405e402380422c3c4da83890ffd00860008a75136a007400383231fb60d9458a83b507b22c6401082d7162d0086003832306ca3bfc6038005159203a400383d916323f6c58a83b50a122a1c0118021095d008e4da8081163a2bfc123878b1c01008658e800707b22c644da80810a1200ec0028ac90042057c586402180da0c1c68f8221044631fc2aa4007800a2b244da800716220e040108b16800f001c0018b13162200145648939015204e452240079622000c589800114ea001c58a89b513e2007404080e0800f0014564800700062c4c588831f000229d44da80e9003a2c5c0bf8381148a017448d865f1f4a2c3a010c0e9000f2a1c58880031626000453a89b5003a0d5c0038fac8037203c0408026801300ac67b80078d461a9c5e08621112e3d7a002c387000a006c58a84bd010a000c58983c102a632f400d8009148a00845878007000a2c5425e808500062c4c1e08153004600a45708b1d0482091c5808aff00a204641f34029803627c430e801b162a02140008a7515d626d2011c01b000a2c5425e808500062c4c3598bb0800f00840038b0e8043000c589800500362c5425e8028800f0dbc00d8009148a001458a84bd010a054c00381250cb200840be401b800a054c0018b13000229d40118b0f005600b400d802f06de0e744da8b1100fa010c30e832e805f00b400280031626000453a802f148a01dc7178623070e021a017c023005e2c446f0802d000229d40118b0f005600140a98003162600c4197861d008626d2017c007127233640088cd100a6370479f401b962e000c5898023161e00141e08153003600b64da8023161e0c24011823900022c3c0028177000e00b458883cd00e200bc07a402d800229d4015805b008618640018b1307820d6469e8609150e00b458085810a222c6a017c003162605a47dc80f8805b001c11f8241161a330c58e4023804626d458d83830145008e0118aa7005a05a44da8003162600140008a75000e00ec00e807d0086186434e8087047201c41e68fad162100b6002800114ea2a1c4da801d00fa010c30c86090145008e00280031626000453a845f0059008608c8a8e803726d401d838d00fa30740104005800a05dc00d40059632001401789f11632008c0038fa2805f00bc58c4009800229d40908008806301f44da402f80461ffa014c2571369008e011836f00062c4c0028b11063e0efc020800114ea001c1cf8b15136a2c6c042801d0086049430c869d0c7e0d742888bb7161a054445f88b715fe39c40b68171154e2a1c04d811b1fbe185c067402386de000c589800516220efc020800114ea001c5878023079e26d458d807d1a7a31b4288861905961b4411c807102da05c45538a87023603ba011c005161e0dbc588800316262c54042860b0d66309c7d6400582ee000c58980071cda2c3c0028b15010a008c1b789b5101e009e31086b71f95008e0038005004e339c6ef8022804b2b7c255402387b20d941968011000e00040028e6d08b6292c7aa84ad00a605b45228543001100161ec84c51901000e0148023162a0014564800114ea00940018b11175637f422e8aa7005b255c4da4003936a008c58a8003161e) (ReplayFast.packedGroup 6 0x16bc2d680b115ca000c3dc85d30dde1a1c34480dd0bce1664723841f110a1ed443880b3016e1d243348f8f0b1901962d685af000601cc1b7806700ca01a40478093011624c438783a50742037421a8335019e1ee405885d30dde1a1c43085ad083e02cc05b8c9f0e91033e2d780dd033a01ec4b688bd11a625cc72f86ef127620b434386190d3a0c82039c5971eea01cc56980d51946165c2ca859b00160abc2c181071fae0db446e822b0aa6005c36782aa80e717945ba85e50b5a16542d585990236002c0368bdd03a205ec065818912221d8c3e58921019e3f5c03982a1125e009425e89328197179c15a802b04de09a406581890621047615a895a823716b400583ec81ab2b4c03780d480db01b40348b8c823316b42d58118822f16b42d5811712a5046643a80b10d1500ae2d685ab03a200aa08bc0c301620d4a08ac00b020f2b4c2d582bd0b5a16bc0e8892501923fd40018f35005a0b544a940d98b5a16ac0ca40d5994627b2067c5ad001607442d5858107da21640bd8921126a143c49b40c78712259a05cc8ef1cb6236a05ac99702ee0b4c0f1408989ca3acc28140038006159403b408588760222031cdd100f5000e06a80cf018e000c2e385c50b6217b407080850876018c41d847f07fa036405a85310a5e1da205ac77b0f6a2c9c5cf887717da1bf426f84e10a1602e405a867f19a5036606a80cf01c202b406385c70b2a39340c687490fce1ed405b8998810b035406385b10b2a021472688c50205021607080d50b8e021406c8ec90f4903662e380c7000603540428ec90a960362042c59d0aca15347cd80e101aa033c06385b10b2a070400285eb0382040c1d480030ba61bbc36481071086021424b8cb91d9e1c34398410783921da206ccdd31d921e82067c0c7007a031c00185bf0b8e171406788591ade1ebc539886a819f20bc2e385b101b2174c37780c70b8a16540c680cf09222e843ff89f3104212943bb40d98b8e031c2ca80d9031a12445d080cf0ec209443ff40d987ca033e11a80c78b8e035406780c701c202b406c87e6820b3acc08140d98b8e16747cd820514661e9206ac5bf1079031e2df8232815b03840a440978982175204ace63028501e629b85410ec9016e4e180d880af20ec0868a2a80ab0bac0258f20806300c402b82bb1de63c4c02a85da80af00c40708d7d008b0bac082403189ca1fec03885ad0a06140402980310bd208a4022805b00ae0a4c20480ad08e228342df8a9f0095015e2c580570a05016e0228503006208a4280858b0bd2014c3fd87b700af2e946bb4045836e140c01882290b16140403887fb073e331470a8be11082170c04a40319afa016c022803100e2140c28080571e360bac025807900e21404018804500b6015c5f987fb0b82210478d82eb0096035404ac2eb0c8612d202bc0530a0600f42d680571ae22f5c1a78f4f0b7e11e403ccb310b15016e0228031007a125465f4045808a3a2452a40458a02109466280310a06014c30284290ff621040388ec70686103c01e8211018e2d5404b8da5044e162c379871c8063014c28085ad1afa01e401885bf1e36149a018c03d0a0201e46be8f9700e212ac175805b008a1b9c0188567012a041c4c5404580e20bac02985010a06332c52b8da50c86011202dcd7d0a0201e428180530ff616b422c805b069e21047a785d70227295c6d284ae80f33c0c03c40778b0a17fc79585fc80e30874038803d00ed01c601e807082231e9c3ed81c104fe19cc33a8b9518661a445c782cf040a0bec01e84e514ba153c52b85571d56128a087c2d50d2a19f430a82f904fe07b45ec410d8a1a0682085cb7309762b6a082c04b1ca504062758e0f0ac6331474988cd055d011e0238584813736644134089887a20b203dc07b033a310c41f407b820201ec04d85b5033a310c16f88f1110d01ee04d85b5033a1754082807b1e5a2e1c268407b833a17540828435013616d42d8807b090207f42bd86f5011235b203dc09b0b62353c16684e91e5a15e451e87e914be071c5ef807a820b06742ea809b0b6a16c4621881907d6221c0918524820305141fc82a081ff074408140fd8a463e0479140f98ede355440e40ef88963bc2031c84900c61ffc78d884680c7018c40040e18aca00c2031c0e100c607046aa884280c709fc3398c3301c2018c43840e181c214742bb40e1833a08d406640db807a0faa06cc9c113f2144c50240d5873e16044738be081a30f3c50040b181621da40c686f5019f20dc06687ff01a20cdc21b85910a7610e42ea86ef0da613f40e080cf0dee1a54344818d01621da41648d270f3d034606687fd0f3a10f45ab8b92819f01343e940cd831a0334058841b0ed1033629e8b5316ae1752058c0cd0162033c4d9885b04860342058c27701a203547768ee9080602c40e4829481ab3bb406880b11e7214c406a80d91ada090c23e40d981a2031405840d5886a1d6a058c0b10319034606e8eec819f033c16f804c819f08442a840cd84960632065c2db1545031e06d872d003102f605781d4817719ac13887c7123102be00b84f3041a153c4c1855281530f6437240a3838e028a053c6db180e0e42052c0b70e41028e0e2877a8143200c21e8878813f3c9416a8e1303da05d204ec7010501026e0ce85d08133071c14285f903ee19ea046ca49045d))) (q (ReplayFast.packedGroup 6 0x64c04685070bd5023624886750d1209fc5c782131f8e134a045c00306a6013437786ed0dee19d433f869504fe022c1bd87c281170be40f688168107000c16483530106013437786f70cea1a2434a827f05f20704131808c810700247268084809b358c14b400587da01343ff80050116040c0e0808f087a1eec041902c811f040c0e080ad009a023c76487c2811f040c0e08fcc8117013404787ff000a025404b80850115025e0c880bb0a35022e0028d630dda2e54026808b1095001600487730009023e0568856800b013439e8009058a17ac00281c10ce201342e687ff011e1eb4208902c811f10ec405408b80120b1c138831714f220d2041c5410ffd01de01e881c80e713943738d09201e162c68d839f01f501a611e816b08e5019e47e87fe80a30b54308401b98861bdc34a86ed172a1bbc3448f771d4a265c2fa8c59003605641238083079218ba01fc1db055100ae19b87fe804301ec37786750209001e143818d0fb2001c081856500ee3e742ce8f70800f0084003810303821424592902c80430a1c0c6800710ae0a1c003825d050e063444c856500ee3e742ce82631f36081430b400780420a1c0c685cd005600fc003826300a223540338c6b0821019e534888c80a3008400382630b0a0a1c0c68021005600fc0288edb000e098c2e68563103a31ac446405185aa16dc3478f1500a1001e2db8f331c26001c2ab8051850e06344408287135a1a4c3788b930bda0a1c0c685cd0ede3afc3458065155a06bc081403f831a1d22015c02105aa16dc2e882ed1c421bb437b867f0d2a0be412083c905aa37940a980258106157c34686cd0c6e380401f828a804314dc2db85d10dda19fc7a3400b8b66384430986171c260f240d3866e801316540128d4f0b36179c012802b016e0fcc00483cf0042002c2ca851f197605c418982b300a2019c4574025801200ac05b83f7079e165c0b98d9715b1008601580b707ee002c012802106c21612010c06900e6002c01580b707e600242f3817302ce22bc189802100a10096039802b016e0fcc00483cf0bca166401240738b5e000a034c5af0006008405b806780560fcc00483cf06de002c2f3851f095632ec11e816d08ba0c4c02889171216032c4ab895d11ca03c408b40518b5a16ac06180cd06a5008600585850042158c6e74021801202dc1e7802b07ee019c12f8557092e002c2d685e70b5600841178051033a03440bd890512460afc4934051926a16b42d585af02f6000c028406784c22aea028ce7f005900ae033802b0ffe01441c6806880cf00ac0288073016d014601584350ffe2094458808b117900ae01588b90012002c0288e3c805702dc2d78003001200ac03383d90bca16645df84c5004900ae3ff8009092e16b42d585af069a00ac4b5806907120ddc4188969098a037404b89de80d31ffc2d685af069a25ac00485ab0172131422d40678b5a16bc1a687ff00d2019a004c0090b5a16bc1a68009011e031c3ff838f06ee002c067858512da07cc0fc893d030624d2067c00b12a1031e005894903fe259a004c0c7011e02dc00580d3019e0e7c1ce836f01d603c406a81ff0bca179c4b6896711fe002413340d5801625244a588f311c200261e28008819716bc06540d3816e0fcc2d585af01a608cc4ba40d3816e0fcc00585ab0b5e034c119894c81a707fc04740cf929e07fc4bb40cb8b5608ca063c08f0016251c0ff895a811f02dc2f285ab0b5e031c45c80d3113e032c404808f09a5032e2d585af07e608ca063c8bb018e22840ae80b701960dbc1ce839f116622c41e28cf70d462f047af89bb113d032e2d585af08b6032c2d785ab08b60fc450c8d20819716b42d783f30ffe0d3401588bc818f22b407580e303dd02e64b0896306fa22c205bc00b0b15029605287ac811f03b44564021801616b42f381ad0041022e1c5838f117101ce1e687ff18a201a2010ca0903a1002e010800b0ed100862d6821103a20082034c397071a259a033c965071e25d2015c02b1c6622ca015c37513490086033802100561ffc039897311a60bf445e8981018d0086108802b0b56008407c82110056019c3ff88d3166a22f44b3837712da33640088c38804300ac04985ad0b56008404785810056165c4ce8ecc80cf084401585ad0b56019c127808b00d23b042c08ecd011f20741f680d8811708440338073049e00ac3ff85e50b5a179c2d7893501b225cc10d8003005a256c2f18dbf01ba136448f84b7086a03c423a8c8304cd01ce01585ad0b560abc40e406980562efc707836a80cf00ac2d685af069a019c015859700e601a45df855280e700ac3ff83771156085c45340699256085c4a040679252085c49f406595ca220a015c36f00e60194033808f01260e9413a8115050e002c2d685ab03a205ec01588a7122203c407580b880cf019403985ad0b2e16542d5806900ce002c0e8817b00da24ac06587630a56022a033c06500cd022e2d5885920021c22033c00b01b101960328067033a0474034cad30b2e3dd4278406780e6267c2d780030f7216b40588ae50ba61bbc33a80671dee002c3be406780ce0cd42d780030f7216b40588ae50ba61bbc33a80dd0b2e16542cd859900d20e841ef8f09092e04640c783cb1bae3bdc3a4877b021209a408a40698b5e16b4058886080cf16bc2d680b110c2) (q (ReplayFast.packedGroup 6 0x72c2e083ef01221c2c7ed86e50b4a0054076813300a6024c0f882eb10760254552845f15e5025629a83528127006c7788e1505d62bec57e8af5097609aa048c01b1de2385417583a30006190c57a406d80362f842e18ef10062074424785c1200202342c98ec10f9900f6662801a80330044006801912360c342c540198036177401880110852123c00c8f5301ee023478c80de8033004419f806d0bd208dc00680110852307c72b801901ae03da008c42b1afe10bc704800d0022006c0478661009e17a466287c50b02024c5f080450b3a00f41b58407066500f61d1870b0a9900de2ef801a8023006c5f085c1074e0132006c01b0022003466283470b1d00360068037085d003600d8a9b0926123c0068429011a00f478c8be10b862afa046c01b17c2170402640378036004401b8cc50119023e018801a811711442028b9112b206f201cc005007102260358bfc8107076c2f9407996a22ac422f8b4c80530324813802d1fea00a4532403d9de61bca001c01b0156000a01cc04f0161000e01e803900ca00f401c8345000500f601e8535107500f6040839f0bb216c4778803100f200f447d80830fa620ec43c874905aa076c599408380960a1c3fa8899111e1d340ed817906a621f2040c065107501e62ee8079006201ee29a87a480f317743d34077800a013c216403d87e601dc44e80ef14c2290c2e180ed089a01e401e806380ca018c3e04079892e3cbc01e806500c61fcc04f889880870dbc021403586de00d2017c36f005d01ce1bb87fe80e30df43ff406987021ffa032c5390ffd018e29f87fe80c30e4c3ff4055891a20d2027c48b1069002e00580310fb1013605387fe800714d4001404b97ce006a022c58f0119000e00188548073000c42c4035800610fa017c0030889008600184428037000c41e400b80061f72003c5330ffd001620188348007001403d86ef0cea0224001400580060084038802f0042000c27280071aaa0c0c2e682bd0225000e00380210592000c13880c30286025405780bd1412013c01a820b0102061407e4003807200bc002800b106a000c00d8499008a067429b8a6b013e1f02022c00b106a000c01c801b000a1f641698e8e8073008405b800680370084108802f000a223438987ef0a6e322c7528ef50f76069c00d4003800a000c42b400b800a000c42b80050fb2001c24682d300161a0434886ef00f63104026400b85a6001c01082c9042200bc00286750d1209fc05a81fb033a14dc00587c0804300840038061008a01ec377867501120086001800507da215c3b681f50fb1000e5408003007202b400382e91dbd001e01080390206070402a80070a6e3bd2003c055000e012c081802f0382018c0ce8ef480c701c40884055800e13a4070803d12e1001e0108055015a001c0684055805e001402a88810f6a14dc173405580f61bbc33a80550b9a031c13f40558042001400387930e421f0c2b8804d805e00144d087c0809703fc02681c5009613a403180388097040c02681c51152018c7b48f21075e13940178ced01c2173401c85cb0a02012c1a08055011e119405c809b00e5013608181c1009a02b427285cd007a019403180390a020cd41a48e53009631941668f9f0aae09fc3398b950ae606e438c86fb0ef1019601e8103005e13a403c8064809b00bc01e8069033a14dc03c84e90eee1c5c02680cb1bad01a608181c1005e03846e88ee280cb070401780e11dc61bbc33a8285016633b460284e509d21ffc01c89fb1ed21214201848b1db231943cb804b1f3e0ebc0348299014214840488804809b1d6438b875f0efe1ddc16a8e82805f001401780cd01060d2c0178005019a020c032804d0206236435f404d809a0792032c04d005e07440178005009a03342e680650286022c3ec404d8cf21afc2b1802f000a033c066808309d627442a7854d040a06d41d885290696034400380c115ca01343778689171e1f4a068c0050f69033e0cb80cd894e1dbc06685c9010a158c01785250b0a123433b8102819b08941648102811b1a143ff404581c20112002c005011a2d5c03d40b188e220d2002c0cd132a13d4377807b000a404c05840cd89ea03fa065c00301b5031e0e08143038e2152062cb49168a117c557400980122e82061c0091f2502ee0048a66817300240ef40b780123932050c00919d1026e0048300812f00247f7408f801206ca042c0090bd5015e175864300ad014e5618a9708be2b0201cc00509ca17340298d55010a00e41a790291ace33947078fcf180a01c410f895e810b34240024053800a02146aa800901c200f42728d091ca6014c0258c6516aa122c0478301181a209a047ce53009600f4178809a810b00142e68071057a03846aa89ad14360bac0258ce5043e12ba002c085000a1ffc041808f011b0024046408f8a76025c050843b0a76023c74b40a180061ec479c8754812f14ec2db85d10dee1bbc0018821021e1dc2047c8210ea50236046818c800b00143e9408d9c9a02c2042c083016211ac0c64083800a1f643d280850b6e0014003808d0106031405085d30dde1a2458f82e91cd218d41678e810a0a0b0a046c8850f4a0234050804d021e1bda046c7a5010b0014003846b010700143ff8083000e1c8451b87ac81071f6400480830006022c21a843b010a1eb443687750922) (ReplayFast.packedGroup 6 0x23c00d804b0002216c036802f003e00140018efd17e207b47c3400580da00bc01280010f4d000e0118001800600040054003811e01b40008005002e000c3d240058002012c42b400385aa020a000c0010006026c00280170b72071c4084005800600040258832800701b402580030f52005c2dc81c700062044050400389ba14d40e3801d14e60ffc20081db038e14d42de84dd0672104c14182030a5a19cc01d86670d021b5c10088f71f8a0a4466985150a2e01fc610815b03560f1c6814001809601b40148009000212dc00181cb00720224049802f016e20ec002801703d2010413184b4800b13a4002800e800700240008093016e028c56a800d0152001c2cf80030855002604a80a9014e0134054800d0b3e10ac00084b701260f8400180b7000f042c5b84001816e024c0008013001220ec008808f000d0046004840f091e0204030808b002a13240084015801202040134011802201dc2198bcd00be006400a8b6716de117c55a401982c20cc200ac0210d8218fc00a806916c22a347d88a7c802b27a44c88fb11319004e047807300260004049883b06d6001c0408015000627ac5b8806916c5001e3d9887f000e21e2009c00116721ecc43f808f00e621e441d800789ba001c00985fa8003000400c8b39106d006605180188003024c051800d081e02a42cf843108560004008800316e22a444f58adb006a01f40a786c1005a18fc7c44029812a0062013c08b006100960e3802517e1007e02e801f002e214a00fc017012e007c012c2d5002e26140e3809f0ce6014476b83c90cfe054c1208024804701743e0401f802e01743d3401780da004c00b808f00f5005e00985590ab614242f685570046005c7eb88e70159005e056859f009e14242ab8017001a10b400c8001003e009c5628a85136201f46114027811e074402c8084803f013c00680ad0b3e10b4015833f011e2cf405d86611fea021c02b4017815a16740278557011e142400b803700523fd41d1805b003e009c1aa83250a99009e01d858307de16140198c1f004e052c03a8042806f013c04782e30d8a011200bc04f03ce005c0248044804717b4049850911f2008c80082d3021900ae05180ab001a3cda014cae70a262bda011c06d0026028200ec40d04fd004e0ed8013004600ba009c55700260844014808f0b0a0a1c28481d1015e011c7ba81db0b3a0074056806480530b542fb80138ab2156c2ab801305aa3d1c34186931d6e0be2009c08f00520a1c0ed85b90a1217b404889d103ce02c447b809d0d0219d4344827f002629b416181c3041205547ea866c80270a1c2f6827f0386024c53680b1051e00ac54480130c5e2b2c03e89b68057056461d4029811e0262011c2d50b720a344ca86808033004400680790859000607180008027039c000401181da0002004c00101e600f2000c06d006e013c0298009006e004c0008d8b01d203940468095011e00440a0802b0032018a008c79910ca12ba004c053006e013c05c803f011e019c03581d105c600242578055006e023c01182730052348c20389a9002204ac09880f480d702e4047879900cf07a40f3806f0b26005c6648066807f00dc04a808f017203740298071014a018c0258829107600fc032806b110900fe017803f1075018e06e882900c601ac3da40a580e2014c05980b50057000400c8829014a018c0158b4b1ae61e6205ac0b903d202d407a4071809e00da021cc1d0085018600688d0806301c401880610432278a038c9e516ba01a45b4403193ce01c45af400b8062002a02bc03100ad011e01880468037040400d40bb91f6006a05ccd830035017602e801a8047008c00d40b78062190a05ac031144d02c60188352815f00c406440ad97e6006a055c5d9003502a65f0801a814f170400d40a3889e006a050c0310f19026e01887d0813300c4388409780621f6a049c03105d50246018875c8103112c00d404f88b2006a01cccc7003500be01887d2805b010c6d0802e800b006c0478095009e020401c89d10bba006c0278005085601dc0598cc5005a3f4401882eb066a0e9425a800306a62894156403980ee02fc02780051536006c0278005010200e42d085d88073006c1068cc1017617042e18e65037e08a465f402d8036013c002842b067e33140548fd70071003e018801b009e001404a842b067e01dc01681d1006e0ae40768cc5001e3c74372809111b9003e00d8cc5009e1ae4002842b0f9a003c04b80030112024c562409588a6006a046c4570035022e0068c071191020604588ce80f338ec00d40738156006a036cd7d003500c600d82bb003600c400d8f1300a60784051808103c20744578406b80560262033c36700cd003e00d80310b12097c11581eb074a0e840078017089e0d52029cddf0035004600880c480530da4033401383d2079c035801301bd00660ed883a802b005400c89e3053e2d7a00cc26d00e6279a00acb5b13c201a45ac40118df201cc03c400d803600645f0859f002a00442f48031001a170c2e09001092600a448d8fdb0f8a160400d8e151de2015a00cc01b17c2167c00a800d002200c4249848f1de233240ea808d0de60062014c01b17c217040144015803601b45f085c30b8240040278493091e0054014c583074a0f6c46e401580362f842e18ef11c2a177c01881d10052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23138 : (runProg 6 (evenMask 217) (s23138,get4 s23138 0) p23138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h64 h68 h76 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R (R (R (R Z4518 u38 38) u43 43) u102 102) u107 107)
  have u5 := (R (R (R (R Z4519 u38 38) u43 43) u102 102) u107 107)
  have u69 := (R (R (R (R Z4520 u38 38) u43 43) u102 102) u107 107)
  have u26 := (R (R (R (R (R Z5364 u38 38) u43 43) u90 90) u102 102) u107 107)
  have u29 := (R (R (R (R (R Z5533 u38 38) u43 43) u93 93) u102 102) u107 107)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5655 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z6879 u68 68) u116 116),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u57 Z2093 57),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z341 7),(R (R Z5802 u43 43) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z7185,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2358 62),Z3574⟩,⟨⟨Z599,Z6230,Z599,Z599⟩,⟨Z1634,(R Z7578 u28 28),Z1634,Z1634⟩,(R (R Z2607 u116 116) u118 118),Z3875⟩,⟨⟨(R Z783 u12 12),(R Z6720 u68 68),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1827,(R Z7813 u116 116),Z1827,Z1827⟩,(R u120 Z2914 120),Z5297⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5697,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1104,Z6897,Z1104,Z1104⟩,Z2164,Z3359⟩,⟨⟨(R u65 Z418 65),(R Z5962 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z7302,Z1378,Z1378⟩,Z2431,Z3645⟩,⟨⟨Z663,Z6350,Z663,Z663⟩,⟨(R u1 Z1674 1),Z7601,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2657,Z4960⟩,⟨⟨Z804,(R Z6780 u68 68),Z804,Z804⟩,(R (R Z1867 u68 68) u116 116),(R u121 Z2957 121),(R (R Z5456 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5725 u38 38) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z6955,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2264 u12 12) u43 43),Z3424⟩,⟨⟨Z473,Z6030,Z473,Z473⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z7405,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R Z2475 u64 64),Z3725⟩,⟨⟨Z699,Z6466,Z699,Z699⟩,⟨Z1741,(R (R Z7739 u28 28) u116 116),Z1741,Z1741⟩,(R u20 Z2686 20),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨Z864,(R (R Z6816 u68 68) u116 116),Z864,Z864⟩,(R u7 Z1992 7),(R u121 Z3046 121),Z5494⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5755 u43 43) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z7061,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2316 u61 61),Z3501⟩,⟨⟨(R u76 Z573 76),Z6126,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1588,Z7490,Z1588,Z1588⟩,(R u57 Z2522 57),Z3823⟩,⟨⟨(R u71 Z733 71),Z6602,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1791 u43 43),Z7779,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2850 u56 56),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨Z961,(R Z6848 u68 68),Z961,Z961⟩,Z2035,(R u62 Z3191 62),(R (R Z5608 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5663 u43 43) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1046 u5 5) u53 53),Z6885,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,(R u121 Z2126 121),Z3319⟩,⟨⟨(R u71 Z362 71),(R (R Z5816 u43 43) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z7218,Z1358,Z1358⟩,(R u126 Z2377 126),Z3591⟩,⟨⟨Z629,(R Z6254 u28 28),Z629,Z629⟩,⟨Z1643,Z7585,Z1643,Z1643⟩,Z2613,Z3881⟩,⟨⟨(R u76 Z790 76),(R Z6735 u68 68),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1831,(R Z7838 u116 116),Z1831,Z1831⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),Z5306⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5708 u38 38) u43 43) u102 102) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,Z6919,Z1113,Z1113⟩,Z2180,Z3376⟩,⟨⟨(R u65 Z427 65),(R Z5978 u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z7328,Z1388,Z1388⟩,Z2443,Z3661⟩,⟨⟨Z680,Z6370,Z680,Z680⟩,⟨(R u65 Z1695 65),(R Z7625 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2662 u116 116),Z4989⟩,⟨⟨(R u1 Z823 1),(R Z6795 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1871,(R (R u121 Z2964 121) u125 125),(R (R Z5463 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5731 u38 38) u102 102),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u7 Z1146 7),Z6978,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2279,Z3430⟩,⟨⟨Z484,(R Z6062 u28 28),Z484,Z484⟩,⟨(R u126 Z1546 126),(R Z7413 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2489,Z3735⟩,⟨⟨Z704,Z6502,Z704,Z704⟩,⟨Z1754,(R Z7745 u28 28),Z1754,Z1754⟩,(R u117 Z2761 117),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R u26 Z882 26),(R Z6830 u68 68),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u7 Z1997 7),(R u121 Z3059 121),(R (R Z5589 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5774,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R Z7072 u28 28),Z1210,Z1210⟩,Z2332,Z3512⟩,⟨⟨(R u76 Z579 76),Z6150,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1600 u93 93),Z7508,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2542 121),Z3833⟩,⟨⟨(R u71 Z742 71),Z6634,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7787,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u120 (R u117 Z2855 117) 120),(R (R (R (R Z5259 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6853 u68 68),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R Z2055 u56 56),(R u126 Z3209 126),(R (R Z5620 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5673 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z6889,Z1076,Z1076⟩,Z2143,Z3333⟩,⟨⟨(R u71 Z369 71),Z5845,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z7263 u116 116),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,(R u126 Z2390 126),Z3615⟩,⟨⟨(R Z647 u69 69),Z6294,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1655 u128 128),(R Z7590 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2623,Z4445⟩,⟨⟨(R u76 Z796 76),(R Z6755 u68 68),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1835,(R u57 Z2945 57),Z5436⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5715 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1125 u118 118),Z6927,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2187,Z3385⟩,⟨⟨Z436,(R Z5998 u68 68),Z436,Z436⟩,⟨Z1392,(R Z7355 u28 28),Z1392,Z1392⟩,Z2451,Z3690⟩,⟨⟨Z685,Z6386,Z685,Z685⟩,⟨(R u65 Z1704 65),Z7668,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2668,Z4996⟩,⟨⟨(R u65 Z845 65),(R (R Z6804 u68 68) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u117 Z1914 117),Z3018,Z5472⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5737 u38 38) u102 102),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1161 71),(R Z6998 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u76 Z2283 76),Z3449⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z6090,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u29 Z1555 29),(R Z7442 u116 116),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2501 u128 128),Z3763⟩,⟨⟨(R u7 Z713 7),(R Z6526 u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1761 u102 102),(R Z7751 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z5056⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z6837 u68 68) u116 116),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2013 71),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5598 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5790 u43 43) u107 107),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u120 Z1223 120),Z7078,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2342 u125 125),Z3531⟩,⟨⟨(R u76 Z588 76),Z6182,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1604,(R (R Z7529 u28 28) u116 116),Z1604,Z1604⟩,(R u121 (R u117 Z2550 117) 121),Z3860⟩,⟨⟨(R u71 Z749 71),Z6678,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R Z7792 u116 116),Z1819,Z1819⟩,(R u120 Z2859 120),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R u20 Z974 20),(R Z6859 u68 68),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u120 Z2064 120),(R (R Z3232 u61 61) u64 64),Z5637⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5679 u43 43) u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1088,Z6893,Z1088,Z1088⟩,(R Z2157 u58 58),Z3351⟩,⟨⟨(R u1 Z389 1),Z5856,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,Z7294,Z1374,Z1374⟩,Z2404,Z3633⟩,⟨⟨Z652,Z6318,Z652,Z652⟩,⟨Z1659,(R Z7594 u28 28),Z1659,Z1659⟩,Z2651,Z4936⟩,⟨⟨Z800,(R Z6764 u68 68),Z800,Z800⟩,Z1845,(R u121 Z2952 121),Z5448⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5719 u38 38) u43 43) u102 102) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,Z6937,Z1129,Z1129⟩,Z2254,Z3412⟩,⟨⟨(R u26 Z460 26),(R Z6014 u68 68),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u76 Z1430 76),Z7378,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2459,Z3708⟩,⟨⟨Z692,(R Z6410 u28 28),Z692,Z692⟩,⟨Z1732,(R Z7703 u116 116),Z1732,Z1732⟩,(R u20 Z2676 20),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u65 Z853 65),(R Z6811 u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1984 7),(R u57 Z3029 57),(R (R Z5480 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5745 u38 38) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z7036 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u76 Z2288 76),Z3471⟩,⟨⟨(R u76 Z522 76),Z6110,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u29 Z1566 29),Z7458,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2506 u128 128),Z3792⟩,⟨⟨(R u7 Z720 7),(R Z6554 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z7769,Z1765,Z1765⟩,Z2842,Z5217⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6842 u28 28) u68 68),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u71 Z2021 71),(R (R Z3118 u116 116) u128 128),(R (R Z5602 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5796 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z7126 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2347 u125 125),Z3568⟩,⟨⟨(R u76 Z595 76),Z6214,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7559 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2581 u58 58),Z3866⟩,⟨⟨Z774,(R Z6713 u68 68),Z774,Z774⟩,⟨Z1823,Z7799,Z1823,Z1823⟩,(R u117 Z2864 117),Z5276⟩,⟨⟨(R u20 Z982 20),(R (R Z6867 u68 68) u116 116),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u120 Z2076 120),Z3255,Z5646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5657 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z6881 u68 68) u116 116),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,(R u121 Z2115 121),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z5805 u43 43) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z7200 u116 116),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R u62 Z2360 62),Z3575⟩,⟨⟨(R u29 Z609 29),Z6234,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1637,Z7579,Z1637,Z1637⟩,(R (R Z2608 u116 116) u118 118),Z3876⟩,⟨⟨(R u76 Z785 76),(R (R Z6729 u68 68) u116 116),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1828,Z7823,Z1828,Z1828⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z5298⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5700,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z6898,Z1105,Z1105⟩,Z2171,Z3372⟩,⟨⟨(R u65 Z421 65),(R Z5966 u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,Z7303,Z1379,Z1379⟩,Z2435,Z3647⟩,⟨⟨Z665,Z6354,Z665,Z665⟩,⟨(R u65 Z1689 65),(R Z7603 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2658,Z4965⟩,⟨⟨Z808,(R Z6782 u68 68),Z808,Z808⟩,(R (R Z1868 u68 68) u116 116),(R u121 Z2961 121),(R (R Z5457 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5726 u38 38) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1141 7),Z6960,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2265 u12 12) u43 43),Z3425⟩,⟨⟨(R u76 Z477 76),Z6038,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z7408,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,Z2482,Z3727⟩,⟨⟨Z700,Z6478,Z700,Z700⟩,⟨Z1746,(R Z7741 u28 28),Z1746,Z1746⟩,(R Z2687 u56 56),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z6817 u68 68),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,(R u7 Z1993 7),(R u121 Z3048 121),Z5498⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z5756 u43 43) u107 107),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1182,Z7063,Z1182,Z1182⟩,Z2323,Z3503⟩,⟨⟨(R u76 Z575 76),(R Z6130 u28 28),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1589,(R Z7491 u28 28),Z1589,Z1589⟩,(R u121 Z2535 121),Z3824⟩,⟨⟨(R u71 Z736 71),Z6610,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1797,(R Z7780 u116 116),Z1797,Z1797⟩,(R u120 (R u117 Z2852 117) 120),Z5252⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6849 u68 68),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R Z2052 u38 38),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5615⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5666,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u117 Z1053 117),Z6886,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u121 Z2128 121),Z3323⟩,⟨⟨(R u71 Z363 71),Z5831,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z7246 u116 116),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,(R u126 Z2380 126),Z3593⟩,⟨⟨Z632,Z6258,Z632,Z632⟩,⟨Z1646,(R Z7586 u116 116),Z1646,Z1646⟩,Z2617,Z3882⟩,⟨⟨(R u76 Z791 76),(R Z6737 u68 68),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1832,(R Z7844 u116 116),Z1832,Z1832⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z5312⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5709 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z6922 u28 28),Z1114,Z1114⟩,Z2183,Z3380⟩,⟨⟨(R u65 Z428 65),(R Z5982 u68 68),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z7349,Z1389,Z1389⟩,(R Z2448 u107 107),Z3663⟩,⟨⟨Z682,Z6374,Z682,Z682⟩,⟨(R u65 Z1698 65),(R Z7628 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2663 u116 116),Z4990⟩,⟨⟨(R Z833 u25 25),(R (R Z6796 u28 28) u68 68),(R Z833 u25 25),(R Z833 u25 25)⟩,(R (R (R Z1894 u5 5) u38 38) u53 53),(R u126 (R u121 Z2992 121) 126),(R (R Z5464 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R (R Z5732 u38 38) u102 102),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨(R u7 Z1148 7),Z6988,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2280,Z3441⟩,⟨⟨(R Z491 u90 90),Z6070,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1547 u90 90) u93 93),Z7414,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2491,Z3750⟩,⟨⟨Z705,Z6506,Z705,Z705⟩,⟨Z1758,(R (R Z7746 u28 28) u116 116),Z1758,Z1758⟩,(R u117 Z2764 117),(R (R Z5027 u43 43) u107 107)⟩,⟨⟨Z897,(R Z6832 u68 68),Z897,Z897⟩,(R u71 Z2007 71),(R Z3069 u107 107),Z5592⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5777,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),Z7073,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2334,Z3519⟩,⟨⟨(R u76 Z582 76),(R Z6162 u116 116),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1601 u93 93),(R Z7512 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u121 (R u117 Z2544 117) 121),Z3854⟩,⟨⟨(R u71 Z745 71),Z6638,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7788,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u120 Z2856 120),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R Z969 u67 67),(R (R Z6854 u68 68) u116 116),(R Z969 u67 67),(R Z969 u67 67)⟩,(R (R Z2056 u38 38) u56 56),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z5623 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5674 u43 43) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z6890,Z1077,Z1077⟩,Z2145,Z3337⟩,⟨⟨(R u71 Z370 71),Z5846,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,(R Z7276 u116 116),Z1369,Z1369⟩,(R u126 Z2393 126),Z3616⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6298,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R Z1656 u128 128),(R Z7591 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2632,Z4649⟩,⟨⟨(R u76 Z797 76),(R Z6757 u68 68),(R u76 Z797 76),(R u76 Z797 76)⟩,Z1836,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5437⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5716 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u118 118),Z6928,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2188,Z3386⟩,⟨⟨Z440,(R Z6002 u68 68),Z440,Z440⟩,⟨Z1393,(R Z7359 u28 28),Z1393,Z1393⟩,(R Z2452 u107 107),Z3691⟩,⟨⟨Z689,Z6390,Z689,Z689⟩,⟨Z1706,(R Z7683 u116 116),Z1706,Z1706⟩,Z2669,Z5000⟩,⟨⟨(R u65 Z847 65),(R Z6807 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1919 u69 69) u102 102),(R u57 Z3019 57),(R (R Z5474 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5738 u38 38) u102 102),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u71 Z1163 71),(R Z7020 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u76 Z2284 76),Z3454⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z6094 u116 116),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u29 Z1557 29),(R Z7450 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2503 u128 128),Z3776⟩,⟨⟨(R u7 Z714 7),(R Z6534 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1762,(R (R Z7752 u28 28) u116 116),Z1762,Z1762⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R Z913 u84 84),(R (R Z6839 u28 28) u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2016 71),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R (R Z5599 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨Z334,(R (R Z5791 u43 43) u107 107),Z334,Z334⟩,⟨(R u120 Z1224 120),Z7096,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2344 u125 125),Z3563⟩,⟨⟨(R u76 Z591 76),Z6190,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1605 u93 93),Z7533,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u121 (R u117 Z2551 117) 121),Z3861⟩,⟨⟨(R u71 Z751 71),(R Z6682 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R Z7794 u116 116),Z1820,Z1820⟩,(R u120 Z2860 120),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u20 Z976 20),(R (R Z6861 u68 68) u116 116),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u120 Z2073 120),(R (R Z3233 u61 61) u64 64),Z5638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z6894,Z1095,Z1095⟩,(R Z2159 u58 58),Z3352⟩,⟨⟨(R u1 Z392 1),Z5868,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R Z7297 u28 28),Z1375,Z1375⟩,(R Z2423 u43 43),Z3641⟩,⟨⟨Z653,Z6330,Z653,Z653⟩,⟨(R u1 Z1663 1),(R (R Z7595 u28 28) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2652,Z4953⟩,⟨⟨(R u76 Z801 76),(R (R Z6769 u28 28) u68 68),(R u76 Z801 76),(R u76 Z801 76)⟩,Z1846,(R u121 Z2953 121),Z5449⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z5720 u38 38) u43 43) u102 102) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z6939,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2256,Z3413⟩,⟨⟨(R Z462 u12 12),(R Z6018 u68 68),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1439 76),(R Z7381 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2461,Z3710⟩,⟨⟨Z693,Z6434,Z693,Z693⟩,⟨(R Z1734 u38 38),(R Z7716 u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2680,(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u65 Z854 65),(R Z6813 u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1986 7),(R u57 Z3031 57),Z5488⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5746 u38 38) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z7055,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2289 u107 107),Z3472⟩,⟨⟨(R u76 Z525 76),Z6114,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1584,(R Z7459 u116 116),Z1584,Z1584⟩,Z2507,Z3799⟩,⟨⟨(R u7 Z722 7),(R (R Z6562 u28 28) u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u43 43),Z7772,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2843,(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u20 Z926 20),(R (R Z6843 u28 28) u68 68),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u71 Z2022 71),(R (R Z3119 u116 116) u128 128),(R (R Z5603 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5797 u43 43) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z7128 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2348,Z3569⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z6218,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7562 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2582 u58 58),Z3868⟩,⟨⟨(R Z779 u12 12),(R Z6715 u68 68),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1824,(R Z7801 u116 116),Z1824,Z1824⟩,(R u117 Z2865 117),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u20 Z983 20),(R Z6868 u68 68),(R u20 Z983 20),(R u20 Z983 20)⟩,(R Z2078 u102 102),Z3257,Z5652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5658 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z6883 u68 68) u116 116),Z1023,Z1023⟩,(R u121 Z2117 121),(R Z3263 u125 125)⟩,⟨⟨(R u7 Z343 7),(R (R Z5806 u43 43) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7213 u116 116),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2364 62),Z3579⟩,⟨⟨(R Z621 u5 5),Z6238,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1638,Z7581,Z1638,Z1638⟩,(R Z2611 u118 118),Z3877⟩,⟨⟨Z787,(R Z6732 u68 68),Z787,Z787⟩,⟨Z1829,(R Z7825 u116 116),Z1829,Z1829⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z5301⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5701,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R Z6899 u116 116),Z1107,Z1107⟩,Z2173,Z3373⟩,⟨⟨(R u65 Z422 65),(R Z5970 u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,Z7311,Z1381,Z1381⟩,Z2437,Z3649⟩,⟨⟨(R Z673 u30 30),(R Z6362 u28 28),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1692 65),Z7604,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2660 u116 116),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z811,(R (R Z6791 u68 68) u116 116),Z811,Z811⟩,(R (R Z1869 u68 68) u116 116),(R u121 Z2962 121),(R (R Z5458 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5727 u38 38) u102 102),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u7 Z1143 7),(R Z6961 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2266 u12 12) u43 43),Z3427⟩,⟨⟨(R u76 Z479 76),Z6042,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1541 126),(R Z7409 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2485,Z3729⟩,⟨⟨Z701,(R Z6486 u116 116),Z701,Z701⟩,⟨Z1752,(R Z7742 u28 28),Z1752,Z1752⟩,(R u117 Z2757 117),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z6822 u68 68),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u7 Z1995 7),(R u121 Z3055 121),Z5502⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5759 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1187 20),Z7064,(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2326,Z3505⟩,⟨⟨(R u76 Z576 76),Z6134,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1597,Z7498,Z1597,Z1597⟩,(R u121 (R u117 Z2538 117) 121),Z3825⟩,⟨⟨(R u71 Z739 71),Z6614,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7781,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u120 (R u117 Z2853 117) 120),Z5253⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6851 u68 68),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R (R Z2053 u38 38) u56 56),(R u126 Z3205 126),Z5616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5667,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),Z6887,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2131 u107 107),Z3324⟩,⟨⟨(R u71 Z364 71),Z5838,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1363 u25 25) u28 28),Z7258,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R u126 Z2384 126),Z3613⟩,⟨⟨Z638,Z6278,Z638,Z638⟩,⟨Z1649,(R Z7588 u28 28),Z1649,Z1649⟩,Z2619,Z3883⟩,⟨⟨Z794,(R Z6739 u68 68),Z794,Z794⟩,Z1833,(R u57 Z2939 57),(R (R Z5432 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5710 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,Z6923,Z1116,Z1116⟩,Z2185,Z3382⟩,⟨⟨(R u65 Z430 65),(R (R Z5990 u28 28) u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R Z7353 u28 28),Z1390,Z1390⟩,(R Z2449 u107 107),Z3665⟩,⟨⟨Z683,Z6378,Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z7630 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2664 u116 116),(R (R Z4993 u43 43) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z6798 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1897 u5 5) u53 53),(R u126 (R u121 Z2996 121) 126),Z5467⟩⟩,⟨⟨⟨Z287,(R (R Z5733 u38 38) u102 102),Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z6990 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u76 Z2281 76),Z3443⟩,⟨⟨Z493,Z6078,Z493,Z493⟩,⟨Z1553,Z7418,Z1553,Z1553⟩,Z2495,Z3756⟩,⟨⟨(R u7 Z707 7),Z6518,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1759 u102 102),(R Z7748 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z5046⟩,⟨⟨Z909,(R Z6835 u68 68),Z909,Z909⟩,(R u71 Z2010 71),Z3071,Z5593⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5778,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1217 120),Z7075,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2336,Z3521⟩,⟨⟨(R u76 Z584 76),Z6170,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1602 u93 93),Z7518,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u121 Z2547 121),Z3858⟩,⟨⟨(R u71 Z746 71),(R Z6646 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7789 u116 116),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u120 Z2857 120),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R u20 Z971 20),(R Z6856 u68 68),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2061,Z3211,(R (R Z5624 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5675 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z6891 u28 28),Z1079,Z1079⟩,Z2151,Z3339⟩,⟨⟨(R Z386 u68 68),Z5852,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1372,(R Z7285 u116 116),Z1372,Z1372⟩,(R Z2396 u102 102),Z3619⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z6310 u28 28),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1657 u128 128),(R Z7592 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2635,Z4931⟩,⟨⟨Z798,(R Z6759 u68 68),Z798,Z798⟩,Z1837,(R u121 Z2949 121),Z5438⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5717 u38 38) u43 43) u102 102) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u118 118),Z6933,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2242,Z3388⟩,⟨⟨(R u26 Z450 26),(R Z6006 u68 68),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u76 Z1426 76),Z7366,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2453 u107 107),Z3692⟩,⟨⟨Z690,(R Z6394 u116 116),Z690,Z690⟩,⟨Z1712,(R (R Z7695 u28 28) u116 116),Z1712,Z1712⟩,(R u20 Z2670 20),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u65 Z849 65),(R (R Z6808 u28 28) u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1977,(R u57 Z3020 57),(R (R Z5475 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z5741 u38 38) u102 102),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u71 Z1165 71),(R Z7029 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u76 Z2286 76),Z3469⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z6098,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1560,Z7456,Z1560,Z1560⟩,(R Z2504 u128 128),Z3780⟩,⟨⟨(R u7 Z716 7),(R Z6538 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u102 102),(R Z7753 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u62 Z2790 62),Z5212⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z6840 u28 28) u68 68),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2018 71),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5794 u43 43) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1228 120),(R Z7097 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2345 u125 125),Z3564⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z6194 u28 28),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1606,(R Z7537 u116 116),Z1606,Z1606⟩,Z2560,Z3863⟩,⟨⟨Z754,(R Z6694 u116 116),Z754,Z754⟩,⟨Z1821,(R Z7796 u116 116),Z1821,Z1821⟩,(R u117 Z2862 117),Z5271⟩,⟨⟨(R u20 Z977 20),(R Z6864 u68 68),(R u20 Z977 20),(R u20 Z977 20)⟩,Z2074,(R (R Z3234 u61 61) u64 64),Z5642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5693,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1098 u30 30),Z6895,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2161 u58 58),Z3353⟩,⟨⟨(R u1 Z398 1),(R Z5954 u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,Z7298,Z1376,Z1376⟩,Z2429,Z3642⟩,⟨⟨Z654,Z6338,Z654,Z654⟩,⟨(R u1 Z1666 1),(R Z7596 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2655,(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R u76 Z802 76),(R Z6772 u68 68),(R u76 Z802 76),(R u76 Z802 76)⟩,Z1849,(R u121 Z2955 121),(R (R Z5454 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z5723 u38 38) u43 43) u102 102) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z6941,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2259,Z3415⟩,⟨⟨(R u76 Z467 76),(R (R Z6022 u68 68) u116 116),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7390 u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2463,Z3713⟩,⟨⟨Z695,(R Z6442 u116 116),Z695,Z695⟩,⟨(R Z1735 u38 38),(R Z7728 u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u20 Z2681 20),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u65 Z856 65),(R Z6814 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1987 7),(R u57 Z3033 57),Z5492⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5752 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z7058 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2295,Z3475⟩,⟨⟨Z531,Z6118,Z531,Z531⟩,⟨Z1585,(R Z7472 u116 116),Z1585,Z1585⟩,(R u57 Z2509 57),Z3818⟩,⟨⟨(R u7 Z723 7),Z6586,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z7777,Z1788,Z1788⟩,(R (R Z2846 u53 53) u56 56),Z5241⟩,⟨⟨Z943,(R (R Z6845 u28 28) u68 68),Z943,Z943⟩,(R u71 Z2023 71),(R Z3120 u128 128),(R (R Z5606 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5800 u43 43) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z7138,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u62 Z2351 62),Z3570⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z6222,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7564 u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2584 u58 58),Z3873⟩,⟨⟨(R Z780 u12 12),(R Z6716 u68 68),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1825,Z7808,Z1825,Z1825⟩,Z2868,Z5292⟩,⟨⟨(R u20 Z986 20),(R Z6874 u68 68),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u57 Z2089 57),(R (R Z3258 u125 125) u128 128),(R (R Z5653 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5662 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u29 Z1028 29),Z6884,(R u29 Z1028 29),(R u29 Z1028 29)⟩,(R u121 Z2119 121),Z3317⟩,⟨⟨(R u7 Z344 7),(R (R Z5810 u43 43) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z7217 u28 28),Z1341,Z1341⟩,(R u62 Z2367 62),Z3589⟩,⟨⟨Z626,Z6242,Z626,Z626⟩,⟨Z1640,Z7584,Z1640,Z1640⟩,(R (R Z2612 u116 116) u118 118),Z3880⟩,⟨⟨Z788,(R Z6733 u68 68),Z788,Z788⟩,⟨Z1830,(R Z7828 u116 116),Z1830,Z1830⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),Z5302⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z6900,Z1108,Z1108⟩,Z2177,Z3375⟩,⟨⟨(R u65 Z424 65),(R Z5974 u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,(R Z7322 u28 28),Z1386,Z1386⟩,Z2441,Z3651⟩,⟨⟨Z679,Z6366,Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z7616 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2661 u116 116),(R (R Z4982 u43 43) u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z6793 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1870 u68 68) u116 116),(R u121 Z2963 121),(R (R Z5459 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5730 u38 38) u102 102),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u7 Z1145 7),(R Z6969 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2267 u12 12) u43 43),Z3428⟩,⟨⟨(R u76 Z481 76),Z6046,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1542 126),Z7412,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2487,Z3732⟩,⟨⟨Z702,(R Z6494 u28 28),Z702,Z702⟩,⟨Z1753,(R Z7743 u28 28),Z1753,Z1753⟩,(R u117 Z2758 117),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z6829 u28 28) u68 68),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u7 Z1996 7),(R u121 Z3057 121),Z5508⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5760 u43 43) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1193 20),Z7069,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2330,Z3509⟩,⟨⟨(R u76 Z578 76),Z6138,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1598,(R Z7499 u116 116),Z1598,Z1598⟩,(R u121 Z2541 121),Z3830⟩,⟨⟨(R u71 Z740 71),(R Z6622 u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1814 u67 67),Z7783,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u120 (R u117 Z2854 117) 120),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6852 u68 68),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R (R Z2054 u38 38) u56 56),(R u126 Z3206 126),(R (R Z5619 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1070 u69 69) u93 93),Z6888,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2136,Z3326⟩,⟨⟨(R u71 Z368 71),Z5842,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1364 u25 25) u28 28),Z7262,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R u126 Z2386 126),Z3614⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6286 u116 116),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R Z1654 u128 128),(R Z7589 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2620,Z3886⟩,⟨⟨(R u76 Z795 76),(R (R Z6746 u68 68) u116 116),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1834,(R u57 Z2940 57),(R (R Z5434 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5711 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u118 118),Z6925,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2186,Z3384⟩,⟨⟨(R u65 Z431 65),(R Z5994 u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R Z7354 u28 28),Z1391,Z1391⟩,(R Z2450 u107 107),Z3689⟩,⟨⟨Z684,Z6382,Z684,Z684⟩,⟨(R u65 Z1703 65),Z7639,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2665,Z4995⟩,⟨⟨(R u65 Z843 65),(R Z6803 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u117 Z1911 117),(R u126 (R u121 Z2997 121) 126),Z5471⟩⟩,⟨⟨⟨Z290,(R (R Z5736 u38 38) u102 102),Z290,Z290⟩,⟨(R u71 Z1158 71),(R Z6992 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2282,Z3445⟩,⟨⟨(R Z514 u12 12),Z6082,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u29 Z1554 29),(R Z7421 u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2498,Z3760⟩,⟨⟨(R u7 Z710 7),Z6522,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u102 102),(R Z7749 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z5050⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6836 u68 68),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2012 71),(R (R Z3092 u58 58) u64 64),Z5597⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5788,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,Z7077,Z1222,Z1222⟩,Z2339,Z3525⟩,⟨⟨(R u76 Z585 76),Z6178,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1603 u93 93),(R Z7520 u116 116),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u121 Z2548 121),Z3859⟩,⟨⟨(R u71 Z748 71),Z6674,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,Z7791,Z1818,Z1818⟩,(R u120 Z2858 120),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R u20 Z973 20),(R Z6858 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u120 Z2062 120),Z3231,Z5632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5678 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z6892,Z1082,Z1082⟩,Z2154,Z3341⟩,⟨⟨Z387,Z5855,Z387,Z387⟩,⟨Z1373,Z7293,Z1373,Z1373⟩,Z2401,Z3620⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6314,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R Z1658 u128 128),(R Z7593 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2637,Z4932⟩,⟨⟨Z799,(R (R Z6762 u68 68) u116 116),Z799,Z799⟩,Z1838,(R u121 Z2951 121),Z5441⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5718 u38 38) u43 43) u102 102) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u118 118),(R Z6936 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2253,Z3390⟩,⟨⟨(R u26 Z459 26),(R Z6010 u68 68),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1427,Z7367,Z1427,Z1427⟩,Z2454,Z3696⟩,⟨⟨Z691,Z6398,Z691,Z691⟩,⟨Z1726,Z7701,Z1726,Z1726⟩,(R u20 Z2675 20),(R (R (R (R Z5003 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z6809 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1981 7),(R u57 Z3022 57),(R (R Z5476 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5742 u38 38) u102 102),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u71 Z1167 71),(R Z7032 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u76 Z2287 76),Z3470⟩,⟨⟨(R u76 Z520 76),Z6106,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u29 Z1564 29),Z7457,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2505 u128 128),Z3786⟩,⟨⟨(R u7 Z719 7),(R Z6550 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u102 102),(R (R Z7761 u28 28) u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2825,Z5216⟩,⟨⟨(R Z915 u90 90),(R (R Z6841 u28 28) u68 68),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u71 Z2019 71),Z3107,(R (R Z5601 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5795 u43 43) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R Z7105 u116 116),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2346 u125 125),Z3566⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z6198,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1614,(R Z7550 u116 116),Z1614,Z1614⟩,Z2576,Z3864⟩,⟨⟨Z758,(R Z6702 u116 116),Z758,Z758⟩,⟨Z1822,Z7798,Z1822,Z1822⟩,(R u117 Z2863 117),Z5272⟩,⟨⟨(R u20 Z980 20),(R Z6865 u68 68),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u120 Z2075 120),(R (R Z3235 u61 61) u64 64),Z5645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,Z6896,Z1103,Z1103⟩,(R Z2162 u58 58),Z3355⟩,⟨⟨(R u65 Z415 65),(R Z5958 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,Z7300,Z1377,Z1377⟩,Z2430,Z3644⟩,⟨⟨Z657,(R Z6342 u116 116),Z657,Z657⟩,⟨(R u1 Z1672 1),Z7598,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2656,(R (R Z4957 u43 43) u107 107)⟩,⟨⟨(R u76 Z803 76),(R (R Z6777 u68 68) u116 116),(R u76 Z803 76),(R u76 Z803 76)⟩,Z1855,(R u121 Z2956 121),(R (R (R (R Z5455 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z5724 u38 38) u43 43) u102 102) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z6942,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2263 u43 43),Z3422⟩,⟨⟨(R u76 Z470 76),(R Z6026 u68 68),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u29 Z1461 29),(R Z7393 u116 116),(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2472,Z3715⟩,⟨⟨Z696,Z6462,Z696,Z696⟩,⟨Z1740,(R Z7730 u116 116),Z1740,Z1740⟩,(R u20 Z2682 20),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z859,(R Z6815 u68 68),Z859,Z859⟩,(R u7 Z1990 7),(R u121 Z3045 121),Z5493⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5754 u43 43) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z7059,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2310,Z3477⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6122,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1586,(R Z7481 u116 116),Z1586,Z1586⟩,(R u57 Z2521 57),Z3821⟩,⟨⟨(R u7 Z725 7),(R Z6594 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u43 43),Z7778,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2848 u53 53) u56 56),Z5242⟩,⟨⟨Z958,(R (R (R Z6846 u28 28) u68 68) u116 116),Z958,Z958⟩,Z2030,(R (R Z3123 u116 116) u128 128),(R (R Z5607 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5801 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z7179,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2354 62),Z3572⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z6226 u116 116),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1633,(R Z7568 u28 28),Z1633,Z1633⟩,Z2596,Z3874⟩,⟨⟨Z782,(R Z6718 u68 68),Z782,Z782⟩,⟨Z1826,(R Z7810 u116 116),Z1826,Z1826⟩,Z2869,Z5293⟩,⟨⟨(R u20 Z989 20),(R (R Z6876 u68 68) u116 116),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u57 Z2091 57),(R (R Z3259 u125 125) u128 128),(R (R (R (R Z5654 u38 38) u43 43) u102 102) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23138 ok23138)
