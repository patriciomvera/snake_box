import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s33035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 8560262142076933308496) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1035940071326973992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 119853881704534) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355080077512) (lf 7305793433487435923464) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 900799099506311300) (lf 102263909990452) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 100061329932340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 1130525562193559572) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 6272631657866327261206) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1035937874518523976) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 8265060179407863906358) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 1130534359763107882) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 882806693040783396) (lf 3260685) (lf 3260685))) (node (node (lf 1946329101) (lf 10469408796) (lf 1946329101) (lf 1946329101)) (node (lf 15235375299) (lf 125357211287616) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 1130534362850115672) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473729) (lf 999907980739330118) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597575) (lf 85771235524636) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 1035953265466703912) (lf 127005875298467) (lf 127005875298467)) (node (lf 8560262142083443769480) (lf 9150621013826612281444) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960551) (lf 8560289124092278980616) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293082253) (lf 864791188308672523) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557187619) (lf 13690830900) (lf 3557187619) (lf 3557187619)) (node (lf 8781650092566125297862) (lf 1103503964563554326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445854497302812360888) (lf 1044936278686892054) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 8486484158687564480566) (lf 4362592311) (lf 4362592311)) (node (lf 794715) (lf 134705745100904) (lf 794715) (lf 794715)) (node (lf 3293463) (lf 1071953479478394918) (lf 3293463) (lf 3293463))) (node (node (lf 1302679) (lf 9150503880653881835548) (lf 1302679) (lf 1302679)) (node (lf 1026930679425286276) (lf 126457259802696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029942616103) (lf 7305586267904576503816) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 1071961177267748926) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 105562444922920) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 102266124582956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982156300426) (lf 1103490769484300296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974899) (lf 1071953477733564428) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 100064887128118) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 123152416636980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 941365585509941392) (lf 138000521789476) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 210014640652382) (lf 6272640667264605274138) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1220745) (lf 9329000534) (lf 1220745) (lf 1220745)) (node (lf 105015844192414) (lf 7527172404258653405242) (lf 105015844192414) (lf 105015844192414)) (node (lf 123160269373598) (lf 1130517868430622782) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408169) (lf 7969876236634862157862) (lf 3408169) (lf 3408169))) (node (node (lf 1581213) (lf 100059182432296) (lf 1581213) (lf 1581213)) (node (lf 1035941177416278150) (lf 13691076684) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143297191) (lf 6272640657369000624136) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 1044949475108126800) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 9329000488) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 11543429164) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 1130507969470382092) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 972874286468104212) (lf 1859763) (lf 1859763))) (node (node (lf 1187981) (lf 918839882200645643) (lf 1187981) (lf 1187981)) (node (lf 12953526455) (lf 7379562420672666271798) (lf 12953526455) (lf 12953526455)) (node (lf 52232641470487) (lf 1130514568285077542) (lf 52232641470487) (lf 52232641470487)) (node (lf 3318163) (lf 8560262112390119358490) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897477251082) (lf 1035953267949748324) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17248559281) (lf 102261695627322) (lf 17248559281) (lf 17248559281)) (node (lf 17248821465) (lf 1103503967784779846) (lf 17248821465) (lf 17248821465)) (node (lf 3522869) (lf 108864000622662) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 864793387331960872) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745221) (lf 126458467762266) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032805) (lf 972874285662797832) (lf 8121032805) (lf 8121032805)) (node (lf 3375473) (lf 7969930296323065118788) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 14630469672) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035269) (lf 1117015860944044118) (lf 128107132035269) (lf 128107132035269)) (node (lf 1630363545429098538) (lf 7453376393276635529224) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 352267) (lf 112159514787892) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 100062672109620) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1130493676490096662) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 828753600967917590) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013723795) (lf 1117002667811340360) (lf 12013723795) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 119858981978166) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087627) (lf 138001461411902) (lf 6376087627) (lf 6376087627)) (node (lf 3211535) (lf 8560181053094384680996) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 100066027552796) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 1008911876090413120) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425509) (lf 828739306377019400) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195205) (lf 1071971072335528016) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 10470088732) (lf 1335443) (lf 1335443)) (node (lf 126456052375686) (lf 136347495776296) (lf 126456052375686) (lf 126456052375686)) (node (lf 58829979623499) (lf 1130485978969063432) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958118) (lf 6272568601973985820684) (lf 1958118) (lf 1958118))) (node (node (lf 112711552835717) (lf 918834388870463542) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 15033172020) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 1130494776270176282) (lf 6510223433) (lf 6510223433)) (node (lf 2056411) (lf 8781505945485701529622) (lf 2056411) (lf 2056411))) (node (node (lf 10256777044239291965446) (lf 1138794) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341815) (lf 1026920777712959542) (lf 4228341815) (lf 4228341815)) (node (lf 794653) (lf 138001461477438) (lf 794653) (lf 794653)) (node (lf 3244315) (lf 909828290939273254) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 125354795368476) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 1008916274136924232) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 8191029983444245594120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211601) (lf 972885284000301124) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 1105960) (lf 10000343173) (lf 10000343173)) (node (lf 837764100167843978) (lf 8265006130714777223212) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921925) (lf 1130522262853320712) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 909828289194442764) (lf 2056437) (lf 2056437))) (node (node (lf 1695889) (lf 918836587893719098) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 1117018059967332404) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 1130512369127571492) (lf 1728595) (lf 1728595)) (node (lf 17249018081) (lf 7453232287984164061210) (lf 17249018081) (lf 17249018081))) (node (node (lf 1515657) (lf 1035947770123173978) (lf 1515657) (lf 1515657)) (node (lf 21475369022) (lf 112162668904506) (lf 21475369022) (lf 21475369022)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 8191327237512327004198) (lf 3162411) (lf 3162411))) (node (node (lf 15101075613) (lf 123151745187880) (lf 15101075613) (lf 15101075613)) (node (lf 48933166964805) (lf 8486511192379956658252) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076843046387410583718) (lf 7305658325498614562824) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457381) (lf 1071975470918910040) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 900814492534374444) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 126455380754476) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 1130517865075179532) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007269) (lf 7969876226739257507860) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 981890281211904064) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 8043645207327418089526) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 1130531060959739942) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 8781397866791225835556) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 126453166194790) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 981886980462428218) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1130534361642156102) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 122058140155998) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 12885426216) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 126458870415456) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731139051561) (lf 891813890416492552) (lf 57731139051561) (lf 57731139051561)) (node (lf 3482023) (lf 8781560015069509140550) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 868392) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595131529) (lf 136347495776342) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 8560181037701221892104) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 125351036878859) (lf 1400971) (lf 1400971)) (node (lf 105564995944592) (lf 12885426228) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966989007) (lf 138000521674774) (lf 14966989007) (lf 14966989007)) (node (lf 141303956299993) (lf 972874286602321942) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 7748434236364146507923) (lf 112157300195339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 12214681654) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 134703731834954) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 7010528451209908797478) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 7379562406379015110684) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 112163608428616) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 7231790284410349322248) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 1071978768916922462) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 85769020735499) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1008900880973856812) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385855918090) (lf 1130496974085505032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040902862) (lf 6272640659568023879692) (lf 16040902862) (lf 16040902862))) (node (node (lf 7527046280383705464964) (lf 981884783653765174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328347856932) (lf 16643981364) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085573325) (lf 1130507970409906202) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056381) (lf 7969930271034297679894) (lf 2056381) (lf 2056381))) (node (node (lf 1237141) (lf 119855827861590) (lf 1237141) (lf 1237141)) (node (lf 106115691405495) (lf 7527136375461634375738) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510338139) (lf 134704134553680) (lf 6510338139) (lf 6510338139)) (node (lf 3178789) (lf 1044936279760633894) (lf 3178789) (lf 3178789))) (node (node (lf 14966841503) (lf 1026906484061798428) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 9150611991234194735176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777095) (lf 7305604282303086018568) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211609) (lf 972886383511928902) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074117765) (lf 119856096297000) (lf 11074117765) (lf 11074117765)) (node (lf 102266058326154) (lf 7527172396562072010796) (lf 102266058326154) (lf 102266058326154)) (node (lf 42336231399437) (lf 1130534357481406472) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 1071957875780075532) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 981886982677020730) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 7527109351664846848054) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 1130496976098770982) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 891809493577941018) (lf 3162371) (lf 3162371))) (node (node (lf 972878684649324680) (lf 1026943869403299936) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953575601) (lf 12482953274) (lf 12953575601) (lf 12953575601)) (node (lf 6510288977) (lf 1130522266879852612) (lf 6510288977) (lf 6510288977)) (node (lf 3391789) (lf 891809494651682858) (lf 3391789) (lf 3391789))) (node (node (lf 1008911880251736208) (lf 837769590141796392) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57729796874311) (lf 14630469718) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274597) (lf 7305676339897124077576) (lf 7047274597) (lf 7047274597)) (node (lf 3424615) (lf 8191246185913173721150) (lf 3424615) (lf 3424615)))) (node (node (node (lf 40134926016521) (lf 981879286095626284) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511117) (lf 1026915279752052780) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027697804) (lf 1130494775867523092) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147479) (lf 8560181044298291658772) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 1035933476740448320) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629418) (lf 864791191127326774) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769417) (lf 138001058709546) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 855780697230000164) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 864776894657396764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 1116994970223198266) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 1130534361910591562) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 972881984928546878) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 1116998268757737512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99135754527523827993837576) (lf 15301689444) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835916005) (lf 999900281473581064) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424627) (lf 8191327255104513048646) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597573) (lf 100064618266635) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 136347495612456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 1035947768177016922) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960551) (lf 8560226073697495678984) (lf 7449960551) (lf 7449960551))) (node (node (lf 80999653353768227677749252) (lf 136348502523956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886352016) (lf 1116998268757737524) (lf 12886352016) (lf 12886352016)) (node (lf 16040714443) (lf 1130512368188047382) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185305) (lf 855785094336987158) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1243022085866012676) (lf 14630838362) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 864795044787617948) (lf 1026920777310191670) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1126021967331868826) (lf 134704671359064) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162391) (lf 101166882275366) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 109961632350236) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 13422477384) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 5682272789415183171592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 936853188446388286) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 9328558120) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 138001058430984) (lf 120410282221763) (lf 120410282221763)) (node (lf 24696963152) (lf 855780695619387404) (lf 24696963152) (lf 24696963152))) (node (node (lf 385041) (lf 1026920779927552054) (lf 385041) (lf 385041)) (node (lf 30239992635415) (lf 1008926169741606964) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556881) (lf 1130517866014703642) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007229) (lf 8560262110191096102934) (lf 2007229) (lf 2007229))) (node (node (lf 1515671) (lf 125353654517846) (lf 1515671) (lf 1515671)) (node (lf 864796144299327646) (lf 8265006138411358617658) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 105784551419033653416149022) (lf 138004682702958) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 7969849215037097885734) (lf 3211559) (lf 3211559))) (node (node (lf 1581215) (lf 11543085096) (lf 1581215) (lf 1581215)) (node (lf 127007486189767) (lf 119860458373196) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 792723703497785352) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211615) (lf 936859785516154954) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221798021) (lf 125353654517800) (lf 13221798021) (lf 13221798021)) (node (lf 164929764409356) (lf 112161729380396) (lf 164929764409356) (lf 164929764409356)) (node (lf 5167947789) (lf 1130494775330652172) (lf 5167947789) (lf 5167947789)) (node (lf 2056419) (lf 792723704303091732) (lf 2056419) (lf 2056419))) (node (node (lf 1140957193) (lf 1035930178205564986) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 8264979114614571089974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721031) (lf 138001058676774) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 1044936278955327514) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 123154362876000) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559217) (lf 126456320278586) (lf 12953559217) (lf 12953559217)) (node (lf 15101321425) (lf 1130514570432561222) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 1044936280029069354) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 100061329932328) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 868438) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274569) (lf 855780695350951944) (lf 7047274569) (lf 7047274569)) (node (lf 3441003) (lf 8781623061066245931070) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205152082650513412) (lf 94567328989228) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6936768500368374268044) (lf 9150611975841031946284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 1130507970007253012) (lf 5436465227) (lf 5436465227)) (node (lf 974903) (lf 6125012669280108625942) (lf 974903) (lf 974903))) (node (node (lf 5570207763) (lf 13422878792) (lf 5570207763) (lf 5570207763)) (node (lf 105016045559979) (lf 8265042165009354391606) (lf 105016045559979) (lf 105016045559979)) (node (lf 1549304248956297288) (lf 1130514568553513002) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3326217) (lf 936845490522816548) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 1116978477548240924) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 112163071557696) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1130534362313244752) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 936856486444400708) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 13690830888) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 16643981418) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093924) (lf 7453340364479616499720) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375481) (lf 8781695123058330501190) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 8560289168072744091736) (lf 155653)) (node (lf 125905692565667) (lf 112157300195368) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906183) (lf 1117012562409111638) (lf 128107668906183) (lf 128107668906183)) (node (lf 61030076604459) (lf 7674728314962298044424) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1138699) (lf 105557411659787) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 981884780365135924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 1130531059751780372) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 792723704437309462) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1035937874786959432) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 8486421108292781178934) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354476007624) (lf 16443179184) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293453) (lf 891813892295540772) (lf 3293453) (lf 3293453))) (node (node (lf 10537361557) (lf 1116978477548339228) (lf 10537361557) (lf 10537361557)) (node (lf 1613893) (lf 126456722931776) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339044) (lf 1130534363252768862) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522881) (lf 1044943977013116998) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 819740903416971292) (lf 1204363) (lf 1204363)) (node (lf 100066766635142) (lf 1117018059967332392) (lf 100066766635142) (lf 100066766635142)) (node (lf 8560262142083443753096) (lf 1117019159479009382) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 61030076833839) (lf 8781650052977196253192) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112711552868493) (lf 864791193341919286) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 1117004865827602484) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 1130525562327777302) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812229816) (lf 7305766419586253045782) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10256632915856606773254) (lf 15435874315) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592287) (lf 8486511180285328752694) (lf 4362592287) (lf 4362592287)) (node (lf 745549) (lf 138004279984232) (lf 745549) (lf 745549)) (node (lf 3326231) (lf 855785095410728998) (lf 3326231) (lf 3326231))) (node (node (lf 1564831) (lf 10469687324) (lf 1564831) (lf 1564831)) (node (lf 1026932878448541828) (lf 13422641224) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 7453160220494521352200) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293515) (lf 891820490707484740) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 109960223064104) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 837764095804915756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981896882577490058) (lf 1130512367248523272) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811059) (lf 855785093665898508) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 1116992772475125814) (lf 1187979) (lf 1187979)) (node (lf 101717107957927) (lf 1117015860944044084) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322190992) (lf 138001058660388) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 210014640652350) (lf 828753601236353050) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1515669) (lf 136348502523990) (lf 1515669) (lf 1515669)) (node (lf 1581121) (lf 109963645616186) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 1130522266477199422) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424553) (lf 7453376409769309945894) (lf 3424553) (lf 3424553))) (node (node (lf 1843357) (lf 105557411659816) (lf 1843357) (lf 1843357)) (node (lf 1035941177349128326) (lf 136353133035596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394310) (lf 792724803009429512) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375461) (lf 1071971072872398928) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 136348502523944) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 119858310889516) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1130511268005314572) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 1044931880506163220) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 12886007872) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 7527136373262611120182) (lf 136902151184567) (lf 136902151184567)) (node (lf 47834326425623) (lf 1130517866820010022) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 6272640672762163413028) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897410068490) (lf 125353654567012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602264933595545776) (lf 8265123232001670463546) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821457) (lf 1130525565549002822) (lf 17248821457) (lf 17248821457)) (node (lf 3359031) (lf 111063023878218) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 12482723880) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 14630600794) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258185) (lf 1044931879700856840) (lf 7047258185) (lf 7047258185)) (node (lf 3408241) (lf 8560226106682844512324) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 15033172008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 125351439925334) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545428901930) (lf 7674737322161552801800) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 614411) (lf 1105972) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 12482723892) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1130494776001740822) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 7010510428015306260502) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161207443) (lf 981896878281670732) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 123157516910646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087579) (lf 134703329181764) (lf 6376087579) (lf 6376087579)) (node (lf 3244303) (lf 7969930278730879074340) (lf 3244303) (lf 3244303))) (node (node (lf 10537312397) (lf 8412535038512355262492) (lf 10537312397) (lf 10537312397)) (node (lf 11953940559313576148996) (lf 8265123235300205346880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 125909316706469) (lf 7305541231908302716936) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227973) (lf 999917876343980120) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 10470121500) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 819749693805723692) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979607107) (lf 1130488177992351752) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040902862) (lf 8559964867118130970636) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552966797) (lf 12214919222) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 15301640244) (lf 12550824099) (lf 12550824099)) (node (lf 53331750363153) (lf 1130496975293464602) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056379) (lf 7969876227838769135638) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546408279781031942) (lf 16644104312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341807) (lf 1035927976967716918) (lf 4228341807) (lf 4228341807)) (node (lf 630813) (lf 134703329247300) (lf 630813) (lf 630813)) (node (lf 3277083) (lf 936849888703545382) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 8265123239698251857992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118569510) (lf 6051225685288554807304) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3244369) (lf 1044942878038360132) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 1138728) (lf 11074084997) (lf 11074084997)) (node (lf 94569476931722) (lf 8412580083304722071596) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436448843) (lf 1130525561388253192) (lf 5436448843) (lf 5436448843)) (node (lf 2007267) (lf 936849886958714892) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 12483354682) (lf 1302667) (lf 1302667)) (node (lf 105015642841255) (lf 136347495776308) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107619411) (lf 1130514568150859812) (lf 6107619411) (lf 6107619411)) (node (lf 17249018049) (lf 8191102050933888303130) (lf 17249018049) (lf 17249018049))) (node (node (lf 1777801) (lf 1035947770391609434) (lf 1777801) (lf 1777801)) (node (lf 2621505) (lf 8043699252721969889338) (lf 2621505) (lf 2621505)) (node (lf 6510338137) (lf 1103490773510832196) (lf 6510338137) (lf 6510338137)) (node (lf 3195179) (lf 8560262118987189125158) (lf 3195179) (lf 3195179))) (node (node (lf 1843345) (lf 125351036878888) (lf 1843345) (lf 1843345)) (node (lf 57729259987013) (lf 8486529206778466173004) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 7453232278088559411208) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539301) (lf 1071978769453793374) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 11543593004) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 1130525561656688652) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 7674737328758622568468) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 1008911878707740736) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 8265006136212335362102) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 1130534359494672422) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 792727003911766052) (lf 3482023) (lf 3482023))) (node (node (lf 120409073885339) (lf 1117019160485757030) (lf 120409073885339) (lf 120409073885339)) (node (lf 6644342851) (lf 1008908578226700346) (lf 6644342851) (lf 6644342851)) (node (lf 6778806339) (lf 1130517869235929162) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 127555698294888) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 1008911876090232872) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 15033253984) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 909828288926007304) (lf 8121032777) (lf 8121032777)) (node (lf 3539313) (lf 7969930297422576746566) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 16643981352) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 8412724223781565628506) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906480301) (lf 8781541966586139164680) (lf 15906480301) (lf 15906480301))) (node (node (lf 1663115) (lf 125353654517812) (lf 1663115) (lf 1663115)) (node (lf 12886352044) (lf 1008911876090232884) (lf 12886352044) (lf 12886352044)) (node (lf 16040730831) (lf 138001058545686) (lf 16040730831) (lf 16040730831)) (node (lf 141303956299961) (lf 999895884366594070) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1220629) (lf 1117004867103031372) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 136351656640566) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 138002266718282) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 7453250308979743342630) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 105563585773596) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 8486421118188385828936) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 7305577260705321746440) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227975) (lf 1071984266475061352) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 872488965) (lf 872488965)) (node (lf 1333122667058085924) (lf 94565113954348) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 99740291233317385788735498) (lf 134701986676744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449944145) (lf 828753600296828940) (lf 7449944145) (lf 7449944145))) (node (node (lf 7527046286980976582794) (lf 1008906381149601846) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 169328347856916) (lf 119852807929908) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709085573321) (lf 1130511268944838682) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105581) (lf 8191291199919214952470) (lf 2105581) (lf 2105581))) (node (node (lf 10134659209) (lf 119856096297046) (lf 10134659209) (lf 10134659209)) (node (lf 106115691405471) (lf 105565599039546) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034719) (lf 138002669437008) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195173) (lf 1071957877524906022) (lf 3195173) (lf 3195173))) (node (node (lf 1302685) (lf 1116978477548781596) (lf 1302685) (lf 1302685)) (node (lf 98531217821735768159698950) (lf 1035937872572366920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 8781343808202534502408) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277145) (lf 999907981276201030) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221601413) (lf 123154362794024) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 1130485979237498892) (lf 5167996941) (lf 5167996941)) (node (lf 2023651) (lf 8781505939988143390732) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 1008908580441292858) (lf 1695903) (lf 1695903)) (node (lf 135802505322663) (lf 102266795671606) (lf 135802505322663) (lf 135802505322663)) (node (lf 119860928987282) (lf 134701986922534) (lf 119860928987282) (lf 119860928987282)) (node (lf 3187075) (lf 1071953478673088538) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1026943869671735392) (lf 1269787) (lf 1269787)) (node (lf 17248559295) (lf 119859250413626) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457315920) (lf 1130525565414785092) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440941) (lf 972874287944499242) (lf 3440941) (lf 3440941))) (node (node (lf 1335331) (lf 864791188308672552) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 15033172054) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 8191120055436793167880) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457383) (lf 8781560010671462629438) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740061023700435124228) (lf 1008900883859898412) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577741) (lf 8265123224305089069100) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 1130496974890811412) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 7969930269934786052116) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 105562445267008) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 109963377180726) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1549291054346977352) (lf 1130507971483648042) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3227913) (lf 882802294994272292) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539944263818) (lf 10469310492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 109964048269376) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1130522267685158992) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 999903582692819006) (lf 3244351) (lf 3244351))) (node (node (lf 1351717) (lf 13422362664) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 136354743648356) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608659657) (lf 1044936277747367944) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473779) (lf 8560262136579375169606) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1138823) (lf 112159246352395) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 119853881704488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 1117012562409242714) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 909419) (lf 8191327221019652587528) (lf 909419) (lf 909419))) (node (node (lf 81000833945388945089052676) (lf 136348770959412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 918844280247222324) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 1130514567211335702) (lf 14966972615) (lf 14966972615)) (node (lf 141303956185273) (lf 891813891356016662) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312403) (lf 15033491552) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 100062672371766) (lf 1564735) (lf 1564735)) (node (lf 1126021967331803290) (lf 138003206242392) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211543) (lf 891809494383247398) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 9150485866255372320796) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878649893058) (lf 119860189937736) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003074085041038983332) (lf 792716006916276232) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424585) (lf 972881985465417790) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409392645) (lf 100064886702120) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 8264961094718503436332) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 1130507969201946632) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317522337872) (lf 891809492638416908) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 647185) (lf 1035927978913873974) (lf 647185) (lf 647185)) (node (lf 34638307581975) (lf 1035947767908483124) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085524113) (lf 1130525562596212762) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941693) (lf 8781623039076013375510) (lf 1941693) (lf 1941693))) (node (node (lf 1777815) (lf 126452897726550) (lf 1777815) (lf 1777815)) (node (lf 105565935583414) (lf 8412580091001303466042) (lf 105565935583414) (lf 105565935583414)) (node (lf 123710025195727) (lf 1130511271360757822) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 8191210143922015158310) (lf 3227943) (lf 3227943))) (node (node (lf 1843359) (lf 1008900880973791272) (lf 1843359) (lf 1843359)) (node (lf 927851487757353094) (lf 123158993305676) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143526567) (lf 828752500516749320) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 1044946176573243466) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 126452897726504) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351104630041640972) (lf 8265060173910305767468) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082885) (lf 1130496974353940492) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056403) (lf 792724803814735892) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 102263910383674) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 8412553067204515938358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775720983) (lf 1130507971215212582) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 8191210137324945391642) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707987) (lf 123154631311456) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526449) (lf 12483117114) (lf 12953526449) (lf 12953526449)) (node (lf 17248821471) (lf 1130517868967493702) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 8781505956480817807402) (lf 3391797) (lf 3391797))) (node (node (lf 3422871587) (lf 1008906378532012072) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 16643981398) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274537) (lf 882802293115224072) (lf 7047274537) (lf 7047274537)) (node (lf 3457387) (lf 8781650082664010203198) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205152083120300038) (lf 1116987274916986924) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8707709976289488486564) (lf 1116987273641803820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 1103489670777962516) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 7010456384819777716246) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 109960223178824) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559963) (lf 112162400469046) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904298930377) (lf 1130517867088445482) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 972874287541846052) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 94568469331996) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 12885606464) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 1103503968992739416) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 972885283463430212) (lf 3375425) (lf 3375425))) (node (node (lf 55528357437477) (lf 112155958018088) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 1008926169741606998) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 8191210127429340741640) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408249) (lf 8560226109981379395658) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 1117004865827602472) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 1026943867054456918) (lf 128106595147913) (lf 128106595147913)) (node (lf 58830516477995) (lf 7969876220142187741192) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 106507) (lf 105562444922932) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 1008906378532012084) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1130534358286712852) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 8560027923010472411158) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 109960223342664) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 918834386655871030) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 16845832368) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 936849888569327652) (lf 3326221) (lf 3326221))) (node (node (lf 10537361549) (lf 7084369465202851627036) (lf 10537361549) (lf 10537361549)) (node (lf 55530505183301) (lf 12885770304) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 1130534363923857512) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3547567) (lf 1071965574777389126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 864776894657298443) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 126450951569448) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663051) (lf 1130480481410842632) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 792714907673067532) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293049477) (lf 900819990092513334) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856883) (lf 704564) (lf 12550856883) (lf 12550856883)) (node (lf 5436448841) (lf 1130534358420930582) (lf 5436448841) (lf 5436448841)) (node (lf 9187586568371679461560) (lf 7969849206241004863510) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10256777031044682629126) (lf 1106026) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576148527) (lf 1008906379203444790) (lf 34638576148527) (lf 34638576148527)) (node (lf 745501) (lf 134706147754094) (lf 745501) (lf 745501)) (node (lf 3162395) (lf 882806693175001126) (lf 3162395) (lf 3162395))) (node (node (lf 1826975) (lf 119857237147676) (lf 1826975) (lf 1826975)) (node (lf 1026932878649892996) (lf 136352864600136) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61029808136231) (lf 7674521149379438624776) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 909834889216999492) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 109960491499560) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 7379562415175108132908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982089117834) (lf 1130514566271811592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1666396739890462770) (lf 882806691430170636) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 864793387331960843) (lf 1187975) (lf 1187975)) (node (lf 105015777091751) (lf 1035953265466703924) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322158224) (lf 1130507971080994852) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 210014640521278) (lf 7010510430214329516058) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1777813) (lf 136348770959446) (lf 1777813) (lf 1777813)) (node (lf 21475369022) (lf 8043681238323460374586) (lf 21475369022) (lf 21475369022)) (node (lf 123160269275294) (lf 1130525565012131902) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457321) (lf 8781559997477323096102) (lf 3457321) (lf 3457321))) (node (node (lf 12953297041) (lf 426024) (lf 12953297041) (lf 12953297041)) (node (lf 1646665) (lf 981896874993303628) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 828753600028393480) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 999917876880851032) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 136348770959400) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 123156845821996) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1130512367516958732) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056518695862450) (lf 891813891221798932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 12885426187) (lf 14026940557) (lf 14026940557)) (node (lf 16711622839) (lf 105565330604086) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 1130522264866586662) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 792724804888477732) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 1117018060974129252) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 8412697184591615311930) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909264) (lf 1103509465343000646) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3408183) (lf 114361558761552) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 981886979388424232) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 136354072559706) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258153) (lf 855785093397463048) (lf 7047258153) (lf 7047258153)) (node (lf 3441009) (lf 8560262135479863541828) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 15301640232) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668906181) (lf 1117018059967332438) (lf 128107668906181) (lf 128107668906181)) (node (lf 1630361895557480490) (lf 7969885227341442498568) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155211) (lf 9060401204) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 102261695397940) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1130496975025029142) (lf 14027448523) (lf 14027448523)) (node (lf 206716307046488) (lf 101166882144278) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12013756563) (lf 1008918473160097803) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 125356540198966) (lf 12953559227) (lf 12953559227)) (node (lf 6107521051) (lf 134703463399494) (lf 6107521051) (lf 6107521051)) (node (lf 3260687) (lf 8191327236412815376420) (lf 3260687) (lf 3260687))) (node (node (lf 12684861581) (lf 102265050841116) (lf 12684861581) (lf 12684861581)) (node (lf 11953940561512800755716) (lf 1008911876761583680) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130307766132933) (lf 792714907404632072) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342661) (lf 1044953872617767000) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 1008892084880637963) (lf 1597603) (lf 1597603)) (node (lf 57727112241189) (lf 864785690750517292) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 1130493675550572552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958094) (lf 6125012663782550487052) (lf 1958094) (lf 1958094))) (node (node (lf 6346382602072256233604) (lf 12214951990) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 15435874356) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 138000521707546) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105595) (lf 8781541974282720559126) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 16643981323) (lf 12282159251) (lf 12282159251)) (node (lf 4228309023) (lf 1116992771199942710) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 134703463465030) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 972878685722574886) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 10469851164) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 981894677043822664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 6272586614173472079880) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342673) (lf 1071964475802632260) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 9060401192) (lf 13221568645) (lf 13221568645)) (node (lf 102266125508746) (lf 864785693569187884) (lf 102266125508746) (lf 102266125508746)) (node (lf 44535388921869) (lf 1103509461182251016) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 972878683977744396) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 12483387450) (lf 1695883) (lf 1695883)) (node (lf 105015642841239) (lf 7084387493895012302902) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839151171) (lf 1130525563267301412) (lf 5839151171) (lf 5839151171)) (node (lf 17248821441) (lf 8560036932408750424090) (lf 17248821441) (lf 17248821441))) (node (node (lf 1777849) (lf 119856096428122) (lf 1777849) (lf 1777849)) (node (lf 106115691389105) (lf 8486421110491804434490) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338129) (lf 1130512371275055172) (lf 6510338129) (lf 6510338129)) (node (lf 3244331) (lf 101166882308138) (lf 3244331) (lf 3244331))) (node (node (lf 1843393) (lf 126450682724392) (lf 1843393) (lf 1843393)) (node (lf 40136939708425) (lf 1035940071595622476) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 8781397851398063046664) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359079) (lf 1071984267011932264) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1630343) (lf 11543085067) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697860) (lf 1130534357749841932) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 991351) (lf 7969885233938512265236) (lf 991351) (lf 991351))) (node (node (lf 1450129) (lf 1026926277485690944) (lf 1450129) (lf 1450129)) (node (lf 34638576050203) (lf 8412580088802280210486) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 134701986955306) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 7010528450110397169700) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 1117019160754192486) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 9150593969139103825978) (lf 5033746499) (lf 5033746499)) (node (lf 6778806307) (lf 1130525565817438282) (lf 6778806307) (lf 6778806307)) (node (lf 3440955) (lf 130854233178222) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 1026926274868150312) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 136354475212896) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032745) (lf 936849886690279432) (lf 8121032745) (lf 8121032745)) (node (lf 3359091) (lf 8191291226307494019142) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 123151745466408) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035209) (lf 9150593986731289870426) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307430383788) (lf 8191264170624869285896) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1155085) (lf 126452897726516) (lf 1155085) (lf 1155085)) (node (lf 11879678096) (lf 1026926274868150324) (lf 11879678096) (lf 11879678096)) (node (lf 13893198023) (lf 1130507970141470742) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456473) (lf 1044931880640380950) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182836931262867980292) (lf 1106006) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559197) (lf 981884780365398070) (lf 12953559197) (lf 12953559197)) (node (lf 120410684874907) (lf 134704134488144) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 8191120071929467584550) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 8412580074508629049372) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 918844282260521032) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041039229092) (lf 7674512142180183867400) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260743) (lf 882809992917844030) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 94567328481320) (lf 1409359877) (lf 1409359877)) (node (lf 1333122667058085896) (lf 1116987273641361452) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 113813212455107) (lf 138000521560072) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317522337872) (lf 7010528436916257636364) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 7527046286980775231620) (lf 1008906381418037302) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 169328347742228) (lf 123151745466420) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085556937) (lf 1130512368456482842) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 8560226081394077073430) (lf 2105533) (lf 2105533))) (node (node (lf 14563860629) (lf 123154362794070) (lf 14563860629) (lf 14563860629)) (node (lf 106115691372703) (lf 864793388808405050) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338135) (lf 138003608961118) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 7305766428382346068006) (lf 3309861) (lf 3309861))) (node (node (lf 12953313437) (lf 819749693805658152) (lf 12953313437) (lf 12953313437)) (node (lf 113812943986883) (lf 1117002666804592712) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805324288199) (lf 6125057697579801018376) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342681) (lf 1044943977549987910) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074183301) (lf 123154631229480) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 900814490588217388) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448837) (lf 1130488178260787212) (lf 5436448837) (lf 5436448837)) (node (lf 2023635) (lf 8191029990041315360788) (lf 2023635) (lf 2023635))) (node (node (lf 927828394321723526) (lf 1026922978682372154) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 7010591510958326464662) (lf 837769592020877366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587207) (lf 138000521805862) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195139) (lf 891813891624452122) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442067) (lf 1035951068658057312) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115557171377) (lf 123157785346106) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025179345) (lf 1103509465208782916) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 1044931881982558250) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 918834384642424872) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 15301640278) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498665) (lf 8781415865796572561416) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359083) (lf 8191327250706466537534) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205138888510980100) (lf 1026915282369413164) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 1008900881645305900) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027648652) (lf 134701986775060) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974951) (lf 8560226080294565445652) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814563866) (lf 900819986804178998) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1549304248486510664) (lf 1130511270018580522) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3260681) (lf 891809494249029668) (lf 3260681) (lf 3260681))) (node (node (lf 8043618171440365453450) (lf 1026906483658653724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 900825485704495168) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1130525566220091472) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 1044939578966605886) (lf 3277119) (lf 3277119))) (node (node (lf 29139809902627) (lf 1026930672914726952) (lf 29139809902627) (lf 29139809902627)) (node (lf 114912455614661) (lf 15435907174) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 1071957875511640072) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539315) (lf 8781623065464292442182) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1204359) (lf 85764591550475) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1035951066443415592) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8560226109437932765320) (lf 8486529217773582450784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 909415) (lf 8560262102494514708488) (lf 909415) (lf 909415))) (node (node (lf 81000834017446539126980612) (lf 837769590141796363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 13422362676) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 1130517865746268182) (lf 16040714439) (lf 16040714439)) (node (lf 136904835801273) (lf 936849887629803542) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537312389) (lf 15033524320) (lf 10537312389) (lf 10537312389)) (node (lf 35738356244535) (lf 1116992771199778870) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126020317460381850) (lf 134705074012254) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227927) (lf 972874287676063782) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 112160655638556) (lf 6375858207) (lf 6375858207)) (node (lf 918844288368394372) (lf 123158724870216) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 828744803935240200) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 999903583229689918) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 102263641554984) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 8412535047308448284716) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043708269824413548682) (lf 1103489669972656136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 24696914000) (lf 972874285931233292) (lf 24696914000) (lf 24696914000))) (node (node (lf 647199) (lf 1035927979182309430) (lf 647199) (lf 647199)) (node (lf 11437512784544503578662) (lf 119853881704500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229322191048) (lf 1130534358689366042) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058959936815292) (lf 8781695096670051434518) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12416376969) (lf 126450683002891) (lf 12416376969) (lf 12416376969)) (node (lf 105565935583390) (lf 8486367067296275890234) (lf 105565935583390) (lf 105565935583390)) (node (lf 123160269373646) (lf 1130512370872401982) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260711) (lf 8560145025396877279270) (lf 3260711) (lf 3260711))) (node (node (lf 15101075615) (lf 94565113888808) (lf 15101075615) (lf 15101075615)) (node (lf 8486430125394151096454) (lf 125358016593996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 7010501413119470108680) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342687) (lf 972891881070067792) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1105927) (lf 126453166161960) (lf 1105927) (lf 1105927)) (node (lf 164929764360204) (lf 8486421102795223040044) (lf 164929764360204) (lf 164929764360204)) (node (lf 130306155323595) (lf 134701986709516) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056371) (lf 828753600833699860) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 1116994971498381370) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 8486340043499488362550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 1130511269750145062) (lf 65426915254343) (lf 65426915254343)) (node (lf 3285391) (lf 8781505947684724785178) (lf 3285391) (lf 3285391))) (node (node (lf 85231410240267290920763402) (lf 1117015861950873696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695665) (lf 136351925076026) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441489) (lf 1103500669249847366) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424565) (lf 104465954111550) (lf 3424565) (lf 3424565))) (node (node (lf 6644097059) (lf 1026920777309929512) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874309) (lf 123159932829786) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 891809492369981448) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539307) (lf 7674737355146901635140) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13490004101) (lf 100064618266676) (lf 13490004101) (lf 13490004101)) (node (lf 8707655931444491223180) (lf 900819985864507444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 1130512368053829652) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 8191048005539336503318) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 1008916276754251848) (lf 3422773267) (lf 3422773267)) (node (lf 105015911276715) (lf 918834385313693750) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 1130525563669954602) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 1044931881579905060) (lf 3195149) (lf 3195149))) (node (node (lf 1946378261) (lf 774704904928591900) (lf 1946378261) (lf 1946378261)) (node (lf 15235342531) (lf 119859653066816) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 1130525566756962392) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 936857585956028486) (lf 3408193) (lf 3408193))) (node (node (lf 55528894308389) (lf 1008918473160097832) (lf 55528894308389) (lf 55528894308389)) (node (lf 119311039013063) (lf 1026940568519524438) (lf 119311039013063) (lf 119311039013063)) (node (lf 1117020816129425608) (lf 8560145008904202862600) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424633) (lf 8560262138778398425162) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 704552) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013061) (lf 1035951066443415638) (lf 119311039013061) (lf 119311039013061)) (node (lf 1630363545429098570) (lf 8560172030501967134728) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 221195) (lf 109960223064116) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 1026920777309929524) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1130488178931875862) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264484952) (lf 792724803948953622) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10403111059) (lf 109960491778120) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150619963546) (lf 12214517814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087635) (lf 134702926528574) (lf 6376087635) (lf 6376087635)) (node (lf 3162383) (lf 1044936279626416164) (lf 3162383) (lf 3162383))) (node (node (lf 12684861595) (lf 7379517370382741323804) (lf 12684861595) (lf 12684861595)) (node (lf 11953832472922519257092) (lf 136352327729216) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1603338648727093284) (lf 5534653800828964536328) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178821) (lf 972891880533196880) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 918820090991050763) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 1117019159478976552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 1103463281693196296) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449927759) (lf 828743704692031500) (lf 7449927759) (lf 7449927759))) (node (node (lf 112710479093893) (lf 918834384642424843) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 14630469684) (lf 12282388643) (lf 12282388643)) (node (lf 6510223437) (lf 1130493676758532122) (lf 6510223437) (lf 6510223437)) (node (lf 9445854496202495295672) (lf 8191210135125922136086) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10256777044238822162438) (lf 868363) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576148511) (lf 8486529194683838267446) (lf 34638576148511) (lf 34638576148511)) (node (lf 794701) (lf 138004682637422) (lf 794701) (lf 794701)) (node (lf 3195163) (lf 891813892429758502) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 123155772080156) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 981894675970048072) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 7969669054559328321544) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 936856486981271620) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 112159514787880) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 105564659515436) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 1130517864806744072) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 891813890684928012) (lf 2023669) (lf 2023669))) (node (node (lf 1302673) (lf 864793392365174842) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 125351439925300) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229187940496) (lf 1130511269615927332) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 210014103650366) (lf 7305658335394219212826) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14563844233) (lf 1026940571136852058) (lf 14563844233) (lf 14563844233)) (node (lf 21475369022) (lf 8486403096093294919738) (lf 21475369022) (lf 21475369022)) (node (lf 122610177917086) (lf 1130531062570352702) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522857) (lf 7969930279830390702118) (lf 3522857) (lf 3522857))) (node (node (lf 15100780689) (lf 5771788328) (lf 15100780689) (lf 15100780689)) (node (lf 44535120453701) (lf 9150566957436944203852) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 7010510420318724866056) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424613) (lf 1044953873154637912) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 864785695783780396) (lf 1122439) (lf 1122439)) (node (lf 130303739125925) (lf 125355869110316) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 1130514566540247052) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 936849887495585812) (lf 2040053) (lf 2040053))) (node (node (lf 1187977) (lf 105562176667712) (lf 1187977) (lf 1187977)) (node (lf 16711688377) (lf 864791189785149494) (lf 16711688377) (lf 16711688377)) (node (lf 65426780905495) (lf 1130525563401519142) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 828753601907441700) (lf 3416479) (lf 3416479))) (node (node (lf 102814874558611) (lf 1117018061242564708) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 8486484160886587736122) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1130531063107223622) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 118759605272664) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 1008908577555300392) (lf 11476983971) (lf 11476983971)) (node (lf 57730333810761) (lf 125359358771296) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738601) (lf 882806691161735176) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457393) (lf 8560199086184591867974) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 15435874344) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 126450951569494) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676941) (lf 8191246156226359771144) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269899) (lf 123154362794036) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 900825483422728244) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 134701986791446) (lf 14027448519) (lf 14027448519)) (node (lf 141303956300009) (lf 891809493309505558) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161240211) (lf 1035940073810214988) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 126456051843126) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 138001998282822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 828755801064947750) (lf 3293455) (lf 3293455))) (node (node (lf 846763051944411276) (lf 9150422815860589019164) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907571876035) (lf 8486529200181396406336) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474179749) (lf 828743704423596040) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162439) (lf 1071975470382039128) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 1026906483658555403) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 11543150636) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 1130494775062216712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902862) (lf 792723703766220812) (lf 16040902862) (lf 16040902862))) (node (node (lf 7526974222789667537028) (lf 100064618528822) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837769598262853778) (lf 868404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858317001) (lf 138001058578458) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056429) (lf 8560199059796312801302) (lf 2056429) (lf 2056429))) (node (node (lf 819742003734659206) (lf 16644137080) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96111964126363120197550110) (lf 7379562422871689527354) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034775) (lf 138002266783818) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 999900283486847014) (lf 3326235) (lf 3326235))) (node (node (lf 14966579351) (lf 136349911810076) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 9150566955237920948296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608643239) (lf 828747002958528520) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178841) (lf 936857586492899398) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000375941) (lf 9328836648) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 9150449846254446313516) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5167996997) (lf 1130531058946473992) (lf 5167996997) (lf 5167996997)) (node (lf 2007219) (lf 1044936278015803404) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 981886982408585274) (lf 1302663) (lf 1302663)) (node (lf 100617327796375) (lf 7379535399074901999670) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569923) (lf 1130534359360454692) (lf 14698569923) (lf 14698569923)) (node (lf 141303889002688) (lf 101166882177050) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14564139145) (lf 1117012563684425818) (lf 14564139145) (lf 14564139145)) (node (lf 12953575609) (lf 918836585679126586) (lf 12953575609) (lf 12953575609)) (node (lf 53332690018385) (lf 1103500669115629636) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 855780697632653354) (lf 3309867) (lf 3309867))) (node (node (lf 15101075601) (lf 136347495333928) (lf 15101075601) (lf 15101075601)) (node (lf 48933703852103) (lf 1117004865827848268) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 7010528434717234380808) (lf 1908841) (lf 1908841)) (node (lf 3408231) (lf 7969885257028256448574) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122313) (lf 11543863340) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1008900880974135340) (lf 130304007577765) (lf 130304007577765)) (node (lf 936861435992506508) (lf 1130485979774369812) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 8191246162823429537812) (lf 8121147495) (lf 8121147495))) (node (node (lf 1712273) (lf 1035933476472012864) (lf 1712273) (lf 1712273)) (node (lf 32439015923739) (lf 8486367065097252634678) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882121) (lf 138000521838634) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 101166882258980) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 136348770959466) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6644359235) (lf 1035930175990972474) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 1130531063375659082) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 891817191635730494) (lf 3473723) (lf 3473723))) (node (node (lf 15235113123) (lf 1035933474257109032) (lf 15235113123) (lf 15235113123)) (node (lf 99135754527527676485877828) (lf 126459138850916) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047028777) (lf 972878683709308936) (lf 7047028777) (lf 7047028777)) (node (lf 3391859) (lf 8560226107782356140102) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 125351037157416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906121) (lf 1026940568922259546) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 7969930263337716285448) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 126453166161972) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995944592) (lf 105560230330420) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966972619) (lf 1103490770423824406) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456441) (lf 1071953478404653078) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243008891726479364) (lf 1138774) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12684992669) (lf 1008906378532274230) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331868874) (lf 138002669371472) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227925) (lf 8560054953404329705510) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 9150449837458353291292) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 9150503904843137646664) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003056068993060733092) (lf 7969660047360073564168) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293511) (lf 891817192172601406) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 9060122664) (lf 2483101701) (lf 2483101701)) (node (lf 1333122667058069512) (lf 7379517379178834346028) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 120410416455883) (lf 134702523547656) (lf 120410416455883) (lf 120410416455883)) (node (lf 24696963176) (lf 101166882062348) (lf 24696963176) (lf 24696963176))) (node (node (lf 253969) (lf 1026920779659116598) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 7114244148) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 1130514567479771162) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007277) (lf 8191327228716233981974) (lf 2007277) (lf 2007277))) (node (node (lf 1237129) (lf 125353386082390) (lf 1237129) (lf 1237129)) (node (lf 105015911309471) (lf 8043645209526441345082) (lf 105015911309471) (lf 105015911309471)) (node (lf 6376087639) (lf 138004280049768) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 7453340380972290916390) (lf 3162407) (lf 3162407))) (node (node (lf 15100797085) (lf 864785690750451752) (lf 15100797085) (lf 15100797085)) (node (lf 127007083520195) (lf 13690912844) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 6272631650169745866760) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162463) (lf 1071965575314260038) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221666949) (lf 125353386082344) (lf 13221666949) (lf 13221666949)) (node (lf 164929764409380) (lf 9150485875051465343020) (lf 164929764409380) (lf 164929764409380)) (node (lf 44535388872717) (lf 1130493675819008012) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 8559982885914686996500) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 1026922978950807610) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 8043618185729653817398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587159) (lf 134702523793446) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227907) (lf 936849887898239002) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 1035951068926492768) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559225) (lf 125356808634426) (lf 12953559225) (lf 12953559225)) (node (lf 15101321433) (lf 1130534361507938372) (lf 15101321433) (lf 15101321433)) (node (lf 3522861) (lf 936849888971980842) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 12214255656) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 15435874390) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032807) (lf 101166882029576) (lf 8121032807) (lf 8121032807)) (node (lf 3391851) (lf 8560262132181328658494) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605864921497911300) (lf 1035922481624170540) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 8486529189186280128556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 138000521658388) (lf 1695823) (lf 1695823)) (node (lf 974935) (lf 8191327227616722354196) (lf 974935) (lf 974935))) (node (node (lf 1812111379) (lf 1116998270033264704) (lf 1812111379) (lf 1812111379)) (node (lf 1414162721943142426) (lf 8043681236124437119030) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691900407449987498056) (lf 1130512369530224682) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293449) (lf 909823892758544420) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539877081226) (lf 1035913683047612444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 9150485886046581620800) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1130531063778312272) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 891820490170613828) (lf 3309887) (lf 3309887))) (node (node (lf 55528894275619) (lf 1117002666804314152) (lf 55528894275619) (lf 55528894275619)) (node (lf 119310502125765) (lf 136354877866086) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835899593) (lf 7305766411889671651336) (lf 136904835899593) (lf 136904835899593)) (node (lf 3252619) (lf 8560289158177139441734) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 85771235426332) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 123152416636968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262138234951729288) (lf 1035953265735155812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 909359) (lf 8781623031379431981064) (lf 909359) (lf 909359))) (node (node (lf 81000834017453136398098442) (lf 837769595577647158) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959857203) (lf 1117002666804314164) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 1103500666028621846) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812360920) (lf 999900282413105174) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85771907383428) (lf 15301927012) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362592315) (lf 8265123229802647207990) (lf 4362592315) (lf 4362592315)) (node (lf 9224371956382669815962) (lf 138003608895582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 1044931881714122790) (lf 3277079) (lf 3277079))) (node (node (lf 1302683) (lf 8043699236229295472668) (lf 1302683) (lf 1302683)) (node (lf 8412634141899923931268) (lf 125357748158536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616135) (lf 7231799291609604079624) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 1044939579503476798) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 102263909990440) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 8486322023603420708908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927853687049044106) (lf 1130511267736879112) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 1044931879969292300) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 100064618692662) (lf 647215) (lf 647215)) (node (lf 11437512784544503578646) (lf 1026943867054456884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8265082710607389065360) (lf 134701986906148) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449862207) (lf 792723704705744922) (lf 7449862207) (lf 7449862207))) (node (node (lf 14563860617) (lf 126453166162006) (lf 14563860617) (lf 14563860617)) (node (lf 105565935550622) (lf 864793390150582330) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708908190) (lf 1130514569895690302) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 8781505954281794551846) (lf 3309863) (lf 3309863))) (node (node (lf 1286289) (lf 1116987273641295912) (lf 1286289) (lf 1286289)) (node (lf 1035937878814244998) (lf 126457528238156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726941351) (lf 7305649318299359805448) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 999913478834339920) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 9060565032) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 9150503889449974857772) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 138000521592844) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 891809493175287828) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 900825487650652224) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 837769593363054646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 1130512369261789222) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 8560181047596826542106) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 1035953267681312868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17248559289) (lf 981886979388653626) (lf 17248559289) (lf 17248559289)) (node (lf 15101272273) (lf 1130522267014070342) (lf 15101272273) (lf 15101272273)) (node (lf 3473717) (lf 107764488994884) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 1035927976698888232) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 125358956118106) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273269289) (lf 936845488643768328) (lf 57731273269289) (lf 57731273269289)) (node (lf 3285391) (lf 7969885260326791331908) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490069641) (lf 100064886702132) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488486540) (lf 12214255668) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 1130514567077117972) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 6125057705276382412822) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1026930675263766600) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 8043699250522946633782) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 1130531061228175402) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 1071953479344177188) (lf 3244301) (lf 3244301))) (node (node (lf 1946378253) (lf 9150359765465805717532) (lf 1946378253) (lf 1946378253)) (node (lf 14161633475) (lf 123158187999296) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1130531064315183192) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 972886382975057990) (lf 3440961) (lf 3440961))) (node (node (lf 55528894341157) (lf 1026932871938015272) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035271) (lf 1035947767908483158) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093896) (lf 8781505937789120135176) (lf 136355080093896) (lf 136355080093896)) (node (lf 3449251) (lf 8191327260602071187536) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p33035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b1a373c2a30dcd306e8ba82a320e130463548c1b0a6e30428baca8922e70a7c8385171869e32ba8b7c2e105b145b63ff87fca2d732c41088c94a2d30a7c159516784a233ca8b0c3430d564584194831f15e141c6179834520e21da28b2c5c50b92458e24e862ca2c30c8456f515f8cee14d4362515d853e0ac28adcd3f090a35228acc08f0d5609328abc1a9068145561ad90d118be09546604c798ba6404a108c1a70421062604786a90d5600cc01a8c6118f204040c48174a2a70a8c19482f2a1bb038486e5151892618b2406c80f101a41f238ac71510121bc28a7ccab0c0632da80dd01b1855453624f862ca297124c06a50f5893e150a86dc06119fa33dc87a819b21b545261b6800ea28f1b741a042c78d5606b41638340a28b037c88c509783be081a39ec0c70196425a36ec0d30c59189e36e80630e1a1cf40608627043d1d264038748a2871aa467c905719ed45060ec85a5043d44fe0918c8c8de71fdc379513d8d52311482b8c42a1ef180c67046d98db243da89dc061018243a409551398d5213942a38ce6a26f0ac40f582f2a26b16842d28d66a2671aa404990570882319422f8d5aa2630ac483d8688a25f136c600512d8c3a2caa3adc75b056144ae355865d0ca2068c85982db068144a667085a51ab11bf640486fca24f40243e151259ab644746ba512380a202b2890c739223f20243a5510980c6442288ec49b2209446e38388070df5446604680470159445e355861b16dd438e35890a3808e01240c746d380661b8403b82190dde0034369878f07591cde24690a28e2312142448d588dcb1e6406086e50e211b8639b873f0da61b84377879721c5445638580c0a2270304383870b0da61b64377879321c7438c03b511181820eb4385910f8fee1e4a886c06300ca337a885c1d304a144260ec8218a147023435490a2a20f0db427283b2a20b1aa42a3510380520942880c0630d56085c84e81d304a233ba87fc6a9090a122487ecd1320ae343a87dc60306da143c2194211811e084287cd0571ac543de38e8122a1eb03cc07d90b1195543ce0398003024540de0259036a1e342cc68250ef891a0352876d0e90181439e87380c0a1d71fdc38e50e98e3a1fdc38550e78dba1c32872c193032e328a871c0070759438604380891955437e0288206a1bb02340c590968e33201c38c5099a1321bba86dc4e502551cae3ef872a998f331c61683cd1991436635581e704a1435e355834d058a0cea86ad0bd1a4d1b7636e871f024542a68548736a1a7064c09150d1830a42e2867c5f3041943364038736a19742f486350c990121c9a863c6b10d5e4316355827f0506430e04881e104a1430624b8546a17f201c3c750bd83461aac85dc351067942e635586a9216f023c0b950b58d560d02859c6ab03460d3c19e50b1835241fa857c71f0fbe1cf2856c12300e642ae38c90a9900e1bba853c8090e294296048824ca147117c22050a18dc21cfa84fc8110faf202c3eb509b8e7e0304370870e84231aac354909a8413082400b8210a13b076410b509b820e05da84cc8070e0d425e02780aca12b1aa42438483212735a482b8d70a123031c1a0508f80d642360ef8222a11720543f3c6370dd71bac3f350898d5e1964324804b009a1662374c7fd0dd21f9431b50878cda1b0c805d00b0d0d42160368371077d420e00c802d040d42060269022a0ff1aac3549067811e05da806c49b0a8d1bb6336900c8dcf0bcc3b4876b0dda1b9c3ac87f90eca0ac4344822d057907ae833876883d307a40f58664a0ef41dc406507d8cda1b1283dc7fb20f3202c3ad506ba0d61ff283bc6ed0ff21a2a83ac6810cce1b2c17186a2a0e7411401750718dda1dea837c6790d8941b63bd8763901e1d8a3aec75d20d70d1c374877ea0d32034833c80f0eb11fc63f88644a0cb1aac18283070556092a831c7ff0eb941860f7824aa0bf0e1c0078787100e1b42263c6c10c6a203440787e0897b12f406484c6a0bb19e419082bca0b7078c0f09052a0b3414c131c09103c2092a124c1e104c6092229fc49b0a7d40961bc9024a0af024c24a83790889415682a8e1707a23832353c6c90d4d41567088e1907aa382a184c6ab061e0c22829c6ab0611414618986bc9c230f9c1e78e10a09f01b41dd4001800e000c000847b079e137c1d58125209b1e54825c7df0e3d41261de85ad8b5a16d43325047819a0344017504583c60794332504380da12541dd50418126312c24b84449cef01b434f867f078539be24f80d49cab39dc72a84df1cdd14fe0d2853ea07f1b2c353503d8cfe1a9281dc02b023d1ede40387b6a073031406781d0a06f019c20a8080a06b13ec35350338cce1a9a818c55909221312817c06701d20202816c06720571044040502981da409e1ad8298a04b024c24a843c8ac7158c35e501b988a143c6254b618d562d822a0c09306e6406a29ec54101a614f2811c06701d6102c0405021834a407e2ac84910a854076033848f08020ef280dc45b091a10f280cc48f08020eea80bc6130cb6193418b86bca02b0c5435e50138d12160c808c7fb0f8b202c3e2500f8cc619540d381a905b112ee25984bb01a9403634486c320171fe4804c80f1019401e339868a9fb71a2c32082b095f33f6c7e885a51e752bd657c8af509e22c5a57cc4ed09de2be2802c2150465) (ReplayFast.packedGroup 6 0x1bcc3d54a339466348e8788d089467034c69190ff1465348e10e90b119de067c65682ed01a61aa43558d231a1e415c689919f1a4e180c8c950ad850e0bb4005800d02c610ac1224d23833e087485890e119de0a1c0c8805f01821c2c3fb879301a6032c35490ad1a460f648d283ad06ca0db48c251a581a616742cf91a4a15b08748568d27034a46ce35f8d1ea227017c889498581a6032c02f86a91ada415c2228d6306ca0dcc4c251af81f614940ae5197a0ae35b28c9c50d16d144ae2958430a1f3139489d47118e2235a42408d70835f35140d78c94a1371c1c06050718e6e34fa59bcb37051a0a3c66d4b3799d60a2c6a44a89a1f235b24c2d1971aa5228635f8cf28ee7180c5b4421d83420872381d09b0431087610e80d3151208740d28ca30d7e44ac64a421d8cba19440908b37232646ec18d82df0ee622840d282bb0e0603ec15d828b01a6032c02f86ab235e0bb44c2821d042e16740e9863104a22b3635f8d00930b0644354873f0f761c8409585350a6e2ba40de8b1e8e071aac69a8d1f06b62ba43818acc9143067c3bbc0d30eee46ca3b9c2bb0516067c0c880d300be08ac4c291b3195e32b4653835b182241c445087731955261611582bb034a26148dc8d3506b6347a4c2d1af05da3304661835b15d2055c2988985036e2baa661ccf11822330a8d7c6a90d5646bc56b51bba37a34a4684835b237546fe3018cf2a37b04848955193a3260d0c090912b2377031c14c8d088fdf202c3f78644a3270d0c59b81210cba194418d82df232606948dc4703810e0a2c065805f0d560bb40ab8cfd04a209348bf81d304a631ac10b80d900660264381873e93a30c7c4e851b9818e0a6468f51b783b20bb48dac253047d46ce0d28cbaa3270aec8c951b18abe0ff42625193a3260c7c8d7c6ab0a6e2b528d5c32115a945f61909192966f034c8d5917c95d31aa43558ae906522cda8d6c35b19b146ae0d28ce7024244ac35f8cdaa353017c115803700e5459e06586ab03a607648b351a79a02304466751a58c62349a8d1c2871a1146860698481090a358c6c1919f8b8218c28cec6031ad9466e02f803907ca01d28ccc28f1a01331e06980cb00be01bc3548ccb20ae1114664836506e6139466383aaa32f0f341d651958b3a0892879c343053142b606985b30c61425602f90950f761cfc10b8009000a42b284ac05f0dee1c84879448b891642528c9c6a90d560c7c56b51918686463e1298290a31b342415d8c90a0e3035c06c8c5506b641c28c5d0eb0e5146268b08b3e99831aac66090c319dd1dce0ec8773065e0bb43bbc6bf0c5a32f23b9c7730eee1fdc3dd873b0e1e087c060859d091618c484a5187a30e32f2608c1e11821461e1768d00a30b1114689478b8fee1e2a8c1c1e104fd46063bc8798a2ff02343558261049945f63168ceaa0f72adc83d915ca2f7446c060517780a209948acc1e1040d455638480c0a19733bc1768d08a163024486c507f98160d2a608c6ab0122097c1274acb80be036404c8075152f1bcc37f4a4d81f6048a521c2ed047d28ce3168d268ed7022411f41738dce306c0b98211011e1ac432e86510d5e067c86890cb14660b623adc80b0eb505ce60d876b1486023c35486ab033e05cc0e081bf05223302521cc1b0dce290c10382110cba194401481df21620b7a521c08f0d521aac00a819f02ed28ce16f90d9205209fa3fec31f06891dae50882310ed62adc3fe87ff0efe07cc60d8211011e1b9c0cf917b20fe43440148a8d22b228cc0fc834b152e45541ad8cee9467306c04781f3033e434483f8029151a1aac373821122f628cc5218c1105c229323b5ca1103e6306c108808f0dce1aac0cf907f21a200a48bd876b03f22a345218a7b18220b8c5264a8d8d621abc355825105011dae37386ab15962a348bb82e3152e0d2c18f877d0f06202c3c2876b102e0bcc32086c4a2f7197432882d9217a34128bcc27b0502038c14c517590161daa89bc0c705312c6e0718b1aa2471de438250b580da123c1b883ba8e071eec381509981c641c6136829098371b9c65782e1195a305e076829898230a7c18f9070981f0234071826d2245302e8b6877e965b152429e4b298e9e003c3dd86de964b328c35f8ca4963709b414a4ac78ebe1d163f487448dcf1b9c58847698182426403a46e78ed20ca43734a898c5a3292373c6e70ed31aac5ad46e7958e1aac60d86e70ed2455c578834d19591da63738a890dce284414f82f30ed21dc440787850eb21fe440b8b2516362cb2592c6490cb21abc33686890562173c2f381f30b2a2ca258dc6490ca21ab435184ff1636457c5924ac79a521b9c5448c1b0dce2bc450886490cb21abc14f82f30ed2203c3ac87f9056207cc0fe8b290b2a173c55b82e716592ade33686888dcf306c1518ac703e61b9c89b8a968dcf1b9c69490b5035232ba373c6ab156e0d0455b81a9036232ec33c8a110d521b9a55bc35b1a111b9e1738c110dce2ada563c67905462844563917505e61da43b68771101e1ffc3c287590ece205c15882bd03fa08546058c110d89302e83786490cb21abc60591790d52306429b8c0e98171aa460b8537181545e62f88594a2eb45dc8379175102145de3548ab7957a14dc55b4ac78cf228443738ac70d121fec8bac80b0ed6454a563c6490cb21abc2e785e70b2a)) (q (ReplayFast.packedGroup 6 0x1abc4c2809309321104222837308ea2d8607080d4930b017c3558cf91ad6024486c80dd04a20f4c67081e10516332c10ec0c1045600dc0abc70b0de601da05cc0d3033e055c06c80dd0172315465c87370c5a471205cc15701ba036406986a90d56068c0d280b922662d84316821d130a35146b68d8305da1dca4c2c21d16c2055c06c80dd01a602e489981a30d521aac5b88b69225e1afc4c2512f96c21aac3548b7101a6055c06e862d034232946bc8b5f09b614d46c0855f16c52dc610e80d302ae037405c862d16c2036489981a303421aa41768c951a9234fc3018b71225e350a5b8c1a301a6055c06e80b9043a0bb46a091af1a790876069821d0c5a06940d18b6ba162473a5b0c15701b2037406980b9226606940d18c630c5a43cc0d780b9034a034c10e862d21e642c459281a318c60bb40d0865d0ca21aac28786031ac646c46be8b61037206ec59f8b6b22c213b416c82e516e146c60ab80dd034a35d406991af818e46c2895c55f098902e60d281a30342055c06e80d9043a42c435486ab0dba02e48e78c8105da2da45af91a10c0644ac0da51a19b0613946524c818d52351464a8d491a8231842728737130a300205cc6dd034a068c0ab80dd01b2320489581b50a1e02e468f512b98b61afc838cc6b0e6e35d262dcc6d0e6e35e20dacd71035f1afc6b640b9843a42c40ab80d901ba069459481a319020bb40d08c5b01f61b7405c819f21c20db42878d8318d6180c0d78ccd181e06d484c4c819a8a3504630850f20e1316e87d8c530e6e3272594ccfd18b633ec287873719f106be02f803703ae2ca41224157843a067c06986a902ae06bc65a9057233e47120d7c157033e087485890e10322034c02f91a10342068c0d28ccf1902030438488090e4e1d2c3cf91c1233e44ac0af91b9035d44ae35491c120ae473c8de91af01f6058c1768d3f0c0644aa8decca5237a35228e7d1d719e5470664c8cf71a7a46f607d82ed02c546e60af816101f60bb464a51b5800e01d28d7cc95193642b4219519d8d7e46728d0c157033e087485890e10322034c02f86a90342068c0d28c63199e2c9464082ed01821c2440487270dba424c82b91af21f7328c2878c9aa1e7360c2878c6ea12735a435f8d62999f333c14382891a7a467c6a44ccfa16233cc67b919f19e9331e1e283ba99671fdc36b4a3399ea28ca640c0d30d5218b42458d632342465a637c6a92125318e3548d3d1a8a415c2878d3e964b450c2878cfc82af067c10e90b121c2064402f86dd2372055c65e8cab19660a2406049858c0634fa0d7c0fb1919055e0d781570dba087485886a90346464c6798d49130a32542728d3f0c06143c6004a3399e60a246a441af82ae46e436e819f043a42c4870819100be04840d681af19e6352414480c10e1220243cf898521f634fa4c2c19f043a42c487091b90322017c0ab86dd1a9233cc14480c101a6033c06586a90e7b11148de83731a75055e8dc86dd1466067c10e90b121c20644067805f063633d4060870910121c9c3a58cb30342069419781570e7a05748eb800901ee03ec11f8c6f04a6475486e8c8904aa314a39ec21d2162067c8c382ed23810cbe870832f02c603ec592432fa30e0bb48cc415782f2067c10e90b121c246e40c8805f0dba33d40608cb3034a0684197870b0fee1e4c38488090e961c9c519815723ae1cf44c28c8118c6333c129823f198e075c6444ccf81a6031c06586a90d5e02b4059801900a611142364c81981e318e64086bf18d9261604a817b19021afc642473d819e031c0c8821d033e42c48708a3323721b7467a805f018232cc0d081a523ae4644197870b0fee1e4c38488090e960c6c06980cb0d521abc8ea91d921e646d48e78cc704a61cf4631898508e1331e0cf821d2162438411f824303ae333c6668603198d4766019832f23b20f5c1e981451ae547660cf821d216243848dc819100be1b7467a8768a3af466468051d58cba194484691d3a0520b62659d1b90dba08740cf80d3019e032c35491c5088a46f41b98cb2a3a3111c25651b5991a314c644873d03ae46d28e7c0d3018e032c3548441015e319c2878c6aa1e7087485886dd19ea46e4519819f21c2064406380cf00ae013c62d919118c526161b98444865f087485886dd065e4704680432f8dba26148e2819f043a42c487091b90322017c67a80c10e1220243a582ed065e08fc12991ce865f1b744c291c505da067c10e90b121c246e40c8805f19ea030438687df0eea28cc06380cf03a642c467a8223056e43cc19751cf946647360638294a39708a414882b706860cba8c8c05f01821c343ef87750e161fdc3c9870910121d2c1e68367075a1674112822903a60adc11f9191065d472600b82249903328c6408c6b01f605ec0ae51c789ca326a8e2c21d2162067c0b991c3a29e32f2219c603086547060d291998d7e33f267ac287233126168dc86dd033e087485890e10322034c06780cb00be1aa42128441088a116c4c28d0119ea0a3c8de80c0930b00b48dc86dd033e087485890e10322033c02f8287018226148de86bf1aad46f638587f70f260d94016805f079a46541d64985833e087485890e12372064402f828701821c2c3fb8793019e06948ca8984a3770adc11151b98dba122424381a51b0546962228cf8a32706940d18d44a30b) (ReplayFast.packedGroup 6 0x3748f7808d23da47ac17680d7017201bc35486590ca21aac1d391e30a8647c431691df18b6173439b844119c6118c2ab85a51aa2106c5a351f180d603528f1c15b092e478a8f7c6a9204231a28efc6a90c5a40846b58d790c06477a8f6c6a92042345a8f5c6a9204247a6634917f19f5479e680917f18d9478e04c80dd02b612442868d6aa3bf0e9c32c86510d56478c6714d5187ae0f346a840998d52056c05c90c1013147261ef84ac884f024c354844506e6008422086af23ba477c06a409982b602e4354809908ee151a04cc15b01721aa404c8426a293151c121c49b093e35a204cc15b01721aa42a38099050e021c0ca805f01821c24404874b0a1a090c035870b0fee1e4c176815b092235ac1e99149047e094c689911781920a52121c2430c2e0e9c04c82ed0cb219442e6850d2252445a121c15b23d247ac0358099050e021c0ca805f01821c2c3fb87930e1220243a58707100e1e9c176815b01721aa435591e718be2cb42ce8447085211348e488db0486151c12980c9093e02c463651e982b647a48f5d14d1ae147a604c8287010e065402f80c10e1220243a58707100e1e9c176815b23ce02e43548b2d085209142a381d9093e33aa8f3c0b90d52151c86cc491093e35e2596c6a907a62cb4256409982b6026435480b9218102660ad80b90a16479c86c828f032a056c04380b900be1aa4060870b0fee1e4c04c90b119f247a40aac15518af02e48824155a162124467d861d18bd026686c828f032a056c05c86a9203e02640aa84278a1a40346ac4155851e0654689808719aa017c060870b0fee1e4c05c86a90b4a317c2a384911a2d0266048808700be03040ad80b90d5630448bf824d04a2094c0e98099223a356438488090daa1c1c40386fb010e017c6648c65006e109a04cc08700be030438488090daa1c1c40386fb02aa00dc3818ce118b20db404c470380be1694115870282ab1c2440486d50e0e201c37d808700be332c62b836d006602660aa8098a03f0a3c043819500be030438587f70f2602e43548cf919a2407c8f4d00d19ed407e05c86a90b4a317c80f8cfaa1b3056c28580b921b2479e88e8710a1b3340404890d906362cdc0ca808700be030469390958e0e201c3778d010122436467591a9234d41c615d9094930b26146ac847922a2356a4c2c48108f645446b5473f85163352285c6a90172142a387d1511309142e24f8546858f0aec89d415b82b6142c39f82c71aa635143878d1e9aa741c4043819505da354a838c0d901ba41c26a9cd1f0d52415c6a98d831ac61224144805f01821c1c40386ef0e161fdc3c991e700d61c24404874b017247746ba91e9232a167411281d30c4209128f4c289001a186c12251e79b06358c244805f19ce1694594d1b507590b1e0ad850b1b061aa439f90571ac612240438cfd16520b1c6a2819523cd2ca6594873ea3cf479c68f4d538d52415c6b183cd07a6354c2a08d74a3cf1aa482b8d63012602e410e91dd07a635d28f2cce71b06196432886ab1ac6478e2e691338b4a2dba39fc50b0a1a35b2387c0b90d5644cc19e42c7810e02e402f86ab01224364673825106820a340e981e1056e333411582170e7e1eec38782c70181109e8ed8099084e05560aa800ea3c318648e8c3d30126017c354919507620d9429791d10885477604986a923b9477e0718474a3bb123407891b9a37211126a4d0d51a912ca604980b90d56035c06c80dd1652094400f80d5091a345c8bf8c68a3b700cc04e51d98d7e35c28eac1391a5d47160648298a36334bc1a68d1282b744bc0ad51a58de61d320add15102b618b262fc47900be0db462f519580be317e1e983ac82b7056c6b68d7518be46c2163c2c721c944ce1a68d3498bf056c24e8d6307a60db4066847901ba021c02f8195043a33f414380c10e161fdc3c983ad16e31674314421d80be1aac86c825119ce0784145821d19992c9606c8c5e82af055c060415b8c5a056c28784992349056e8a8912f164a0a1c8ca850f032e056c043805f21f635ac07d80dd08fa030438387090e16201c40487f70f4e1c9c3a5879302ba18b46b5847d01ba033406880c9093a35641e99149226608fa592c50f032e021c3548b2516e2024c24c8021088946568a8806902b62dc4143912f0c5a021c2878d6b01ba065c02f847d01821c2c3fb87930e1220243a587270e0e201c3d386ef00d20334064849d1ab20f4c8a4823f22660574001c00300e9452602f81d3001a07641d6919519c144ce0bc86af04a644cc05680b300a611b2899cd6b08fa319c04b853109592dc62878197010e2c948d78b7122852c963558d6b19f211f404890d904a226140e981e12265056e0ac815b164a45248d8d1b11a8946e601080d4964b44bc592850f234b34fc8598d2e964b143c35486ab05da2c9400f801b0042034412891a4858f0b1c69a51b1a17a347a8a4c0870d560bb467e809121b246bc1288ce71ada074c0f0828b199a08ac01b914922a235d28a4c05f01ba11e438180c10b3a1c243188809093a1b548a48d62a25f12643164b258a1e056404386ab05da44bc592809121b209440e981e1235e3564899848f0c5946be355809104a200b43548499088944ce02f8d591ad63384665849d01ba11f4145822b0c621674381512f85da05648a88b71890e143c04380b90d52))) (q (q (ReplayFast.packedGroup 6 0x353635f8d7519fa03c41b24d3b81da0352059c195010e017c060870910121e7c3a5872701321aa43558d79212a31bc07882ed03b242b421688d102c208fc223809702f2094c0598c6c998f2cdc04c86a90cb219442e6909323e61c24404874b0e4e065404c8087212a0bb40ec816102c608fc07b8253190a05fc86e8c6c843b06bc10e8b37198e424c2478cc99aea1afc6bc4cc78cb219441d385cd23fe0654043805f01821c2c3fb873b019a026435486ab198e16945b382ed06521afc67e910b043d331e0ca808700be030438488090f3e1d2c39380991b0635e484a848d23b2330e1768c89a15a2cb60b08a898a5610b210ec195035e021c02f8499092612746b58d7519c6356c1b6828b01821c2c3fb879316e2441c1d68c9d07ae04ec6b941af835e087423b8c56843b087466d81af01721aa42a38099010e126c24f84971a7a352469f85a506da317c8db8791088320243cf421d843a11dc23d847f08f218b4637421d835e02e4354821d0a8d0d9604880d4865f024c220421d832a06bc04c808700be126c24f8497166e03043838709100e20243d3879f043a337c6708ceb06da4804596421d810e065402f80c10e1220243cf874b0e0e201c37d84970936033404c86ab043a0f4c1218d59199210c42168603000e353210ec087032a017c060870910121e7c3a587270e0e201c377849f0936125c04c821d1ab23324644842c843b021c0ca805f01821c2440487270e0e201c37780990006021c0ca805f01821c2c3fb8793212a407c2d28c112226317c1158cca835f128c04c808700be1aa4197821d077606bc6a28cdb1a7a065c03690571a7e18b459b8d4901821c1c384880710121bbc393879f236e0d946638d3a87771aa423e8479151106be10e832f0c5a2cdc84986a920ae021c0ca805f01821c24404879f013246d41f483bb198606bc0ca808701321c244048727237a04ec6c043bb878a01b41b283baa36b1c2440487270e0e201c37781950132021c02f91b52406000e176800302c5480e354905719871c24404879f0132021c6619094843b0cbc04c808700be1aa40668477043a351469e819720ae127469f8b371a9203043838709100e202437d879f236e001c9018cf3240b180c2258430a4071aac8bf824d18c2094c226809ca36f10cc2168cf3089a45fc6304d3b8d52415c69f8099010e017c3578365000e002c1b4807702be34ec117822b02f2351c66283f90b1e01646078471073d087623b832f0132021c02f86a9032a46dc59b80c10e1220243cf909320ae47f410e8cc3035f10cc0d74cc38d7e35b467e842d22fe1134635421d865e017c04c91b708ee021c0ca8b370182424c38488090e4e47fc10e83c50e161fdc39d80d106ca002c006816305da0efc2ce8219043e08ac15b831d19860d6c57451fd8e1220243a58727032a021c6379095215a47f28ffcce70d7e33aa10ec6a920ae1c24404879f236a47f435f819508ee033404c8087043947f638488090f3e1c9c0ca84770192033404c808718de425421682ed088e112422681611aae31b40bc8053015d087610e8d6d086633f28dac707100e1bbc8da51b7832a11dc06680870d56126424e8d5919be0a2c06087070e12201c40486fb0e4e1d2c3cf8cc9085a001c8568d4d99ee45fc1268c6504a60272664c28b019203340438447089211346a68c6522fe014c67b91b7016132260ca808700be001c856807719ee08ac6088cc8865f026435486590ca20e9c197862d0b9a322466d91f31a913226197862d166e0f4c23d80870172017c354819501821c2c3fb8793191203b48fe91b9812646e28fec70b0fee1e4c38488090f3e0e9c23d8099010e47f48ca91ff2252169421692018866113462cccd122fe31628ffc70b0fee1e4c23d809923fa465438488090f3e0f4c04386a90d56360c6b88ceb212a136421685a305da36042248d85168a10346ab51fd86da06d28dac05f236932261d383ab07620d941b68d23225235c2197c3a701321aa432c8651065e351466d8197191247ee6a491f98b9a47ce2d291238c363062644c47b0132021c02f84991a7e0db46448ce596e2317a644c7910f2620243fb879f0e1610b4060844d050a1c3e630917f19e50cbe1e9847b010e017c0ca870f166e0304383870b100e1fdc377879319ca0cbc0988075000e00d48ca8c850b4a31c2197c087032a017c060870910121c9c066809902a61aac19791a1043a304412884e51912074c3818c8a99cb1c2c3fb87930e0e201c37783d308f61e6602f91f28e1f065423d808700be1c3c8fc80c10516339c27284d9191604ec672470f8932065406683d308f6021c02f86ab23f60304143828b0e1e33441b6917f049a0eac62c82530f32113489191daa3f7017c384870b10121fdc393879323ee0eaa8fcc49908f61c2438588090fee1c9c3c991f716e246528fbc1950132021c005836d02c60bb438751f58c5a35220adc0c121d2049204cc15b0d5202e404c8546a3e701d400383aaa3df1aa48108d40a3c70b441a051df81c647c26a8c6a9204242f46a04d238d522d3e049844481330264691815b092e026428690bd1a7d2d361468cd4968f1abc04a844d08e21aac5a78621169902660ad80b90d52026406e8b4720423542892c2bb0c062b7a6a8c52d2249316e248849b1ab52d1e0ad809901b2) (ReplayFast.packedGroup 6 0x46cc69340b38c5a00260018099026a42c400490f10d521aac865823f1a4d002609a80b90d56127c004901f23c64392004c499093e04d485883d30006026405c805f0d521aac0598341056e0b14168821d0012109c600823d16bd00261e9808700be030438587f70f261c746728d350012471a213cd1f09ca324210ec3a719fa33e4646836d21b613943919181075502ce24c8003010e017c2138135216202ca09ac3d3074e000c04c86a90cb2194409a85cd0c4a08740ca81971a92342466a8d1f0916169424b8c190c06344a245c05f19aa330424585a504561b8210ec003026a189404380b900be1aac060821d0e161fdc39d873d0682435415b914119a91cf600181350c4a087411c8099074e194432c85cd0d521aac66a90cb1a4e16945b34625966e2d3486a421d800604d40438cd51982349c0ea8702826b000c24f8135032e347a09ac49f0006347c0018135043a0a1466a421d81721aac10e833d093246c4004c08700be002406041358d56126406683d3000633bc12881d30006021c02f8cd51a2633041b68037045601dc37788070f1e1b441d5800f09ca136407b8c911a3604d463b448b81721aac1a082b7019a3354660822b2201087624c80031a12000c043805f0e7e0872213d1a3043b087406040b399de000e04c80b90d5202cc03590b1000611dc0aa84270c5a122c6a4848502c203c406a86251299122e245809901721dcc88e8cc6884f055423b83a7090205848ee862d0e2105862138d6a82ab11dc23d847f08f231bc8cf84271ab1000e0018155032a42f46a8901e82ab42f40aa8003016642c4035809901721cf43168b2d199e05844504b2d9a82352407891dd1b01058635486ab02c122864508d008e7b316c39e8a4d15121afc3b94a899a82123c69e4a4d8e7a35e42478d68946733ec2478cf68e7b124c24e8d5a82ab42f400180b32162026404380b900be05543168a3301821c24404879f0e7a4274043805f016642c400181550c5a28cc060806b013202e435486ab204e058617688d10d7e03540788d7882ab000c05990b1010e017c0b0870d146603040aa8d41092235120aac70910121e7c001870d016642c404c808702aa354c248849721b210cc6b5470d893e124c6ba4161800602cc8588099010e02e402f870d1466030438488090f3e058439eccf31a8235248ee84331a7d0586043805f01821c24404879f0e4e032400180b300d60264354902705da46440b181610d7e355c0058d790a822a248ec470d810e12642498d6b1a8233ec1b6828705da030438488090e4e1e7c596400381721aa4001870d217a151c80f470d8e1a02cc05c86ab06820b4415b90d70636000c8588a4d23e91c3600180b301721cf4386862d199e351488e8d3c999f42c404c80b90d52151c3b9c6a90d56358c67e8d8320ae0bb43b98d6c8e1b021c02f800301661cf466780c10e1220243cf90b101321aa46b990950e191cf600180b32162026404380b900be1cf43168a3301821c24404879f213a33cc6a48433084e34fa84ec70910121e7c05990b101721aa42a38d538132021c6c18cfd1aa610cc6b6473d800602cc858806b0132021c02f86a91ae628cc060870910121e7c84a8cf31a9210cc69f80930e79425600180b3216201ac04c815301721aa435580ed01aa234435f91869ae7000c316490b889a242a001d0bd00052936043805f19e20a24060870b0fee1c745268c9288670db42194ce58756002c1b6812b1935322635486ab16c614d45af477589ca0492004c70b0fee1e4c6724003800600240ca901f093634f2004c003016642c46448a330132021c02f86a901821c24404879f00121c366798d3d1a92415c9028d3e801302cc8588c891466021c02f80c10006026435486ab23fa1afc00482ed047f186c5b4400999fa126c67b4003816602e40018195032635cc64a4003816642c46448a330132021c02f80c100061c24404879f001235146a484971a7e0db48db4009816642c46448a33010e017c060870d0fbe1dd438587f70f261c24404874b0e4e000c064806b013205541768163001600248ca823f0b3a094c8e54155a16233f424b870b0fee1e4c858909502aa33e2001c3d3191202cc04c80870172017c060870b0fee1e4c0018d49213a35ce6b98d28a13b1aa464a84e5180218841d84003810e017c060870910121c9c38388070dde0f4c04c8003204f1afc84a4d7380d60b241118029025d322605990b10132021c02f849f0932127480f8d731a7a33dc6ac82ed050e030438488090e4e1d2c3cf8c88a03f06540cb8d449ae7021c02f901f018235cc81382871a51409e05990b11ae633c280fc499043935ce0649026843b2dc438587f70f261c24404872718be46548fb8d3e816742f405941af850a4272059c1af01663504078809901721aa410e862d1a9235cc69e806d20ae360669f80d50d5202448df894c9ae7352466d86a90cb219441d391f8843b06bc0598d4119b6026435486590ca2123c24991fb1a7902ce05c86a9016611dc2a3821c998f1aa48108d5a843b1aa410e848b1b06122424291972125087623b862c816702cc0d78c5701321aa432c86510922126c24f90d918b647e467140b3843a18b48ff8195010e017c0d7821d0c5a2cdc06080990d521aac66383a720ae02cc6b982ed233a2da26b9c06d0172)) (q (ReplayFast.packedGroup 6 0x8ec04f871f0c321dd68688c6c8e3f1aa429a8bfe8c4f000c06b8cf500be360c67e8ce719460cae04481d90576189a163ccf507a60374001817300be0cac386808901821c1c38588070fee1e9c3c984ad23c214bc65282c719d51c3668085a519a10cae67a80dd00be2b34044832a8da7000c0b98cbd0da642c438646d3800632f414783d301ba11dc0b98ca90b4a1b4c386d14f092e10ca369c00300be30448bf8ca718aa08ac36946e1800632f4219c6bf19750cae06087070e16201c3fb87a70f26474204cc00301721aa43559151085602646588d41011e05dc00e8d3b000645ac658818900be11dc24c849f093a34fc6a28d3d06da228204cc0990c59055635486af011e02340498c5508e2242c65b409982aa4544215800301721aa435580cd08ee126424f80d70dc2026465c870d1ad608440bb808b193a03cc2728b5f065610ca370c003093e035c24e847701a203348a8842b0172017c35486ab096632d40448287042205dc0608c9901e61c2c3fb871d0246252415d8cde8133000c24f80d7093211dc066815522a210ac05c86a90d56026410e8cb71ada0224143821102ee326c07984e516be10ce194913a813310cc8588003093e035c23b80d1019a454421580b900be1aa43558099042205dc01480f3044a167462f80710f2a0a1c3ef8cfd191a1c7c3ba4099886642c4001849f01ae11dc8a8842b19560a1c04c44338006127c06b849908ee03348a8842b01721aa435586e119c2087465b8d6d0516022421946e18006127c06b8477019a02e435486ab0dc205dc014825115d20a1c596c28b19a12ba68a888cf88560262370c003093e035c23b9151085632a4145809882ab4544215800301721aa43558155196235040478177003a34ec001916b196206240b9805f08ee126424f849d1a7e35144678d3c8a17023c0bb801d1a7505568a8842b02aa18b2215c0030172036406e8c6921a232e20aac003093e035c24e849908ee03440668155050e02248a880b900be1aa435580c10e161fdc38e842b12921b8465c870d042205dc2858c9c9293000c05c805f0d521aac65a821102ee326401480f32376048a370c0030172017c35486ab013232dc6b6821102ee326c285c0f30ee910ae0aa8089050e000c24f80d708ee017c060870910121b5424e8499019a454421586e10a1635aa215c089000605cc05c805f0d521aac65a8cdf1ab205dc0ec842b01e60404007803518f91b86001849f01ae126423b80cd01721aa43558099196e35b46708433842205dc64d80f3057643e20aad151000602e43708433216233ec6558155011e252450dc0ed23e125260018cab0422323435486ab011e02e40bb810118e600d40b9805f0932127c24e821d19fa12cc467c42b11430f4c272807507561cee85f86ee82c3000c05c86a90d5632c4679808f02c110ce31686e10006033424c849f093a10cc259821d01ae0a2c28546e181b203748f4450b811611dc001805f01821c2c3fb8793013232e43868b710422441c64e44b3800602e435486ab196a058467b4433800602e435486ab19520584668421d800602e435486ab196e33e40b0d10302ed035e0cc819d1946084465d409996e201c602f808b0dca317a001c00321e242f4001c00301ba142c10e86e10172026400180d901ba142c0b086a923ba035c6a48d3f0c06286c0438099000602ec370850b01ae352406e80b90e7601ac5968a8901b205848ee8d3f08661e843fb879323de32041b68d4500be01c41d5813b09b2350a06bc0b90132000c06c80dd0a16058439d91dd0dc2035c35486ab05da2da446891f10922467405c80990006036406e850b02c2035c39d86ab0d5223448f884911b06279400180990d521aac0388b450966322239dc6e10172026400180d901ba142c0b086a90e7631846a48cdb0e6e34fc301873d14361b842858d490172026400180d901ba058463087371a7e180c3548071045e2eb41ff8d468e7b336c6a486a90cb219442e68d3d0b4a306239dc6e1047202e404c800301b2037428581610d521cec1d3873d0d7e40843b9473d8d521cec35580990dc20bb42858ceb0e7a27923c7c7eb0f0a1e0c1a5473d8172026400180d901ba142c0b086a90d5601c41178b4507fe361239dc6ab0d52026437082ed0a16196432885cd16ce279428586a901321aac5b4862119d6197432882151a722b5c09c82de8dc3000c06e850b0dc208768f6821c8dc3000c06c80dd0a1647ac3878b6b0006036462c80dd23d6142c8f380b901321b8439d909300da353239dc6a90cb219441d385a50b9a25246a646e18172026400180d901ba142c0b086590ca2123c2e690930b4a1aa489141618d521aac68b8d411af247a417686bf16d235d43018d6b092e0582285d1510a15189686487908a17000c06e80d901ae026405c86a90d56345c6a08c6923d20bb404688cf01aa127c38689e50006026435486ad0d5601c45a28c8909fa1592245d17d15d10eee87f8d26847f43dc6754009888e1302001c00321e2000c11f80091a2e08742488c56847f000c00491511a2d0026004847b08fe11e41dd850b18dd08f617682bb15ad02ce35490fc8013000c8788003016600246848d0f1a4e08f462b91b2847b000c24d91b28167002400191631a1d002600190f1000602cc00480b90d52151c10ecd09026b) (q (ReplayFast.packedGroup 6 0xc3579151026a306c6588cb7185632a46438cb900ce03a415d823d093a0354046817302a908f66548c8705761aa48a68cb5197613942848b14826b02e409a832b00da0e9c24e911d22a2197432882df0d521abc11e80e901aa023423884271a7e318c6a0890b18c1109e35486ab05da227c46888db119243ec21482bb19c10cae32e865105be453411e832b205234a2195d14d0d560bb41dd90fb065633846ac8d6d0576139456a43bb89160734163432b8d5643ec2878ce71ac60aec56a84df029635f2163c6a90d562b5c6448ce70576328a11ec65d0ca20b7c00186a90d5630bc6148c3b203608f209ad1510cba194416f80030d521abc6188cf319f23344646806701d20aec09a849d01aa023446088b102e711c421488a8826b3234354914d19ee33f4272850f162902e605c8135048604dc0b94243a386306a10ec60323c9062620a85fb211202020b9c0030d52196432886ab185e30ec6228c5105da180c5b4901b223a17348998c42826b18b4001813502c304dc6154135893e000c8ea8135026e312a09ac49d221a11dc05c80b321c2058440487090f22030409b850f093a443424f847722a2000c35486ad0d5630ec6238c4305da0db409a8b630276159209ac5350269058623b81370f3e1d2c393850f0006330c61d413589560eaa05cc003026e30c2059c0b3050e0a1466d40b3965a33ca04fcd2f0133143c69a4003813202e4355833d0006070485c40038d56026405c833d000645c204cc0991a12026404f912f0d52024c05c86ab02c205dc0158445092e04d204fc189013e42c404c8003043a05ca04fc09f0132000c05c86a902c20844059819901ae403464c40b38132027c0598189166e02640b083bb01161aa4355808f017205dc07982430422017c060870b0fee1c7402f8c910656335204fc1890132000c0b9809f2162087211fc2c7194908766898cef0c06349a04fc1890132000c0b0821d01ae10ac04f84b2843b02640c48b3702c21aa4355808f017205dc07980290422090c10e854703122cdc04c8161011e084412186a90d5602e40bb802901e608741d3871100be142c060870b0fee1c7411f818901322cdc0b082110d521aac04780b902ee03cc12183a70e22109a285c651074e19642e6808b1ae2326c6b6912909ca24f2213cd13231a3244213808b227508763558251043906260c4862c8857000c05c86a90a8e035a121c0b921a22c9211fcc8b227204920c4c099093a343c04c86ab019a1aa405c816102ee00a412882430202000c24f80d7092603440c482250b3a08fa121d1a319dd08fe38f8d16831302642498d171a2611dc04c873f0006127c06b8493119d05860018cac8133000c0b980b900be1aa43558099047e32c48b58d49011e05dc0c4802b02c2022414486031a7e415c2228d3d08ee123424b842b1a8235141e9819b0ed105860b0823f847e02e43548547013208fc05c86e10d521aac285423f847e090c06880992162189c10886a90d56033405c81770052197432886d3a3a6088a313c00302e602e465c8cbd23ba453a121c003047e12cc06b80cd013205cc05c86a90d562cdc1218a4d0c4e08440bb802901e6094451986030da6415c8ee8d5a8da70874215848f1ab1189e65c848f196912ce066800302e602e435486ab0922436424b8cb91ad605dc301802904a233ea121c099047e02e412191dd1991090e00180d701322cdc066817301721aa43558243042205dc01480f304a2087406c91d70eea180c8688c66848711dc066800302e61aac65e8ca9196e453c0458c1122fe09446538c5503a60364381423f88ee03440668099000602e402f86a90d56037411f824301ae12cc8588cf50c4e08440bb802901e6040411286d3084a415c8a18c9901120304111870b056e1b62369d0b119ea000c06b80dd094611dc0b9805f094216dc369808901821c1c40386ef1142180c3198d6e9143037402f8c851b0a00d41f580748da734043198cfe8967000c11f824301ae026459b86d28487033400181730172090c88e84970966180c6ac46d381ba11dc06680b900be1aa43558627042205dc01480f304a2087421290572286337c64c80890576439a10ec477000605cc02f821d0112030438587f70e3a1b4c3018ce10656326a369c05f194a0cac675421d88ee033402f821d19a2323404582bb018243a489f462781ba11dc066800302e6017c35486ab196a32f482b914f196e30448bf824d0116329c62a8253018200dc226911b013908fe06880cd0132000c0b980b90d521aac369821102ee00a4080825119ea027c112859d047e125c313871f87a6037423b80cd00be01c410e8c7f011200d43b4423f81321b4c04f80d10d521aac06680b902ee00a4112859d04a233d41e980dd08ee000c02f80d7239e022406087070e16201c3fb86ef0f262ca204fc6ab019a1aa405c8177005209440798211000605cc04f8497047e189e0cc8ca519360b1e3018c8c847f33d406e8477000605cc02f82c70e1a0224060870b0fee1c7411f805f0b4a3294195c2bb02450b1e06e8477019a017c0388d7119c208741958c9a813f084432883a70cb2173435580cd0d5202e40bb802904a233d4079802b217205e41e980dd094611dc001817300be035c2508443088e189c16391cf0112030438388070df61e9c25685491912) (ReplayFast.packedGroup 6 0x197432c86510d5605cc0608c4519c235c40c482df19360aec0da8cf904a200b438585c51ade407438641b59ae21aac176861b15bd06268ea80c18172069406041598c064622060c65d0ca2030416f8173026a0e9c05c8191019619643558189047230448bf824d04a2094c016815909661c2c2e2901c82b30e9c04386590ca2056438585c5090906268eb82ed084e1aa43558adf15ae180c87941738dba02e20b0c6a90d562b7c56b842915a104d604380b901a644343168711026a34fc66d8d491a7a459c1b685a50342325407d81610c0633cc3878c11198a00f400786d510121e44883919282c3034c316873d0a1e06946a241358ca202e4069862d0cb2173432e81610172069432e865101820b7c09a80b901a618b432c85cd018e033c25981890c4e0eec0dc848a826b194405c80d30c5a19642e6865d026a05866708d712252068416f8c9b0576186c59541358172069432e865101820b7c05c80d30c5a19642e6910d010e032c35786ab02e6473c608917f049a0944238842b04a6074c07d82c7095612842878703235a122a060c1a1017304d40608cb1197a02e488e8432817302e404886ab04a2007c00180c1185603a406a8135197a32a465b8cb122fe197432c86510d5e173465a85a502c20b7c64382bb088a11c435f849119750586060800302c1030609a86ab01720244128801f000606d461d8d4901d2035406083a70e162a243198d46818302e411c81b50e1e3044662803d19b6018c09a915b1a9234fc0438b370d56024412881d31a7a0db42d2821d192a03ec0c9800f0daa202438487910182441c06d91ef1a890876001821d187506d604381350d5602e40488251003e005c126825322fe304411c865d0ca206540da83a7223a090c19580e9043a035416f86e10e1612146b78d710e1b18cc6b544858d5e11c421584850e1a0aec671863319d11c3622286192259121667582bb09091c2e074801f002e1c1e20280808dc303a41dc8080890b1aa46bc91e721e6113457f432b80060564622424381e2123c06a421d81720244355824304a105660018c51090a30bc0318158836b065404381350d5602e40488251003e45fc354865d0cb2194435785cd043a0b7c0da86e108e20cac6708c9b1ae244a415d8b210a462c0a195c6af22fe11c40488c110d5609341298251003e021c0ca832b0ca219642e6910d03a608e416384a10e06052466c4703857632746298329168d12868bf8239088a1c0c62c84a119c51116354844516411c0e2d28d5b18ca1286226862116091116595842916050b1e0438ca51af2479c8d38d6901f611120dac135036a1aac05c809104a2007c608917f049a094c09a8087032a0cac07486510cb2173406a84a10312087432e82df002e189c1dd808109760ca416346278ca219642e686a90c4e33ac66f8ce719d2143c2cf8b208c4f1aa42868b21162a44d48d08d6886571c448868003188a056437084b2843b194409a8711221a1aac05c809104a200a400f824d04a645fc608865d0c4e1b8410e832a8dc303c436cc49101a9189e09a86ab0172024412882430967000c62886bf189504d635580b9012209448bf80030cba1944357915108e218b424f849d026a32ec65a8cb1196e30ac6548cb918aa090c22682df190e0aec2728afc826b02e4316849d093e1abc8bf915108e21aac04882510472000c3548135187634fc6a0870f1a8a34f4121844d0a1e32542728bc4826b021c09a915101720244355824d04a609448bf8c11221a45344c2832b048612cc6708c9b1ab235ac6338d6d05160aec07d850b89ca036c89d44b3a29a194432e82df0c5a032488680870d5e45fc8a884710d56024412881d3003e005c1268253182208e435886a90cb210ac07d84ab0a1e18a404085c90966050420882bb031e31c466e8c5919c605ec22b899e89671aa458a84e509b614d46af84fd163d12ae6ba8d63199a31ac222c36d007a113406d809d001e32cc37f442b8d5e11c435486ab21f63274629844d16960ca457f432b8006056462242438052007c32e8651043b04f416b812e82b3000c6178c47185a3094145803d089a036c0aad17b013902e632c86510d5602e409a8243032a407c69f8cdb19e6352488e86030b9a34f439e85a502b22dba09ac1351962453406b4135a29a407a05cc003017204d41218155043a08f4354832b1ae21afc8068d6c86570bb41d3865d0ca20b7c35486ab065610ac2228b69047e180c15d8cea888b0e9c19586a90a8e0eea215c65d0ca20b7c1d3849b084f0eec3b9848b0d7e0d6c69c43bb8a1e43ec15d8ce686570bb435486ab15ae2b7c28786032292360a10ec003043a08f661d81491a51087632881350cb217340aa82430cba02e416f86ab05da08746708c9b1ae244a415d8adc843b055409a82430cba194405c82df02e6441424882ed043a1aa4355832b047a2b5a195c6510cb21734355832b19d6180c8b08cd906b62cfa195c6ab05763264652823f226508f606480d10ca219642e686af0d562b7c56e8603085233ac6b48ad10b4611c42368d85008e40aa10ec0030d5630bc614912518a105ce176865d0ca20b7c1dd850f043a360a0aac1350486197432880b905be1aa46798cf919a2323468082bb02aa40348cc41558d5219643288cf70b9a1c342868b20826b197432880b905be))))) (q (q (q (ReplayFast.packedGroup 6 0x1ece04291da8f5b0fa470847a58d5241023d1c667206901de02f807680e7017c039407980be01e203ac05f00e901ee02f807a82bb021c0ae421780c6085a04ec08501390906044824082bf021c0af4163810e058a1d7c065075d0eb603283ac885f022c21743ab80ca0eaa1d9c06507650ec603283b08437018c10d421f80c6087a10cc063043104ae030812a824b0184092412780c2049a094c0610251048e0308122885b022c2164431811610c204dc0850135091604482448f3f1ffc3f8479d8ffe1f423cdc7ff0f351d9e3ff87668e871ffc3a147938ffe1f1a3a8c80b0ea11b5e3fb86d68e2f1fdc38b478d900e426a368c8070da11e16403879c8f071e143c147718f0a1dc23b0c7850ec11d5e3c287568e8f1e143a347898f821efa3bcc7e90fb51dde3f487d28eeb1fa43e446e3901e1b8a3b9c80f0fa91da640787cc8eab1de43de474f8ef21ed23a5c7790f591cfe3bc878c8e6b1eec39a473d8fbe1eca36ac8090da91cce40487888e5b202439946458fea1912393c7f30c891b8e3f68644801f1b8c00746df8dbe003a36dc6db001d1b5e36b800e8dab1b5400746d18da2003a0d7c063035d1c9607d871f80c2434a38ec09120c114fe2ab853e8d4f199c35347118cce40f2124c09104911c3e333903e8e1b01b480c470b81de40c221ec093087902d604680b48163023405845958cd21652111c06b044510fe049843e8887024c221422780d6089a112c06b044908a6035822884a30244128424b8122092a127c091049d0c1635583048d3f199c34f45198d52146228dc6a90a351476354851c8a2f1aa428b43bd80da0ef2097c069025d02be04680ae815b023405645938cd2164a2cdc6690b35165e33485968b3319a42cc408180ce0202350c6670d411a9633386a48d47199c351430b8d560c2a183c6ab060d0c0e355830282e3023c0b8416f811e05ba0bac08f02e9147e354851e877f01b41df43c180da0f02384c42501ad1c0e001913c8dcf0de482146e1809640ba369c0eb206d19260018c508c4f000c625450b80063122259c003188d12ae0018c448943000c621448b800630fa242c003185d10ce0018c2c8857000c61444298006309220cc003185510060018c4e8787183c35e424d8ebe08f63f48754842311a42b141778c2609ea0b9c61308d9058603683c282b306942a34135834a151206bd0bd013102ce3bc87a4813f201c3924099816634bc04c80b31a51026604c82110166067c32e865105b2027c35486ab011e05dc00e80d6813f02640a9865d0ca2084405982d90dce1ab404f86b106c60304354819f2172434432486af02b2058423884732042052c20586a30386324c68f8d1b09b62bd458e40d78052088a059c189013f027c03580990422023c354865d0ca21aac0cf817700521b4a04fc099011e1aa4355819f02ee00a404f86ab04a1027e04c82110cba194416f8003016608f435486ab011e067c0bb80f3002a007401490b901da43440a986e70422192432c86510d5e04d412180810382056406b809f2042408c20a84010b2611cc2e291d7041a05cc5468ccb1ae2319c8948255147d027e04f86af08e205cc67c8d71193635ac63380890332048c23f80db21d9035e35486ab011e05dc079801d02a61b9c10886af22a203542388477093e127406b816119f2326c6b58c671ada3564044850a82c30584245415982b2324a121c003187104d61ad81490916000c3578c2f188a30a461882bb0852180c09a8c5122a211c211fc0e9053105ce245823f085204d415d8cd10c0633aa0b0c4290269056615d8cd8826b058457140b983fa404a04fc06100c6322a04cc099000630ac0a48cae813302646948243013310ac32e865102b202640a4813705b2027c05c8d38813f197432882d90916453404f409982b2026409a41598182026632e865102e610ac163813702920b6469c8099017305646974099858e052469780b900d642c421582c70cba1944358824d0d5e0cac1408047026e03b40a482d90446074c1148081011a07040dc80af23e2111c23b83b901310cae0768294858f03b42428298849b05242504173800605cc05c824d22a203b4035865d0ca20cac2158433058e011c09b814908320b64223822303a60a6404cc149050e065405c90b121c21aa40e681c10a7a44641298a430e9e1eec39687a3013247041b6842c858f052407690b10d621abc25082c6888b068406a44198cb2192422286af09421654126915101da01ac32e8651026e020416c814b0446106401683a2894301ac32e8651211a04dc16c443385da09348a8832b0006310c219836d049a000c6219151188e111462783d100ca0bb414380ed2162438432486a90cb21abc3558485052242641298c2d0b2a075c521874d0fee1e4c1d6859d0c62127c80d89e50baa2d92242c00306b630e2222c5b30c5110ce0019151188e03b435486af0d563094238844d11922d2c80d81a5093e47c2215c0b9000642c4618814919e1109e0ef820c8777077c105432b890211e46ad42c785020a52126c49d233d090e001814918750876033804b010102e605c81891a09058618f816082b31aac1768158836b126c2e641898006052461a4173988a052469741358d621ab40a483628183000c61a40b9817203043bb8cb081830304001823c818304d405c80cb0006) (ReplayFast.packedGroup 6 0x8546a1c6191e65211e42386890ff6200483c874522ba21fc44b90051071240e422835f1206217406688610c5618647e64903908a0d7c06680930122240c7ac8fbb0c5625a43018fcc920721141af80cd0c56009411189031a6a3f3269fc7930fc934d630c88c092070854798485592da176c43248459a7e21142f685d710b9211669f85cf06be0334481886510ba1b2c2ec884f0c62211430e87a31a6a2152481c5cf06be17bc2ed896d120614043874d3f919a0d7c06680cb1a7e19fc1a08d4511860ca46a1896e9a8b03342f6883b065221846a1c62d0c363e8269fcd3f1a8317b44254d3f86be173c69d892e9a7b19fc69dc6cb0d4122b645688cc9a6b033406585350a8a3f2a485c90b08dd34be0e48525106534a62f985929a4f129431a4d1f8126023c28d4d1b850a1e3268bc0250445344e27f86a2915b22b443780cb12520d04687c329019a02443168c64916b4024361435f86be21bc1ad88b49a130c4c67cc66919eb184435e48b58626224e046809104fe09e43088ce891031dd43af42b3853a0aca1afc2e7125e0d7c44f883f0ce622040fc829d11260ac2423c6730cde22f21afccef19fa07040e6835e903f095471c435f86ae0d7c1a7835b004a088c40f88b519ea211a45ac5291169211e1298013004a081c046809119f2222433486bd0c1e211c04b8e311c520aec71a4cf5847624a2411c0cd0196024c04788218a8a146a40fc2530026009410382230122208c40f882103f233d467c82ed1de1224e3b0880519f5222644481f903fe2162444c83903f6224a423c84703f22222680d16d19f533fe2b4858299fb032c0498341013133ee2f6868899f33bb474082bb1dc533de2f2858299eb023c75f4cf3802600941034cf18bca2192677c0cb004604ba3b7c7790edd33ae061829899d3004c012820c99cf1bac31c4ce5898a11c254bc03300ea2a5c3d94ce38f3e204a670c0c30529337e29888d099bb079c1124cdba33642ac0914cd580a602c2668c1ed03de1992667c1df044933366258317015d332e03181d50da1332606e8ef8998f06a4180816e998b19d43614cc381da33060d180d499770d6c1494cb981da32ce0d280d4996307841274caf9ec23e5c0d1835106710bbe17787ee995b0d1c3be877f20f245b47ed480d901a1fe2653c5e10b0e329680886888b0b15a42c24ca386ca03540479052993b1bac4004c9b80663266226809a992b143c216415d832603ec0ae4c9381ba11e40ad4c9181ba46a2646c043022d1c561f180750e2a045a645c469098532261b8805308d602c430883a282b701840ad4c878b1e0832642c059005d32060eb82550ed531fe2bc8c7d8d06199263bc0c90c5931ce2cc860f0c2202d2638c1a7020e04ba637c60918db0c6c11c830298d718fc36042ff867a0bfc544427384e631a607180b098cf418c3bf4c658476186c7ad4c6386620a9418149cb9396273c2f28ac8939717b42f089ca98c3176c31b4c5b8c3a316625484c698af13fc35347c38ace160a3b4c5a90ed21f0a62ac6cb0d79314e30d86c298a303942614c4f8d960b9c35143a58b021e4c3ec439b873600641d24c4b81ca02c2624c05308c6311e1b9839c988b1a7c329859485eb0c7c17a4c43815630fe0b5818e98771b342b24c39853a0c8415f4c358cbe16542c9805906ea0e72305c61b0c1530c618d8304985f05ac28c4c2d8aee00ba615c66d0d1530a63fd868a984b15dc2ba802e9837194c2cc4c19861e1af2608c67120d61a2a600c31b068d0bde14f82f697ff022c0448bac978b45b43ec4bad8ad218325b7c30122ad2d860468b6096d700541034b6986e20fdc82747278b521ddc3934b6780a602ba5b2cb6703262d925b3cb671cf6066c76d4b67833206540ce8e7c96cb065c0ca8ea696c71bf43c846d9834a03bc36c412b80c213943df904d02552d7e334820c969b00e41e683ad0e7601d25a5cb4b1efe0f8c7bb4b4b879a0f5c7bd4b47808e02ba5a2c61308e52cfe0748b37809a40b2596c1990576048a595c0db007e115c04e44178096105c04047d388261f4a594c0f1052916f601b80768b7312442a2437d8056040c08281610b7216f4332437b86fa0dec3324b258abe12f2590c37707392c7614c8aff86c20d6435e4afd891e0ef23fac2730fe9085e0ea91a92152085a57ac0f105312ba61aa86bc95bf00cc1ef845700ea2b5e54b809a95130cf419f831115111116034844495ab0d4460b4acd85124452565c35105312a3613986bc95130a948294a4d836239ba521c367075528fe0d68069229528ce24d816093cb429c08b499f8936413a4c2c29f05e1252622b809a927b00cc039490b8742183c23848cf891e413a464c75d056122a62c787f2914342bc10f46db824a412c36d42dd81c20b7213bc27704ea1af2407c371209d202e82d8206901304948c5815e900f0dc40b047ff8dc61d623fbc36707591fd623480b084fb127406a427984fa1aec13c47f386e20fe41d047f180a2038413a87ed831a02b23f4c58f07411f7e1b883a086ef0ddc1ba86648fb7065c3c647d581de12fa3e9c69d0bfd0b76262821109810b5616a865705b91f4600c903a82ab02140aa47cd80da41223e4c057207501c624080708f8f022452147c181ba47223dfc483220d1ef60428aca8f77199c73b47b58b9e4152383c06d0e0d)) (q (ReplayFast.packedGroup 6 0x161a6a7d0891a9d4276142910888cb03440628464a13739f47c35099901a2ada84ac06d00ce37a46f783cf1bd9424e19c8df6a11b019c83080c0a113008400886690741119623284c0a0e3031414a506181a2019c0108d2309571c24255505582d60a941825051804200441d0860f073941260fe888ea08708ac7825041a0f20aca81fd03f07d20fac7f9503f9fd60fb47f7503d804200441ce503b878a360a0eec1dd03b61b8a6cacd97079e365281bc5730b2940d630085ff0ae61662818c0c50c02184414a502f851641c22e5d0790569171e2e586530b8d31ee01080110cd20e8463d502da05a0fb41eb8fb4a05b3ec41ec8fc6a05740ac1f283cd1f6940ae7d183d91f55409e7d79023879a3e9a3f4c02100221fa273dce771cf538462c78e109fb7163c136820a9e2f19b43604e218c2602ac23a48ef86da10b246fc75b0ff5206e0ff858685ff019c042808b103636242318dea85fb23bc17e88df05fe388434e80c500da019c14c8dd707a63d82786c87d1bd13bb603680671bd20f446f942ff91de38846fe82fe9c433c5c17e48df85ce237a70dc03900ea0e244afc7330de1237e17e88df0a0223bc0368dfd1f660f4c47c48df81a2033c03385451be122de7ed884890fb0f4c1ef8fa28f331a041718d3a85ff01b403382ff1fee0fac70742ff87a60f4471042fd9bfa0bf4477806b00ce004400f8e1b1e922124115822f1f8a3c3480182e512be083217ec84900da01ac03482fd0d9641d41738dfd1e5e1a8c7d98e9f0cfe3bb217ec7990d02033c035806905ca0b5416d9039067a0bf417f479991de128c03680670022007c3cc88df084217dc2fa820d10fa22dc0fe80c5053201b40348ef51d063bb626f8eec9cff0a7446448df8f3223bc062806d00ce237c1e783e90532377246fce7f11be221c45288ff203b0a740fe82b1203741e4771c77d069539fe036806712be1eb44528215120219fc71a495f8be2257c2548ee2969b0d9c5a6479991de128c34280c500da01ac0338011003e407421085f7041a0a646e1901f08f6406c035806901ba408c73f84df09ea1cf43cc502380d601a401b8e8700ea137c37a873d09e9407e036806b1e35407647788f9203701b40358067079e0fa46e448ef9bfa23ba71cc1fd1dc91ffe3ff82b092bf17c42fb8e38916f22dc10a895e90fb21f410a8894a0331f0c806c88105613ffe18d82de9bf703440628dfa9fb7248410a88aa9dc722cc10a89549bf717dc26248ef9dc60b9c4778dfb1d673ffc57a8f8a9bf701a46fd8eb31fb601a457a8e929fdb1ccc1c34fdb85ce3b8a79ec8b312aa08544294dfb9dc60b9c0368dfb09be3fb40368af51f0137ee77180cf1e7a3f6c17382e5067e37ec4574fdb9dc60b9c0348ee3019e239c7ed82e5067e22bc1908ea69fb7239c7718f3d05730b9442688af111a08ac15d82b911913cf6067806b05ce0b94473833f115e0c8479d4ee391de37f4034806d00d63f147df8fb31d3e3cbc26f8ee30cfe1a04776c93b115e08544264ee38d461b2c57a8f689bfb034406785449bf701a40338da9057637ea6c2cfb30b4a3f2a477c8ef0d3a034406785010a8a3612477c0cf11de0b9c1728849067e22ac03388e311160c846fe48ef9dc622ac7bb8ee3019e03442a285011dda3cf419f8f9d11de3f6c1d489149fb70c8446f48ef864223ba7bbc0d100da01ac33f8f3f8c5a172a79ec0cf01a215147768d3b0cfe245478b83a912413c5e28088f89ddb01b47d94ee3819e01ac03482d50d020b6c69d82a5067930663558c189db718743604dfd853a19e48378811102641e43b382b1057a08ac1168dfc9d9b0c848378e81868a1e0c40b4e7d818a0a6273dc06b1e3139de1158eee9c73229410a89009c6b01b40358e318ae61722714c06d1ec13846008801f041936167df8d8381a2031426247998dea1e541e987989b030a946bec30f060935e61b383c9075535d60ea828d043102fe1d680bf043135ce3c587a09ae312741de4d6f88c635b61b9843c9ad707a41114d69815a358e18886bc9abf143c0b14d5b870219926acc285043d355e06f80809aa741ac34647738ee61d62631c30d18c535463fd87c50b013536355830d0d79352636690509a6b15a42c04d2983460d9267ac66d0d0d25063f1863c927f15cc69449078b2a164c02c8c469173186c1d2c569074a181a43fc6190ade181a423c3170c2602ac13f4845871e0e5c017458986420d1a20bc8cd06be03340658417107621741a08631065218747d04417908a211c20b88bd0b1222e448387c303fa21fa483c845082e22f469a89038f8a1c9e3f186368b1322b43658667062633f467a4417882e23341af80cd019624fc0e683410a8a255c19485351f39105e46682a306be22b442288470d96199c0128223062633f406680c3011a009c01180910cf60854481861112820a041578d3b0d46163c20b85f70b120ef433284c9120e18642b78726920f241c6a3cdc51e4a0f347934903842a0d7c42389031283033431588cd108a211c012822319de032c01381610682351c34a83291d163cfc79a8f390c32137c4a04d478122023c78b8ecd05da3cf2481c6cb1a761a8c28085fa908f211446688ad06260d7c066808d0122240c2fc86110c560a040f988469a8b3c3c79486031e65211e0128223108e25b4461886512de) (ReplayFast.packedGroup 6 0x367407a855b1bda061c1e38de71bae0b7438d86fd1dda01ac6e28c370486031402e90510fd236ec0ea86d506da37ac2318aff1b12036c8c7809c86a7019c10b83c50ab637b40c383c7207a379a17fc21700ce061c2ad8ded078e379c1e282ff088e40f216ec21700ce061c2ad8ded07a242541aa80691b3a03d40358dc5165a0bec6f8855709520bf484c895c842f085c06c818707a60f340338243078a0d4c7b28f5f05ba38da1a9c21701b2061c1e683d7078a03440628353098213141ac84670abe3ea21acc55f1c990d4e0c383d3042e03647258d3100ce090c0628299052a0d841ac8a8c842f061c1ec83d300da01ac10b8353204e3cac7e091a91c223c121a9c217030e0f340338243078a0344062806b06a634ac79291a91e023d7c14a8af504de3524262435386aa00d410b807300ce090c1e2835308ca384473d446588ca422406880c51b062bd2230c45b09810d4e0368d952059085e0c383d907a60d5401a83c501a20314036806b00d2017400f86f10dfa085c815902d1e623a847e0855f01ea12fc223845b08ce3eec727836d013a0d5c129824b1eb1085e37787190de2061c1e9835500d601a410b855b212a3a7479580f5165a3e6439483530aae0bec7df435386aa061c1e983c521121bf401a802100220e74067801d088e11842318e4b013605e40bd90391dae0d4c2b0472986aa061c1e980691d3a03d40358f2b0dde00d41e28fb901160db466587e91e09156e1e280d1018a44ac0338355022601a40a842fb833613940924217830e0f4c1e683d71f523e9c2af8187079a0f4c81d8fa6830f0f1406880c500da0bec10b855b030e21f439441878ab60bec0368217078a034406281871f6a0fac394d12b1f5d15866a6816e830f156c036821705f601ac79383c50022007c6c78faf01ba061c37791a9190e3c0a0c3c21705f60d54034806d1d3603d41e2855b1b1e3ebc06e87290aae3ecc0cd847d10320c6c2b08d2d00ce128406280110e32027c09182b71ec232bc1a882eb1b261af40c38311061e3b54056815d02f6391a394c21700da3d8410b82fb06aa01a40368e9b01ea0f142ad8d8f1f5e03743948fb3033611f440c80c515952066034806d1d3601ac793805d05aa3e5c14582bb1032439a394c21700da0f140348e9b0ab6363c7d785cf09d201ac793852d05fa12a44ae872906360aec16a88b28e5301b47b08f9706a2354c475455b86aa01a410b80670226054210bc2fb06aa0f1406880c500da01a401080111a962d2c0a68f7f1d1e0fa41f68f7d1f06085c25f839f0ab2163c7c0855b184d085e036806709420b7471d80d900d63c6c22382170de246a47088ef4842f036403680691d1e01ac78d8035003a1bf404d809d1c2205e40bd855b1dea3b4412a87291ea2085c66382bb1edd333622d839c85bb422406880c500220b742338ccc9ad3066c0914b4b85f601b45a5814d1ad12d2e6a5806d078a363c5a54d93818a008400882970c2618441cf4d699ad20fa41f18fdc9ad33f7c1ef8fea9a970d6c73e4c7b833240ba3f8c3e51a951ca6036801d05160a147b78cc71ea1156e036901f04563bd217dc2fb12290d5e04481d90da90bee1aa806700da01a46d080f500d637246f48c4109420f1406780c5004200740088c7b1c52382c72f8e0d09b60f6c7078e010ab6398435d82fb1bee2cb438d90a706ae1ca46d88d9302de144c1878d6908e20e72394c06700da01a46d080f500d63724596871b214e0d5c88f828b018a00443948d8b0fe202b41348dbf04a637440ea87c68e5300ec0bd811686af019c03680691b4203d40bc818d022e00ec6c542fb86ae019c03680cf030e36c419e86bb00ce01b40348da101ea310425080c500220bac1878d691b1600ec0bd815d022e1c5c3944187819e00740c382fb02dd398603680671882128482886bc9cbf019c036814d1bd138a663d806700da01a46d085590abe383c26d8e0c98f7019c0368de900d2368463d814d1c1931ee26d84eb09de0bf44ae4ae98ae6164a31dcc9d0c751d5629c87550e450d768188e7d06ba2ba21aacc7b029a0d526cbc61d0b4d36562af903a9b27033c00e90671b230c440b84c7b98f60f141aa8d8f81a203148954d8d9b1e39941e98e6698f70d5463d81451ccd31ee63d806706aa0f4c0a28d8e98f70d5403681451cc9158e338868a86ab36341aa856318f60f5c0a18e609b1b0d5463d806d0286397a63dc56306aa3d9c1eb8e28984f136c426456386aa019c6eb814306aa019c6c64355878a0344062806d00ce41841aa856318f6364c6138d970792364457a84651b0739ac2624c7b86aa158c83083c5018a36541e683d718f639a46c18af508ca39ae6a482949b2b158c0368e6506b62bd22b1c06d0ac6365473683e91cd536561eb83d31ce5158e03680671b2a364a1aac56321a242541aa8e7ca1a31ae435d906115fe2bd22b1d061078a0344062806d00ce050c84a90d11bd237bc61b83c91bce158c26250d1a12a41841e280d1018a01b426290d11f6234b41f185631f45434684a83c5079a0f5c6a78fa90ac711942b1509580da425486883d721a70f4c7de50d19f62432e1f48faea17301b403390ad0f6a42e41e78e18a15b0f5c85650bd89ca24d285cc06d00ce1ed470e50ad87a60f648004c81850a32027e2c1431f8942ae0ff82b51102))) (q (q (ReplayFast.packedGroup 6 0x2c242908b0aa1fb0b8464350fb94c6148453250f983f2095a87bd0f70a4214944d350f797ba14a44d250f3a0d61a225a5c66d17ba2f84872887f0a962d2a876c2a5061543a60ff90e7864239fa652cca51a69439643f909f21b543860fe8e7e936f07fc0fe89b69b4f15dc6d350dd844617226b1c6ab1ac5436e31086750d8130a614e87ef1851301629b8c04a1b307ec80950d781c202b2774c2151dd11dce3b982b0a1a307e450650b9854a318c198868105c6139c16b50b78d020b8c16b4c798ace19bc63c4e4d860a1a2c18d8e4d0ff130b62cd8595073230b2858cf5117cd42b67408f4aa1370c4421b816b087614643318305049606fc00f8d28a12f198482c507d8d060b6a46fc29d11be1a2a6adc4e7190d34ae63686c2999707fc657c29d056110ee1888cca849f0dfc6ad41eda0fa34ac65784e70126093c188816b01a610ec8238519031e41940f686550262050c0e082db067d425624c80d4a1130c3415283310609421e32a8518a0fb00a4125506180422292828d051133a149c4d350518a5214ac5dd503f80a202ba81ec9af0a562f0a81dcb790a56264a5dbc4ed176d40c625185648f8707f43e14c7f8d560a9463f502f86f2125421f502d9d0241f2815c48d0989409e33f85cca03f2d3c2468474a033034c19f4bfd8a6a2ff2805c31318a9401e01089089b070c846c14fdb80520942680c60b141634043ec4fb3970e2df47c18f9d8a422dfa25bc4b701a93e0e33386c90d793df683f868a9ea313b45ea4f4b8cf20c843614f47836603524c2c11302a6063a0f5c1eb13093c0e24c8f029e830e041b985929e1707bc0f085949e0709440168b4e9e03175c7358eed9abe204a76dc393127d3b4616c8eb3834e041c0b84eb181de1312755c8df0d1939f62f086369ccb17c42b98e6495d317c45744e7b8fae39ce3f186349cdb12a431a4e6b8cea3b6a734c569186d399633f85c29cc318745fa4e5f8a6214d45e844f189da13c45cc47b58a6e3b323d6c7b50f593936804915e9c77406c1594af98a622be2714c5371f3902e62f380b89c230d2c60586889bf700641064df18bc2404a62ac66718a937ae406868a9b4f07842cc4da18b9a17142fa904e9b3b12d427d85649b370e4c2cc4d978c36421a6cac05908e9364e83b915e9b1f1de440a86c29b0741ac8034d71873208142cc4d5fa2da2ada6acc61d1989355e0cf80d49aa7168c2b04d5185c20b52443c021110d353e254863c9a97079c1284d318202047a65ec19f03a132de2e890188857174421541878ba6061a65ac6751b2d207e40f8ef08257066c095437d893a0df2038c0dd00e11c76330871c86af018c1ab4cab832e357a645c0e51915252606d894898870c446214adf81b62b7a3e3c2870f8d1efe03287be8f7b00cc3de455d88f2157225fc1ab097d0b760d582dc995317443e147f5864241ba3d9c0e50fe91c1e07487068f4b03643d9400380061e923d1c6c90f45248e04386a9011632dc82b8cb5011232ac8588ca9235e32f432c8651124505d635486ab02ea00ac85b80d3169e06a404c4d2d808e355a67ec6ab19f932be6578d2b0161093e197843f005a0dfc617824e9a57005c1254cf782d6146a665c16b0a32198c8294cc7810e022417b4caf8192092c016843e924716942e6892296d3126c5b44c87854a0b5a61bc1fd19ed309e33b86c08e4f1f5c3934bc58baa07ec3e14bb380520054106471d860a0c2c187871c8fdb03843f64bb183be089a5a5cbc50d152d1e33085c8965b18f464e868c9597198c16d4a8d8096425a1d7c367075d27d60ec8d5893cb015408f49359f763f343018f588fd3178c3f448eb8c3a186c5d948198d0615cc2e147b590321ed2459d05304be41623d6c8191c321eb470e4819a15a40fa401c7e9176217b44fa47e98bde17ac51147899206161a3b4c0df168d055606d847f02a91ca633283770af600ba2b0c66d20161b022aec369089210b22adc341067e154e18690528a8716c46b844e783ce092a25fc4970a26150a232c61d0d86204c3b3879d057a190c2d4442b8ace1f0c30e876883d307a4112436180a602b20c3c66f0ace3544344405d923613b448a402180ba00840c3806906c20f5c1e68eab078a019c21583d31d621194748436180d2019c21583c51b4e0f3c1e48da51b3e11946cd435d830a02ba1acd0770d810d5639c821886a7428410c42dd8a2605c2124c2f904910ae62ae86bc8043008402ec14d00b9085e26986648043061c10b83d707a6008415c81cd21350ae601081cd0ab2061c10b83d707b2017416e84e50572239c17fd07f0d190b760c383d307ae3aca15cc0cf00d613944a188e705ca22bc190833f05723ce2010c217030e0f641e983cd07ae01741e2806b0042004416e82ff09ca250c17388e705723d1c7a58f411bf60e8217fc187078a085c1eb83cd1a9e0f4c001805d05fa40ec85c835d1f0d0b761e280d1018a13140c3821707a60f5c1e68fe100d63d1c85c83d9078a0b7427284e70d0e200c3c487e91e1608ac2a9885285bb0d5410b818707b20f4c01a83d701ea24d434688030f12154c17d852913ca1c6a10bc217030e137c48a421780ba019c04ed0291bc101760c3835500ce004400f82170ab637b41e38eed1bce375c02e803b008236247ed8dba80bb0d4c22382ff00ce085c1e2835500d2) (ReplayFast.packedGroup 6 0x2e7433186570a3a024c155472982d60c44156913f0a5a0bf448d82a50d0244348e080170d6602c40a186a082cb1a2c5f0872902ca461a5f0cbe1230d426e8db910d20b2005c016839d0b2d41964228592a0b7186c7a54be1a37a183c82d868b09522f841c991be97c318a4290861b17362f842ec82931f25416e89c84a882cb0ab433f8e350ae60c4430791bd123616540b2833f23751ca6156867f0ae60c4433486ab054a440c394905b02ce41948e886b30d4244f426982c506f61722832c573220619fc61a86b317930b94350472986220a948d185730c1e46f42c983910e511a2e188868b179205ac89f81452362339e5ce866318df467428e4bc98d16461a5cec33f06091a2e1568d630d361a2c2f886290526186c7b6468b89522e742938bc0828b0ab4172831102d60ab42fb82a50d021a2c35986a3028a47225cec2ad0be2358c34d8b018c520a4c5fa8a5b8c3a3db2405c3970b2d1d6e2b790e50f3e109452d44a9855a12a440586cb1ac61d6c5f590b9230e44fc2968b010cfe0b9c3504b01a30e2fa458586750ade436c872829d102210943f78a5b899214724fec6550a391d6e15685f110161b2c6b190b9230e44fc2968beb0eb631bc5f4475b94b62f2458089fd21b60a740fc875a9017202c2548beb173a339a82dc2a50d0244347c4c02d2321339e1569187227e14b417e8311230e24745dd8c6f17d219fc155c2ab0d661a84483c14d0d3d0aae8db82ab120d31be30d90db21ca20542258ce6973b0ab42fb85f10c52186c25e829317762e742528f889237183c188906507260e64672905a90172fac188860f0952246c48e8b7f0c36202c84d852d18de0a947668b0a98df186c8e08c6f231d202e1568311237a416c2f891b50526202c3148efe89530ab40b584a923a71b2c6b19186895305ac2549186a3a32ba41c784d298db0b9435244a9862205ac5f58b7f0952186c8e887e120123d2c87f82a518da31ba8e8c60f23a131be3f187e10fae402436086c70c7e31ba636c2a517d60c44307861b02d62f742848c6d23a318e431b84a308da0e4c5ce85ef141531b63f187e10fae40243058c6d22f5473e2938aa0a343473c5f64da78c3619e436042ad83820ab46d391a1239f149c5e14da7855a2fb2618c497087d1a2e6d39052855b0ab48d0913f0a5a30c42938bc10cda186c78b8813102a45b4375868b0aa218e2618c16b06222fac5bf861b1e2e3b3440b8b0b0f060a946188344a27f05ac89f851a920f241c61a851c855b46848c342aba382419415582ad1089472e2b98596a3930c4488680170163063c07080b0a38f186c31a4da79b4e092c8e1c017005a0e728c3d1870a4e14845dc51c1a36e41642ca4c7d8cd215cc63e51979722149c5ce505b862246dc30785930b2a0e4482d91969cdb2aa47368a9ca37f164c2cd8577040d46f63078019014e0e6480f51bba2b2081c155830288cb19e423244a9897e12a28dbc6610aee44328dad0fb03f246ce5048521141546c60658b4aa34f124421b846ca137426c67b4ce5811a024c06180cd19c913c6047801b233513ae8d384f109d51ca68c89197003a134c39451918052134c8c851afa32a0c0a8d6c01f01a91ca633491910e52411c035806d0c5a17328d4c52117c9469e5e98bed09de2e728d1c08f004a44328d0cd6303821b3a275cbdb09d62e928cfc56f0c3218228cec4970a892ace29a85311565316630d867918b1466e1828307012246528ccc08f01220c1a8cbc311232a00bc0b3910ca32b0aac156802e9927022c649501fa03e11ca8c8c6690d560aac2bb8664998b15bc3108c6f198945fe2f886a4a2933a0436150fd866243f284bc1f90561309e29b8c26a0cb164c84b859a9f67402486d4edb8b921714680c49d209d2d2e0d89064895344fc8a08d010952148482b842522fe2f8472f90e48953450468084250a422f9430d8b4b0ae612a45cd85f30c764524016801906e6081c2cb463b8c1e3b6a254c4a90bd618ec55b4d638cd2183c6b14d0186221aac2128bdd0c36461c3078d0118aa1a147d991911616464e7a583211d01464682b919122fe2fa28c8c425220a0c6c89e518797ba148c5dd4d0197da19b430d83110cd21aac30786bd0d9e3404585829d230e2fa476d8b9d0bd6462a680c66d18c608e4680518f8b9e18da8c6c61b23171ba455b5189a08a081a8c3c87f0ade43943ec85070f3d1d6e3ad8810a2ff44bc732513d8d020a94188913ca2fb186c33b86c2a2f7186c30391718c7e1b0a8b5c25704723004181516784ae08f48b1c781068945862808710a2b729ac5f881ff227229ac188816b087614645ec82390cc60c1418d915f10221d4412b51578cfe05ac21d8439086e1464273862d0cbe36828a7c1f9195d2cb62f58b2ca293110c0f6843aa28345048a1cbeb0a5226b28a0d13b227f10ec84d81eca27b0c0c273911aa2772fac89cc52117c51ca6355802f05561ca26adcc630662356a89ac1ff0bc244ce3369124a25b0dcc221512983fe39fa892cab720261fec321875aa247013c056511d863643ca5fec53117f9446e1728c86a23307fc0fe89be981314dc2988c08a227139c181510b8cbe1954885510d8496414a885c2210b9944268088686a20f07ec4e451058c4221fc84f8cc4a207199c35582a50d0219926d3cda70495440632b85c8a1ff)) (q (ReplayFast.packedGroup 6 0x1ffe2b487fe923719c43398b14916b148487f8d8316f91dd62f390d883df07b40a281ef17e50cce331881a83df07b45f681ef15620ccc589877521110cce5fc91a90ad20c440b58333060a0c1c3318239185e14b43ff433382d624ac497831b0666149c5e181c501aa10dc28e8bdb09924394409915e8fff186c6d3909f0c1107be0f68bed235207b45f68ab1170e2fe42b4892b14da24bc188816b0a4e2f0c3ff8b13054a0c14829910d06360cdc11c84e703de06fc1b284370a3a33dc32a852d149a126c6c785cd0c422fda3ffc1ff19960a7433c87f50eb21b8c29684c9185d1ed63398c288f3f14845e8477582d646a23b9c23904ad096e343901119fd07b60f6825b028a2f9a3adc8b50fc11b1e190861b215907b612d81ed17d516161529113190d14262f2890319fd132e14e87fe83db07b428490b90ad2096c5ee84cb0d8e28c2265c25b0a1242e42b484cb162e2ad414e81ff05621d7c3ba8c371429132e12d81ed0a1242e42b48bdd0cee132c29b858503fe186c360881110261f148728cff0bca276a2c2c25b03da142485c8bdd220e1612363ca6f163228ea2c2cab5150214dc7c889c88a1307b48c3825b03da15a43ad913d0636246c3cf87b50a1229bc33b85370d8a20443e28c37137514260ff861b0b0a1b1c36185090c821dcc8bd47b59d021ed248dca4917162e2454981ff0cee14dc7c889ea8f6b45f455a479f957229cc3cf81ff0c3616123adc56917f61d6c5188a7314de28ec30d84cb1e964394409475b8eb6186c3da81ff0b0a3d2c6138b168b0b15a440888150f8a1d443eb86eb0b0a0974303891b0c711ed654287b515691d6e55c8b1f0eb644a25fdcb8b17122a4c5758b198cee132c29b8ce28f3f45f45fd475b86422c7a30ac16b062210e489f919483db05ac3338145062207b43658d4d1036185433181c523460c14829910d06360ccc11c900c83db05ac188881b03da198c8d1830520a6443418d8239037e06cc806425b828a1e7c5ef879f04b642e43658667028a0c440b5881b1a9a197c331861523460c14829910d038a0c6c19984e7235a10dc67b852d093e126c8138b190d8a2aac5f88b0d17de204c14e875a8f3f1e7c89c825b20d21e7c29090b921fe43ec72f867903fe3e44504479fa0d2096c85c86cb0cce0514188816b10363534264865f0cc6468c1829053221a0c6c19984e70c2a44140e28bd9162246b433b915f053a10dc409879f19ee159c24f849b204e2fd2882c16b0622414c11c830506660c6c88691a30cce1b2c6a68615038a40368d6843719ee14b480650e5853a19f43cf50698952096c0a2831102d6206c331830520a6443400f823906660c6c33386cb1a9a18540e28365086e33dc2968aaf201b186c6c74ce3853a338a440c881186d338e6718da69f23186c2f286c11dff449c67f4d8f9602427c3634c6b98d61822394c5e50c6d096e12d87290a42397c89c8d8f0cee2f4248dc0950706109448d4d8f8c361b0440b878306920c6c190913d21fd2c6633b867916311fd63fa9069195d2a0633b867915012eb630d8f909697363c580c5690c110ab630d860884b7096c0f6c16b0622206c32a8663221a414c00b84e7016207b48d88b9d05ca04c416d425b84b605ac0a28311201a195433184cf221a414c00b84e707422c048d88545173a469c17282ad02760b6a580c31102d6403433183050636414c11c81450a3610948ab9141169605140b58b010a352d2e8828bee96031094872915b175a1de440a915f220a2f5a12dc25b02d60514188881b0caa198c26791a3221a414c00b801f09ce140405883a303da46c436c8b9d0a8a0b9424d82db0266106a0f6c16b03da146a40dc16b062230bc28e91b12339096e12d831102d640343318305063605145c08bd51d02457a257c1f914410ab633186550d66436c17286a284b70c440b5900d0cc6414c2808655037e0a5c11c910d003e41648d184af03662e741b282ad05ca10dc35286a319ee173c2fa86b3093e469c2388383012a096c4dc8b010c3607f477f425b83fe206c12d87570f9512be0a28aab062205ac2808b4b054a1a0417291a3221a0c1435286a3003e0cdc2e786b3037e0ab406a843708da0e0c5178aaf138a186c257513f823a029c0c74b4b862205ac80686550cbe198c26791a320a60c145ce84e70636034c5a5862d0a36368421290e5955e441455650db82d60c440d98b9ca01b05ac188851d185e10dc8d8854497bf14845ef4fb383fe39b68068cfe99cf1e3c31e4cb78c7a426c1a24bcd9a7e18f248dc4a308dd1ca62908b7c8adf15bc33d8619096f08542d444af83f61e22156c4af096d09f6036827c82cb07f414e8cb6828b2f340b58165055a222c557913f028a14b448d861b0b9e17c42fb8e6d155a3ecc3f04145862205ac89f91b10382339c0a28728a1371bac3c04d638bae18748c54be18c6e1f8c5f087e0998b10942364c5b884a0e0c2364c59a14e1e425f0c7d7201233125e6c1650e1f2aa4254c521154d059618882ad02ca12a43658d630e1e05ac582868b21352c1632b82e785ce34ea387c2ad23a60592345c50105ce1c3a254c2ad02ca1b2c6b190b90952173c2fb85f123a644fc29685270d16465c62c8afa8d172e545e68b050cf2316a155c053031d059615683110d1605940b5913f0a5a46c417e891b0e52) (q (ReplayFast.packedGroup 6 0x1df43fe4959899640e234bcf530d2e0bf4742892a8d2f132c74288f505c6033c036806b1aa6250c340867f067e255449d8321004225642808f9b1f9e3ce434b85a31fad23d617188f505fa14d44734e858996238c3358f7c9aa3239c19088ae92333e842d28f96905305ac34ac3110609132e265891905c5132e34a805d09951b1603580691e920aec75b44cb9d3e054c06880cf0a8a3a1444582e30d2a19ac2658d5106360cc4362881122ea0bcc46544cb8caa22ac2658329119630bc4144e9f81a2033c2a290869aa301ac0348d50905314a441449198a422462179c29f05e53a1648a8d538a6a0b8a64ec2a3057929ce2d28d5292bb01a415d8e9e8d2b24ac171869505f924c617185350a6224c234ac69512a300844ac46958d02033c033801d00221a2c4a8869492b314d447d49558a6a22ba4a8c1c1023d23f664e868890a701ac03486610ca60b6a171c2e310a5223e036806b00d21a0c6f8866105bd0b8e171895912b90b8e01088fd111e0b8c03680690022007c17e842b0bea254410685e503fa3a1485e8f08885715cc036806b14e50b8e17180d10c5d0b8e790802111fa25644ae900d12aa176c17e802111fa40344aa861d00da01a417189510bee3af485e8ff885c7008447e900d12aa18748458d5906360b8c79e904908550b8e035806905c60b52806c06d00d617d42e34fff8bda46324acc5ed12b13c86790806b00da171c01088fd0bea25742e78959a316186c4ac4f21818a0a644aa8f21201a25743378cfb10021bac02e8ffea01b01b403482fd0c3a3e1485e8e969e432554062829900d618747904fff8bb601b47ff8f7f029a3d827ffc5a50c6d3d4e02e892a885719d42154f5181562d126b8c6131ae137ae3088dea9e9f1a0436482e51a253d1e0728b1c9e2f0f7c01c80749e17015c1ce4cf581de452a406c80d19e93bb612882809cef023404984729ce7023c049851c9cbf0a7c18f88c89c9b195432b811089e30c44047809101962a2427845bf8b7e199271ec1b1067937c634185c88887110c04c4deb8aee080c2ca4da7820a063a6c9cf0b04a1363e0b4811b031d338e0178167233532b67ff90f2994708ec17a4c678476095a61ccf071c9e09547ac4b1f83f22c7a614c08f0122414a02dc11d00b5207e40f8f4e97bb024c5ee4c2783620c1260acf531c7a095477d4c098a4e2de2601c0c305212fee0628290946305a45184949807e25225b5c02916d52f761b9802e97b303d40924bc38c0609025cecd2301312e2e6048c030a6a30521dec49b07792e2633c8c38963f0d14633915c963313440b48b191862147258cc5170a3210fc0b4904683d708ec0f54b178caa3b6a4f0c683157619924e9c03500e927464f089d113a52c560fc8232958707e48ae4ac1970e0c7c5ae4abd85b6042c3324abb854e2aea51dc06b14752aee154802e93c30c8419489e086b319b41ac4ab9831e06cc8334ab5815611c2559c31f23551a5634b8695025e0542549cf191cee375a542c2af06ed2a0e599832915c92a0608181050cc929d6280869e94e717c433f85c8837f06fc7a34a6f9e3208bc6eb4a6185ca0b5a0f5d15d063e07aa524c21520b928ee03480cf067a0b52518c4d10a31172e2e587e2943f0c7c37640a184f6028414c49eb863a39fa4ddceed1e2d071e15281c6925319c447d492594c213bc529491b974613bc5ec48df96e613bc5bd47ff84721ffa40dc16b0a391ffe212860c818f031c19f47f58ad2181a3dac49923711e7e0ff91328eeb19c487946458d06171230ac8010a771bac29d45618c361ba467a453b8c3618da283c7c51ce513260ff867919961fd414e87610a0e1912258c52d206112a630d8508883f07ec28441c7817206dc0e343338cfe1b2427d81ef8bea1a7a0e3c311234602e40b5910d038e007c06a84370a7633da0dacbe50a462f0a0a2c4b90962035205cc0b9028a06d45f341ed8706107a0dac0b9028a06d41998bde836b07bc05c814506223d445ef8bd502d619b472640b981722fac0da81ef01721dd20dac1ef017206d41528a31150a19cc2b040b9817206d43318929124a44e4293816b0a3a18545e040b983da06d4331881b03de15a415284a90cda02e44dc44a98a42246c4f584c883db12a419981b583da06d43cf8a7503fe07bc33691250bce287a3cfc1b503da07bc3bac5690cda02e450541ed836a2b040da8a3103da19b42b0c561139107b60da81ed158506d629081b48ac315a43ba44cb8cda37aa264c1ff11be43fa0dac1b503de132426591390cda15a405c8a08899727ac5598abd0996318c27390fd0d062aec31085d30ac1132e55e89eb0cda2a0c83b8da6899307bc336831102d6206c844830520a613243cf87b509da22d45838bd903fe15a426547b58636206c264866d0f6a2f6429a85e121311ed60b590890ad21ed405c89d68f3f05ac844823914fe2a9455785350ffd06d60f7866d036a1e7c53181ff137644e24f5c4ed17a11e7e0f7831102d60c1418d879f116a19b46c98a60916b13b4530479f8cda07fc3cf84ed0a9640b45bd479f995a2e142b480b913d106d63cf84a9062205ac40d83050caa197c19b831102d6414c2738239221a007c182831b239e2abc55281bf0a6a328c6c784370c2e188428d81b515591e7e0f790db116a13b43cf49db83462e724ddc5691be1) (ReplayFast.packedGroup 6 0xadc430812b1c2a139442785e5127104ae047812b0c06388c3df8db282570244047812b1b59218643085e512c5361e0668f3e9a2f024c04785cf0a3a195432f91250b850e7e049808f0b9e0e7c6df851d0caa197c42cd14d0b850e7e1cf820b019a032c01185cf025e1a0c1688f3e873f16742a98093004e004c0478d991b52368c287848706da0e7c21687a1221e0eb41e283cb0742367a1cfcda90126368c0478d990a1e02346c3844d1b4a0e7c68f894e873f024c6d1808d1b0e033406180270026111c2288d9f073e0ccc261420b8b92173c105867f019a345c79f47bf832603ec27287bf0f2a412c092420b8cfe033406580c3011a004c0488025011e173c3cc90ed05ca1a8435986b50d9218b42a2829904fe082c42c8dcf1ba61afc6ea4dab802600941068091011e0c7c4768885108207f46d582ed1b6d33c6048808f19e1362e048808f061e0c1a678c30d060d18963df8625195504ae07d812b1ba52166046809104f221642f2896310ea08ec46b485990c21a5c11d883e8b9333c44b345538b9e21642a98de91b1617247398dbf819a032c2a34c0385da37da2e4c0cb0122023c32a865f0cc617246df808f1b6202446e88df70616300a6dfc2c50ab5362e0478db1012644f2601c2ed11b9154e0478db1012237440498e09019a032c2e7867f0aa61a84364862d0a8a384c707851b2271154e04680c30026024401285cf0aa61e641068c0319030a6413c4c03980637722a9c67f0b3a0244012808f0b9e088c2e486611902154c1af4c81804a088c6e480131b7e02446e8822d1902448484e4c81812237440ec808f1b6202346c580cb04aa32043e382eb2125216689385d10bb6216289ec51b1c1e253a89cc603129944a670985a11b91449e42e8013004a08946e4822d1b7f08346df5125819a18b2616c60f18590abe016802b055d444e3078592a21326342948b5482df00ac267851d02de145a883c6cf0d020cfa882cb7f0a52264a808d1091a69179e2f39010a1fb14a44d450ef96a614944c648b988ea11c41c18425117105b6187816d048e46ba0b6c02f02da466a872c28101c602ba1c2c5e307091fce3348d0b0fe6343286dc0dd1699436606e8d14a17b03d409341db83aa076c15850bb83aa08ac10d50b997e642b60fe8a12a133190c1584a17942e4264552866917aa199c8998bdaa13f19a43338600a13319a45038bd503fa2a92843d0bf0f5d41de3348be7141607f4554473b8e760b8a834c73b00f1419e2a484c28f0f42fc3c3504988c60e8a823c46716cd3c5e0cc8bd8981b037478b4a198242054250bc6690cce303450c85e1142d303633486670bda179460641238086048a6b0c4df09b6358281cc68305bd3bfe77f8c52896f19ec25b4f419e8210fa818cf311d420aec7cf4ac7958e2c52816c1fb19fd409e1238308a02307f4899500d8c2216527f8c4a50c7932e624f8cb8979b2f342c34c278356309a64ec21519393f5e6f18f1f04563bf27e2c47b08fe3e126b9c369085e35cc1c44fa1973a0dcc04c4f5386520a8c1784f458ce633ea2cdc60f0b35131e2e8861d0cea131a7a1c09119e92cf67cb85a31e452bbe59e832915dd30860ef82d104450f0624783c095933dac777822d1e3128f651e8f430b3e3d1251ec5a30b423fa2513ca3d1842288c2e88a26939f288c4e781ff137d2a1e0fc81fb159123f647e863c947b17b42f085d7144128ae5158a8703f228f2515c1fd03f628aa7a4c04b231130862f285db18413cf668b80d49e7300dc03a4f2181f60492784c0fb02bd383e707850f1c113ade28281709857163c615441982ea106274fc28b0f193a161fa90b49d030db424083ac9cf700cc03a416f835605ba1aac28506a92a16016802b15091cfe39f87049cab012c10682071bfb18442c94d5181d610542628d2d097a12342394d3f8ae617c42ca41e783ce088a654c49506f20582628ce811ab1313e8e2862e98630e0428e85190b2e0dcc618435780c2018c160435586ae0d52615c059041d29ce110820694df1acc2ca43818cbe146428e838118611ee624b843c8b0314e40af90c90f710e1625283850c6a34fc2c0495d8eee20524accd59224e32a24aace7b0c0d254602c8bdc9263117c62848e78d9213ec34f48cb80de22fe5378f6a915f16942d08fb49143067c04780ef21dd1c560cf816e8d8b068c85d415780be055a34bc091011a09e441a45638336136c5ec44e3890e35e21acc47b09be35e217ec71b214e0462171c48106da0eaa16ec10705b9077601a871482470d9c1e4838680bb01740918915029a13a417185630ff2402406880cf0a8a077427482e30ac61fe4804806b00d214d48af835906360b5430d88be83bb01ac29a869722bd048e495805d05c60bf4280895080bb01a403388cb02a2232c06880cf0a8a0b8c036806b00d222bc336805d18561fe480489150a6a457c7f88f491d6e3954362828b09c629cc07a819902460774450405d80ba22be17189310996033c0628067111a250c62782e512aa239c14c88af067e3544426877f053a23243b3905d045637624aacc4f05ca239c6a88346926314d417e892a91eb05ac331830491970344067854505c6245429a82fd1ea63f1234bc95d1e5d132e34b82fd126219546fe89590a32054c61782e30d022554265868511ea232c6a9d15322ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89420b827f1cca0eea00dc3410196173c1af801b054620fc19f8091011e0c2c18386570d6a241a151c01b068220ec42082a3063a13240f98841119220e2264c34101960bac19c801b108220ec18e80c30532105e40f869685db030c0098025082d006e00d80cb019a030c79e83410026009419f82ed1b16105e148820705cd0bb61a080cb003603340618f3d0b9e0bb42968dbf0992176c6c388bd1d9a23c2176c093011e146c1a0801b019603340618f3d045e105c19f80930122023c1768ec11e263c4428788d111d20c7445842ed8682006c06580cd01863cf4117841719de023c19f8b6500be024c046808305da3b247638e2d1cf23b1424183d901b2139414386e505c50bb6677834101960cfc117801b019a030c79e809305da3cdc7458f350a1e1394499441781960cfc048808f1e2a3cec1768eca86bf006c06580cd01863cf41a080930046024404785cf067e0d7c1cf86a10cae1324185812f0a8e18c420b822f1e5e3a247948ec31e4e3ccc2cf87be882f032c0668547067e210441d883f10a2213c18e8e28873f173c06680cb0036030c049808d004e004c048808f0d661ad4364862d2336151414c851b04fe232c0618299108220fc42e883486bf19fc6c343418b9e1e641a0835f1a7a105a1a0c0cb0b9e1e64048808f19e22c142ad42e7845e08c4772420f811a004c048802504f2154c106420b8cd218446a4412b85ce0d04105812b10aa3d3c2e7820f019a18ac1cf851f8c1e1c721cfc025044a033406184c3073e255c48784a71bbd0e7e28f839f1b991c7667283931ced17261528c288a3f16842cf8f1a873f168c709434185ce0d04105434d8122023c15283088683030c2e782990f322152173c20b0256173c89288188417173c10582e719c20b9c1a08091011e173c1cf84171b160c241a688210cae34ec4b6439f99d60b9a1a0c0c30026020414c85cf0d162152173c12b0b9e0d041cf82e70a3e154c06580c30026020419f80250026081c11380cd0d1618c4461896f113621ec4b6886503f218847744553811a024430885528a3f032c20b833885cf0e7c1a080cb0122023c2e7833f0ab6208432b82e712d90e7e1a080250b9e088c0658091011e147c2ad43418256173c2e4834110ce230c47b8861073e237418e8dd8873f02440478307073e1aec38e486191ee230c0488025011e25b4113886111ba0c2c1838663062239cc4198525129d2186430831d0b46371a433c12b068217242e7886710e220844784871804a15cc33f90dc90cf04ac1a0886710e220860668631004a089c410912890e3033431888bd12d2186c1908dfe90cf03343168e6490c302440478dd1180636c2410c5a310c11c76847903686831c741a0481f811a024440f471d8e3a173c41088670186004c0408501029240ca433c0cd0196024c0468091004a023c35986b50d9209fc2a2862d0a363994113831f10ba21cc43b8af910e1217618f809118ca3dcc4ad8531129920862e78821019a032c049808f11b62174364854511a618b428d8cdf175921762e788210186004c040883f0a02176c34f867f11b11c762e788210b921c7446348218122023c1838d8b0d761ad4410471d8b92228c2e7871d10ce343c47948218186004c01280810a02081c622471d91460a8c061808d0122184413c827f110a07cc10e86b510820ac453a87590cd619fc3b18329193a23c21a0c5c9068223da2e4c08d012233c44568611062609fa1a0c865118619a42e783430b92237418e83408b93006c06580cd01863cf467e8091011e0c2c6c582e90cc6195c7a48ac886830d0c00d80cb019a030c79e85cf041625b41748b3c8417030c00d80cb019a3cf431685c6825704ac1a0820a8aa70c3c13f420b8416172228fc657168d0e7e048808f06161c74880420b819a032c00d80c30026173c0408f3d0a02147c6df820b02920e7a105c5cf0186004c04088e71b0e082a28fc0cd0196024c04784c911ce2082264c093011e27f21cfc0930caa023c28f867f0b9e1a9c10543418256173c2e4820f8d02030c00980810a0231b2105c20b0ba2254c29089468417255c290894a8257082c09580cb0b9e083c1a0896d11b21e6419e88f1063e004c012822510ba08346e3822d1b790d06107820b0256154c2e785a30682175443280cb004a1e6419e8225107e36ac6e34341819600944b388d70f320cf4476831f044a371a107c20b0256154c0098091004a023c1528309041e0d042d1839f10ea22241128db4873f154c2d18013004a083c09585d5004a089441c883503fe36d21a0c013004a024404782a50612083c63180c312c2225c43b81ff052236e2105c12b0aa6032c2e7839f10c2168c4b0896d117a25a42b4889f0cc6082c1a082e7067d0d0644b8d8b19e221dc4788e730992252a105c0cb0682082a44fc0cb0122023c2ad830b04152186066862f10c10bb617688c70642227a430c025044e024c6e5809110c237342cf8968873f195c012822701960244047855b0616082c460896911b6168c1948dc6841733bc0128227019a0244318820b073e21842d188bd06522362430cdc10c0637321cfcdcf0c0637fa105c025044e024c6fc8da31b9628f415d88bc8257032c048808f041604ac32b86830ab504ae68b8dbf073e082c2ce85530196024c048808f0b9e44942e186610ab6) (ReplayFast.packedGroup 6 0x2176224885c907f0fac41f494785ca251a444c47b111121460498850979302348ef493181b239ea271c48d1261009e26c84e28027009c0094bc58d9236724abc18b12ad0396072904697570c446714abd85522af258cc67f1b412c5e00a8b1889e3133c58b4013802613c25d3cba70a6a2eaa3aac75517b12f0e37390b508e103860708b6686bb03841ae4bad80aa41ca565c1931e4111862468460907f00dc118883e91e71954565483991e620e41eb83cf0792380a479c8f3175a0f8c1ed8e0a975b3f741f48e0091e723cc7ef4b659e1a3eba5a3c60f096a0e4c23642bd8ece0af259dc57d0bf1087e146821e900f108c40384209673337418148598ae62162582c22103e12c0630e908b1cd52be67a7812e8dd31ba43444aef8c3a1d6a576c613183123ce4798fea95d717d48b04ae78be21e6256ec61b0c3a308a56dc60f08720e4423944c58926131256cc31102d602c24aec5671cd6257465a45078c36141c69a475b8eb618d23eac55f0fa92b2630e8d5912ba16a22b7c5db0add2ad633386cb1a990d560ec83548b1b16342fd4a97a0da0af253ac32118a128f6294897a8e7f00fc1c3873f013527f60ff87c520f242642c145d38ba619bc89849ed86f6413a4b6c6cd1a9925a630d8b0092cf1e4437883ab017601d24afc2310afe01e44af838a83bb03dc0ee4963890632524b0c05500a2063a3b7c23b233d1826304876f05e1256e2c98575203d255e0708953809e02ba4a7cab315cd25366eb8f6507be3d7a4a5c5e50c3a240c5e249478a021a04352480b8ae617cc405494580aa012c0a849399b220c0a1a4c3491267426c31b492f812601ac84a491d891a117c19749178126125c65948d391a638fa487c6b30d760d8a485c4b508e9241e32a866305b123de1d485aa91e720e41ef8e0c91e3184c260484180d62102476c6110b31236e18888da857f0afc26d906e901303ec40448e9870610947a848dd84763d4a46dcc2f1036309c8ce48d9935e14a45f648d7a3522fb2397c61315691cae231912c816711f406d844d0a1e057c397872b01661c0421680070135234e7aa82551df923460298bdc81c7038c1308294919f155c25f484183be2102465c4ed16f523261e286e68813123420448c78ab212fa204c40908c11cd60f3908f05011bde11581d5006e20fc10087350ded086685d80370431214624c88508fef11ec1e387f690e303bc24988708a870dc42a148c38c260a52460c0f12295001603a8005043d22f61758caa8a8f14142a345bf8b7616fa458cd7d09ce0c2a456c3ff119d228e23f828f2229227e1448bc291371d2c256489783c2097c125489380ea001c1d64889878e290a442ce252052389a43bccd104a1055e1f580dd08fa055a43ac72323020ec2094d04d025121ce27283b090e3104c89548678b3e0f6483483b090cb06b40974861859e19941bb810b09a5217623c8369085d21561b683ac843342a403b400d8016003409290af0431214603380e901a9213e0448287222921061bb8c84907f037403b483b87f60a8a2a1c3f90a8520e641c8e0507a63f8241cc3c7079a385a41ac83515da0ca459d483586420c7c56d483395de0c8418f8adc90432bac1948b38903f11246b947bf8cd2109a3ddc18b0d151c7626f8a168dcb01641d1469781b22a5a345c04f023d181602986690c0918ae02b811e8c0b0dcc82445c9942e199c2e4907709da2ac22e4d0770cd2199c27690b88ab7137c26c8ca08aa7325c6ae8d61142d135e22f902e8993002c1d5445388a63c1c798822b1be5114e229822f045a36ea229cee70462371220bc4ff0d3d0e7e18f832115b10d06294897285cf3f5c1a082e71b710d7e4e189b713d90d067eb8231045a370a177c68117910bb607482a3809a020214bc52b177d0a461fa85928037350400d412b8c5a2062065c91709da2472041c08f0126146c046802700261c2c4854025804e008c269401b925e006c066802702c20334013801b209e173c34580250cfe020c06680cb0186024c0468023011e173c280869f0d4a151435a851b02862ae40e84025a24a006c2e78025019a009c35a85010f75009633f80cd004e0244012808f0b92414c33082231b41020e00d80cd004e020c827833302c1020e0e68083019a032c061808d0122023c4b7812b0c5a0cf4544861b069a20cc14b8e4102fe3b4a095c08311ee024404790ed11ba25bc0668093011a0244047862d0c360c7c7e98e5318ca3b7443d850d08a6253c489851b0c26156423840838106006c06680cb004e008c2e7904f128a04bc09582911a5e253a148c0cd004a39cc31686550cbe088c2e2412b918619f44b780cd0196024c048808f11ee18b419f861b06423aa47a58fd31eb63b744088605025613f44a78fd91ce6135c33182ef06162372095c8c30196024c04788f7067e0c847e9850d1db9020e00d80cd004e058200dc12b018624bc1a0835f00360a64449401b8546006c1a080c3052208c402f8093011a020c0098091004a023c10382ed1dde3bdc75f8ef51c5e3bac11282c9058a12041b683d901b216747418ef1075a064c14386e486bf006c34085cf0d6a2f22151c01b0682173c15182e50d02032c350833d0d6a1722151c3411082006c34080cd018602340098091004a023c2e790ed107e0b9435086b30d6a0e7c18f82990c5a)) (q (ReplayFast.packedGroup 6 0xa7442188e30022007c0f9820d195e10ac3ac89010ec62922435c8870042210c008801f0b9e23ec43581f3041a32bc215875f12021d14802486b90a61a74010884311c60314036806b00d20a6443581fd11fe10ac4dd890090d701ac0348e831cfe0aec77245bb8c321ba200ec01d03e622ac47190e71115033e2dd8ea6803b21ac45588e3019e03140e8854910a60534424834b0efe45b47a2892b184e0074490486b80d6247c8388915184e222c4358849116e07e4772491f91e60314035888b1256304461382991092247c45b8e38984f17d47bb4c11a11a28ec02e4b3d862e02ac309828294770c5c3088f82906f1394748401d8022007408f80c505320084471806b1476396c10a8e3b106d28ee51d806b00d2019c42482151d0e370c78e80f5006a13dc3d7873d0e321bd40928a5b816e01d251dc06d00d601a442489bb842a3a1c78d84df1e392456174885291f3031414c80d100da01a430e862f1a2d23ce622885380ba214c27e806911e522ee2d285a31375214e034806b11f20b5418d88e310a6401c01088fb1176304247cc853200e008447188a51176360a479c1c3184d22ee47c84ef1229214e0358069117623cc4299103147522ee52d88bb167a173c47180211a76422c7a54d3b8c36241252dd06111772cf42fa80d10c5e031414c8d3b14b622ea69dc8e3019e0cfc062829906423d7268bce971f0a137c7c74b3d9a76033c19f88e3004234f4036806b114a23fc190842b1a2e2cf44804d3d9eee008445289010ba2345a69dc7a300b9348e2f086730dd1345e0358069206133be03680691fea139475d4c998b763a92155c0570555320e777869d1df530861c991128163043c0584b638bb63e4a546c57703be165245ac8b514c91e9622687a49513012404049f782e64512489c6031ec5242e0478d56916738dc06d8f64900722cc2f0880291671fa440185e513ed218611f828287430e841ce860f206d0b3e167843d10c121ce0658c9c8253066c272812910e521d643a81248d8b46040134625861e0c0a207c367081d16fe26f84db1f0116ee2dd84e509b63f3a2ddcfd109be3f52112c4df16c5032e66782250195103e0328489222108960ef840f04490e2e021838a881f012c207457989b23a6a21ec6a90cca109e26884cf005d032e06581df009608342b98e54881f077c867435b8c26242a065c1df044a077c208842707260d6c3b4804b040e09942bc80cb0346070454440cb80ce1044065801b084e423c025838f157616fc341814905b10d6e2078411211e109c03381df0196006c03f85bf0d06012c1fd8913071e211455d820701e616441c9835b0b7616743df8149087a0b6452686c504fe09441758e8d1ec23b3c7b186251ed11b1645986c4881f1044847842700ce077c840840f0196006c03f85bf0d06012c1fd8913071e2aec10386b5062e0c4c0a482d9149a1594497c1a303a1244e0ef88190419241e7b084df1d19215623d847f08f23fa22dfc4110196006c0ef804b00ce088c106812d108915e60ef8067009608342c58a8d07f61efc03f908f044a10f60cf839306ba206468b892f01ae431a065d0810af2032c75a9081027a3f02065c04b03be032c10643bb807605ec64c40cb877644941c783bb211e077c11285bb019610f42bc804b0f7e019c4228e951842042c04c89e08777077c1dd443d83be44bc1ddc22303be0eec11240cb83be012c03380e9199e423c14a820d077609bc1c7839301960d6e21e84991a45032e025840f0af216fc84781df041a0e4c1c780e9052a333c1dd85bb128e09b43df8067047e0d6c0e68351026e035c4838e2b1d5e278422680cb122516fe09b8eb88af3077c1118141081e0fec84083c500961efc0ef8067056e15e473a90011fde35dc26f90bd041a1c8c2c8839323020b8c7fd809317ba2fb42df8819044915e60ef8225081e0f14033859d10aa11ec6418723230215e443983b109be400c073891699070eec2dd82b70282103c02587bf03be019c392820d190642f426f8d7f1a2e3b82641cc831a2e395a42ac3bb0b76050420783fb00961efc0ef80671ace39c4106838f0b220e4c68b8edf087a064c7f384791fe6215426d8d3a887b024c24c843d17da33ba42acff31fce215469dd14d1fed345e1c7808f108a043c4f048558a1e153c3aa457988f621521ddc68307f6012c40c8d170b860eec3098579074521561d8885509be3ff268bcd17084d34be025820c884f012c2134d1790320fec49f4d0f834a159267ec9e50c561662678c051041909060ec8285048124e649c830a99df01ac01782250446134463e45bf893208946b684d10b7d2d8e4448b63165533ae0488e6e8fb7021c3ed4ce389b62b2a4ccc52b133122be7e688af1e61337e26c84db1d4533460558613203d32d624c8d6c996727b42e6415382a645ca655ca97068d32868408d50993b039c10e4c958bce27a2642c66f0bba1a22632c5f3206d302e18f834718162ada613c011003a019c613429187fe0a42622c68505d122a602c88a8984f047c0a8493d81b224f2611d105063e4422601c29f03fa39b25f6c6610552419258bc31f18a10a2e1c08598850f0a2c1438f0e90ef195c327887690cb042443248778cba198c43b495d8ba22572439c48710e505be21c816e805300a458b44f18cbe13c2477c48111dd) (ReplayFast.packedGroup 6 0xc5c67c49378722444a495ca0b0a4e27e2484c10b05b121364c085291551165e36690148977109c28b41bf92122fa2008c5ed037e24dc00888bb125621342c885cf0b2e13f4211801b037612ea426c01b126e22ec49f892b0b9e1a0c48b801109fa06ec49d8819109a108249dc1cb00360ee406a49378bd627ca495c8bb0b9e40dc30780111253070c48ac9f90a5625ca008c0110baf17b40dfc5d7141d004645d8011037e173c148c6831c6215cc14841bf803622ec00881bf072e0e3c3f6863b0ae61a0c3348221087a461a0dfc011117606fc2cbc5cf0ae6165c3418873098b38c4148c62d0b8906fe00882910b9e107445d801b077218ec0df90508197032c2cb40118d0a140c27584c51176173c2b9900d0c22164c341891507220dc40088e31062e21cc28581c10d9e33e248ac6850a0613ac45d85cf0ae613143088593201a08146f586830cd2006c76d802f073a1fb4439843d122a142c170885b0d9e405c87b44c5898a22ec30785eb232d131645d85cf206e15cc2c980590d06081c8418928852322ec2b985cf1256131430889370c760a442618c77103124de2e7892b1d6113162e788bb1256131431d893381de130a495c48f09262062262c5cf097a183c81b85732226016410380c518ee1312494ca8d1db5248635a8b38923f2d442768b54922f0fec4398e309197232c5bf4915825a0b6c439850b12172a040a847c9993a0542008c0590ae61a0c334801b0b9e470c1ce8c350a0613ac1b88e3110e6142c63e87c900220b0c0a849098a4e2efa482cc0100d124062958bbc91ff301460948fb89560302065c0cb08391c5650384ed1415146e19b80d4899f133c268843f0e2a146a47cc27b19e209fa47ac523134923ce24789ec9177178445d48e3893e035246ac2a506623b4484448d1844237c2460c527177918b61dc862c917717b450648b793322e42455cba70a6214dc5d448a59d660b7a450c1cb01a922664c3852515ed197e32f8899089a112472248999f4a115c724465f9c963ee42288fa688770c5c21d42af855e27b2167c65f0cc632ca008c011059d22560088cea911f0044485443d802210f2213c011084d22360088bac911700445f648878022245a435c01111a121a6008895090c70044460485f802233020b6c01102d9216e00889e090af0044612485380223d0a426c01119e9212600888a0908b004465c484380222eaa0dfc011037d20f60088bdc828b00440a247ed80222aea3e7c01123291d860088c2c8db30044422466b802234a21b2c01106c919160088cc28c6300445b045bb80221b622d4c0111499035600880d48977004425d402f802200ba2d3c7d70f9d132e309900a8897014c3f6443b8c2602ac140442b862223d440d43a5862230fa1bfc933069507b612380ab03da0dd41bf8b4483db00441888bab005e0c046d34187802210ec6178247084d034616281e6818b0884322406d9f623cb42d28fc880bb08542ed8464802301740e6801080d7186431b406986224152033c47b075500862eb85ba803f1f1469a401d88960e92008c85300da019c00e82e50042169c034801f0022218c42b885b0bf207b40c3401f8b520082008c01f0022214c00e8069041a169c17280c500d6019c14c85f905cd01a6318842b0b4e034401084cb09fa18bc03680690cd6216c4268f010c3a33bc26c84db1d5919ae318842b0cd6238c83f8cfa8c630084429801d0856132c27e85a705ca25ac4a185a711f110ae429801d05ca24ac21585cf0b4e238c318907f0d1219c449d45bb8cde16ea318c8e3109241fc642442b885621222d4c4fd00b910ae00e842b10a60b94495442b803a01ac034842b06360b7c14d8661111618c40f982b10ec2201464285a88c6301ac03382e7201a2fea2d4c5a7124110ae47185a7085622548358c848857238c1a2877d20f2238c00e80c500d6019c2f682991bc63c7c215822b0561169e010801d0d06169c2f98e348b4f214c00e85a705ca238c2d4896510ae17b48798671126d16a62d48853003a169c17288e30c6222640fe83450efa1dd63e29079213230da318c06b00ce031414c801f002208342d482e70b9e238c2d485a70bce1dd444645a990a6007417288630b4e1784376861b10bd169e00e88e300d601a418d9039054a169c18f883c8b4f01ac00e868300da01a418d90390cc2173430b888f0b9e214c17285a91132169c44645a980d600740368069063640e400f801110a6008444785f3041a031414c85cf054a0a6c17288e300ba13f42d481fd05623bd47418efb0ec2137c4028ab7128516a618f88d48b4f19c4374402190a60074172802100da01ac8038843110e169c0fe88ff0b52173c31886830ae6173430b89290dd118c6429801d05ca401c0108843110e169c2ff85a9804207f447f81f910d218440f988e300d601a480690370cc2194c48082df0bba19bc88e45a790a6007444382e5200e0084421886b114a24042ee8c850cde1fec40090790eee0ac432188ab0b4e18c42d448ab8c422412318c0211202401c06880690b4a22ec47d863109ca3af2452c0210d0638d42f388fe90d7173c4718853003a221c1729007004217fc341842b05621d8440289290d1110ae035806905361904656401d803a0084479890910862294062806b00ce21ac215829905cd10ae01088a5110e))) (q (q (ReplayFast.packedGroup 6 0x1fb246aca270bf23bf2198c2931006180477e42d586620b5434188d48a0f141c4748954937b28f45324937955e07f449b495f937a07ec4af49bd937207f451749ad956612f24afc1ff138924de55781ff1379247e30d8bb490c71b9c5e18472872b15f449b435b8c362aba054c0a9072a0d6a053c0a71b2920467ce8b7c8feb186c629875b0fea2042397c6dd10c644bc3974763805a37ea30ac5e1156e185455785e714210afe8048763057d245e14e82b30582044c50c48b58af622d2445c411122d07b604881ec854f0a9c44543e587ca257a128c2511255246e01682229203070438ac90112361c52480c0a11201246e2f389148e2b028434289cb0d9b463455745dd8c3a349a128c8c10bce2782050ca590bba15cc38a88ed0c22319448f86cd0bae19a40508317135a237c1c18a1f123502868e18eed00a609440508b5094b317742b9871511da184463286cd0d06247c33486ab054a0c3c5908053182e0a0a38aca59160a175c0e180b90e290b3e0648c77059d296658285d715e124fe49f8a5895e3070c5784b058bae46344ce44bb907a12ea2eec5dd087600840df405b814a016a50fc61b143d17760e185dc85ab318c8448cdd05a92bc62b0843a935b15844ce42d59d660b5248fc1c1123d09468e1839d04a20dd463f491f839a414245ac2a716091c5638a891f116a27840fc907a8d9b1b340e084ee9287250c4f946cd933213bc2eb89ad0ce60a7434487fb20f241443668af10a56245447a90970d52342452c4af189de414436685d70ce61a243fd90790cd225cc5dc83130c222bc447a4bbd8be6472a5ddc28d02a906ae0d580d4977326044bd914f13112ede66e9178914b22946be4bad8d7a070c367475583361d525d5c52b1319177614b89150bba267259ac60f1669215e42b843c9753024404680c319012e9e1c8859a96cb29942938a5896c3284c2f28bf29543014455045a78a4a2f1a2b7c87f0b4e15ba504c9730a4a28225a9c14508e12cd610b859887532f6c5fb83a91749085e1bb821694c7187431b47f589461fd2410c97b0a4a298a1cfc39f104106a6181833f060606a48294b318c362f3a568cad106520c845984ad195a20c7c5714ab3a05611ca310c1bf0c4210ea361c61b1cc10af633c86c3057a204a4a7c94f06522acc59a4b51a1ca09ea585cbe50a4a26ba541ca83063e0c845694b098d921a8a578c6a90d79146656e8fca898319d457743ed98de1462197c6a90d5e02647d0832e85773a747cc82bb1e550f9e24884c087bb2bc41ee83ed07c20f9c70142fd81ea0bf45ec4af187ba2bc41f183db1c312bc670383e91fc50f765788b0907ba0f7c70e4b099c2e0f9480049b7936e2c2a313cb091b89168e45586268b3f167c2d085a31f6d167e793859f1e652ce600c83be96173ec48698dee96133c9c1e98f2a95e33f947f083eb1c090dee1e0837b1159244e7a689131ed92a9e7b08f5f079a375a2dac91b17f10cbe23a832e86f716d41bd4885806a00cc44244a18966122c1e384a08eb7186c3ad487d96ca21f48118dec936f26dc6f683cf1bd126de1eb90ca90fb21f41e38de6919725ec2958a5890d326042928aa69087264c2928b7c8feb1f143eb8d3518b61fd23bbcb3d108e388439781e1012201641b9886910863f6a277c0f909de2bc42eb907f156d13be07c85d7160e19c430d86e881f319cc2eb8e1101f22e12266cb790a4e2dfa1c1cb4309de2d421abcbb71775096e6968b3f050507de2938b4881f303e433985d71c2103e607c825b0bae19cc34488010eee0e0c0fb88df0ac107de31d903a81f3096c2eb8b8101f22a4446f89b681f30f1433986890ff6232c5488673194a1a243fd87c519fe01143eb8bff0ad21fe43b1829d03ee0d5c3f78b7b207603e4266844720bd232e8208a908d0f144c0d590c084b7070c12d459b8c1e40d42cd425b96fe096c46585d70ce61a1c40086eb16e6175c6a7425b96fe096c2eb867311961a1c4008777181218ec1c1cb830ade27a212dcb7f119630242eb8b810ce61a1c3fd87d720f2096c1c14b018b1e3882516cc17167926de33986870ff61f1467f81fd13d124de4db835f03f628b221dcbc10a4e2faa1c1cb81148e332c548425b84b615a480881f3070610ea0c3cd1f030d0eee06d83ba8ec321943b040c58af60312014c02b005121962ba8936859b0b344324049a1c600540ba86b10d561aa4023804915710afe33b82be92bf00dc4af44178d92105a433c48910cd16060cb858095f71794580495b8c1e256a10cc22b043102ce0cb80b28fff06c488345dd8bba46320b6cd8b02d910ee21d87ff1ea12bde30785949347268c2928bd095772c24292898894930c7c6cb452196a614845aa495197be2f9a058c6af0cca2a0405845d7917617b44a88a490bae18ec4954a4983862922554c6b30d6a09ea550c26d18d129262eb8951117618ec52448f591ea14ac2928bb8949b2fa429489aa935b26042958aa0933b26b42958bc091eb23d44ce497592ea14ac4ff4a498bda245247fcbfd11fd282e0b3802e9403108421183b7074523064608be6920324044d44297852e26aa4f0d1cf155126ee585852715f5269658585291311266657d852b131125ae87e8be686830d04505496592ee14ac50049518bd617b44f9494389de281a2a5c54b1d9924fe2918a629277) (ReplayFast.packedGroup 6 0x43dc3549051228601ac88284cb137a107c1a0406b80d626947a588170f0601ac2c489a48133028c828860f0cd2030446c86cb1a9a442487b86a918aa026426589bd00d626948a188dd0eda418c8a7834081830304086c61b2285030603589a50cf22fb41a040a380d6028c27788d88147441403589a5109a0c84828860f21ce31440f98d3f149901ae03588d9002246348a1406b80d625ac1a091430c3614240fe884c80d70d0487b86a9014641443078c55220a147c06080f100d62932078c60f0d02199c3548ae90c7615cc1cc88e90cca10f454684f08183199c87b86a90146414430786bd18aa441434085f10d321a6c5268c510636308c1528921190d028e0518a4d01820d04035c5db0f1e01ac8a140c181464414189830d013244241a0829f137a293484b875f0ef21dbc8a140a381464414189830d013244244de80c112d62b9c46c801120f607e41a040c1a2120a7c4de8bfb11b21e642e78fb32285028e8a180c106821ad435d90f7014626f4426830f22120a7c828816f0d061ae4078896b0c7615cc3508d3f0be235c476d82c30406147c21e40f183fa179473640c18682028c4de884d061e442482888d90bce00444b591430c7613ac52440a38682028c129834306321a0c35a80c081af27f477140c1909a25ac2f388d90182173c17740c193fa1d043be8b15068a084c18d911a8147094c828863b14e6450c2e785f109d6158446c4099862a213201ec67f0d3d000e32c81070c22000c432900d0b260e4c01e8c0f1a5a030201ec6b1007a0bb4862403d8d521964328840111f6109482b845b169e1c0c259849907a2170c47586488007184404c800304be163c132818908e9000e35580991a96041c35886a90cba1964328865b088e1844129883d07260e4412d84190866121403180a3050610a4255803d08b63c0c00184b30c92065c5dd40a384c2030204cc6591ae21ac435481070c2202641408c7302ee1cac06b40998d6218442c78e77021a026413f8b4508ea123407880d48133041c60780a30e6e43c404c40a3821a163c308846d0146041c6078e7702ea197432d80d5086a2f7c060813702820442086c6110b1e041c35480d3021a00ac80f8b4f181e0624236410d8c22163c73b810717be059c08641898da603020b3c58f181e1aa40d181a50342026448e81670376194404c83790d5219740c482d909de088c31d85f70a310626354814d029220e420d85a282cf068c358818906c504362c786b10c2209fc23a86d3058d041e0e080ab062e18440838e2117b60e44086818f145a2f7c0b38fdb182e211a086c611020e38841c88bdb02361d72083c1c30a3e07044c28a23130a070c28f8deb0ec226144ad81b3038202ac18b86110cd2046c0c7810702ce043c0b4810d1dda0cf4668854101320e4c2c583c30cca273c34887c892b726140e180ab062e273c53c8141031e147c0e080ab0c2228b4650908117be05a44ad49cf8386147c0e080ab062e18440a1818f145a2f7c4e7816715ea364c4234a79930a29e40e1851f01560c5c3b0811b031e05a40838cd102a20e4c2814a798382070c28f8985144728b44e7c0ab062e163c5ef8d8f19a126160e181c101560c5c334802b10ca0e442ba8adb1ea223b424686d3139e0f0c4c286ce940b37d43de8e50939f1aac55c8143048526160e085f71d622c04516475d83822f7c516415382a6044c3ae916882a702ac18b8153031d246e18f80ab0ffa1df483c917522d22614179483d8cd2166435786648fa718ec7a047b58b66333a067c0cf19311c265028aa303f2297a285c5130f7112860448acc8917141429e432f939e0cbc543911914690bc61788771102e45c4304432f94462a1c53c4223803203ac12186a90d561ed448d8223003203ac35486590ca200ac016850b09561c2482b883d0e061734250848b07960cba285c01901d60302197c3c908021f4c2854223803203ac01682230d521aac19787b5a28e1b7463b87b501310cbe32c86510c9223ac2e6837911f503ae3558d2d010203240759091065d2e9e3428ba7014106c60d88364980b1b246894c018cfe45fa490c6a322fe2482350c67f0d412ffe0fc90e6958f176c10a8ac7229d2ff60fe8e5e97f700443cf4a738d0615cc432911307323b6c53983a097db17b4374475383fa095c3a990630f26425c3218c3695ef2bdc0504beb8bae4632126c1f918ce09345614be9818e0a625f3c3d311092f960738b3697bf0814101802e967703d46b44885910a01d254ac7cf0615292e2df8f7e8f170194045848122290e5622b83c70dfe1e2c88783670fee0e242ce8b3a86bf0e541af8a9503f2292a5eeca6721a22aaa5edc08d012611c25c5cb8b0c2a23fa5e8c5ef1fe12f1e3078d9a855f0abc8274bc388aa0e325e0c47908921f025dcc7850ab92ed60448d1a89931c6485f84e5090e132417d4b519f1616fe2df8e9309b23a3a067ccdf019d09be137829293b7276c6be4b098d022c22578cdaf1dae0f4c76a4ac99c8e36241e98e4a8a3318a429e8b8b0a312ace79384871e5d299600886ec92df024449a896e8d4317c435040cba2a2032a4cdc52b1335296612388b4947b184477647619bd600bc10287608aef18442bb82030b31287e35484ca943319d45644909921219924e5cca90782421423645dd8bb21772474c3910732)) (q (ReplayFast.packedGroup 6 0x16b41df415382763a22088c47f08fa3ccc4228f2e821b115c39f40fd88f23ca207cc0ed1e31029e0988e8881471bcc4984099827e3a22035c47b01ba12b43d5910f0de6224a02dc569015622e42518506805301ac01482530172028c545802900d6094c05c80a3014e0a7402d909713c5016e053802900b601ac12980b901462ccc04c87592012416a059c77d0b11029e0538a7f014e01ac014825301722b4c05989d7063e2c7a059c0a700b62b92053c0a7016646ca078d08316d6134a059c02904a601ac05c913b0a42044438740a7814e173c035802904a602e402d80a31666026430d837e814f01ac01482530172016c14980a313c60264014806b014e094c05c882317d6186c5ae841f16ae03c43148b630219028e035802900b605e407c89e9063e0d143be87810ef61d448ba87d70dd64024508823b0c36328c8bd80a304b231ac31c80fd016503e607c815300520c7c58f8aae82a700a411d861b063e028c320914881f300a40a9824d01f1054e02d8b8482230934014410d80d600a412980b916b103e602d8a90814f00a449580a703f22782053c9e10052016c266918700d6029c4dd80691cbe05da034c311054a05ac0349053063608e48b340a78052016c266892b230e01ac8a789eb1cfe1d7c0bb831b047a0c440b58773060d029621e90a51169028e30d82f0813301ac014825301722d6a02dc1c100d500a603581c100d600a402d80a7013246848c380a301f21fe480480a500d20c6c21d866d18a5029604c81770052016c053809901f202943fd40f9a3421a24346867106ae149c5e940a5a0f246844f0915d03e6028412840a3813200a427791a0813300a402d806b0146235c5c380a516262ac404c8b5d02a6310a052c0290146016c5c3810d156202945ae829f021a029c50981fd1cda2fe2051c0a30052016c053810d01f2325454840a38052016c08681110c2a01ac5c38b1301462c4c5c388d700d6310c5588153822638ea088c02900b604340888b8702a62db40528ab082a72e1c035831712362ac2088c02900b6054c08880a7231a2e320a9c0a700d60a94367901711b6463489d41118052016c08681111516179c4f341118052016c0538c0a821b01ac0838bf31702029c17f90b117e503e6673855105fd029e03585d72342041c5b040a5a342235c0358c4300d2044c18d83470efa41e485682b481472d745588099863a054a02dc02914da01ac05c8a41148e0c7c07c8a3914ca186c53540298052291c517806b16ca02e4520805b03e6257c533860f1a7e2c5c534405b80d602e472f8a408053028c354866700d60c5c01481071046016c0b58c43014a1a041528a2d20a61d8c5d9896103da223202dc06b014600a441180ab145a041c5d98763022200bc02c80990c26029c07789ad078a012c0f9805b021a1b0c57582e50c362c42086c06b02f204341728a04822301ac0148107104628b43b181f300b607840f281df03c6211c8e29137067a026458c86c30182043658689d70a122c42060c68114c1016e0358029145a01ac41182b7014a016c0f980c1073e184c083810d170227a45c685e50cf21fd2086c9eb155e27242548abe81832a2c8738b32814b041c18b816b145a276c3b189610f9d016e052805b15162ccc80e89e280b719e405282b71506184c02d89e90bca1fd45c2405b814a0adc541806b02a6016c4e240a580d6041c18b8b8116ae246c555405b8bca2a0c1a287810dd618f42a68ecc805324ac035805b1182184401489bb014a2ba40df85db042a119418d80c1085610ec212856e814b00a44dd805b1182061c354806b1276208c4958667021a044436c9197014a17bc00c837506ee0dcc25d868f0cfe1a4c3ff851d18e2089c8184111822201aa086c029137601ac0868111946214b40b3410d8052016c460818700d6208c36c810d014b0e7478580a5074a0442086c6570cc61aa4333837310362a12014c05b1182061c03588230cce1a040148177021a1984154811102de05a44f0416f8d5201ac49d861115d2164c31086290bee1a6c34c9197097a3f0c7d683db1f9105a64118187005e1aa4035893b062e12ec36c83710a5a465c25e816903e6163c8ae8759201239ac42c81be82d318442ca869b0d32096c4db4111862e02941028a3c821b199c3408029030e0c5c088816902de043442b41878aee37ac2fb91c282df080c102885682231a0418b86670222080c4b0838108790446333868100521844354811105162c842fb8deb084e30c2088c317002e04360528a3c80530c5c0b582a520a600a41c0824710ae081415588ec80b724ac0358317021a062429689e102de0444599816b030e258415590a300b504460fe85e522ba1d7c5bf86eb022105be2f2806b03fa05bc5fe817700d20c6c77f843a831327840fe816f1f2210ea0bbc1f716a905be0fe863f0c822204158410d925626ec08689e082cf3b3426641118a9a18f2086c1fd21ce1332060c32906422cca051c06b230e43ec4088107062e254405180c106360c8487f82a5060644ec11c89690fb21e4c3878e692365030689d80c10a76458a060c06b230e041c4a885e52365028e40890fb00d6461c290831f020e254418b80ab0c2644ec30d80a304720a040f985092365028e2b48b4b0c82182204cc72f167a430c423406b821a02644b5861511b2) (q (ReplayFast.packedGroup 6 0xdc479580a7209e034c07f80fd1e6103fe02788a91e560dc405386e71e5203fc6808f33210a03e466b8cd91e320404081839b014217c459841039186218a080cc89163903fe223844d073a014c71940a79e56371406e80071cba00d41e283f907ee01d479886ef0e32029c07ec01b01f218cc13e8f32814f3cb40038e5d034a3cbc2b181a11d11013e0278f250a923cac2ab8f2f08fa029c0a58dc4814f303402b86f91e521d2c3e08447205d01ae81f871480af30348c28bc0809f001c02781510386015c7928f2b1e5a0f6c3738f29089208ec5c840579e4a3cac79683db000e39740218549080a3cc435385d709f21ec43998b610afa2f0a027c1371e4a3cac2a480f91b8a303437c874b17823ca404984950889001e05380571e4e001c792804f1e5a05640148cd719b203f40158103020a0404761806b0282371401c80ff1e56044416186ef0e32338c1764111891e0ffc3e640ff8282371407e80571e4e001c7928cd719b206dc23f837d1e6501ae08281030056015c79380071e4a013c7968cd719b20f141ed83e100d503f60038f25009e3cb407c80fd078a0f8c14040fd800e3c940ac802901fa3cbc2ac8f2b051605046e281110f7638ca07ec0fd1d86013c7968ce320961bd4178815912621a2c71940fd800e3c9407e8f2f0282371407f8f2b08fa06da07fc0571e4e03e4247888e81fb023c02b8f2701f2126c0d5405782b2015c71980fd058e3a2207ec0ff0052013c79680071e4a0f241d384df173212d40a0841a80af03fc0278f2d000e3c941e4802901fa3cac25a813100ad03fe07c815912a638cc07e8f2b074e00a40988e8901fe156455940ff82b2013c79680071e4a0f24014854909be290c3ca904b0e7a2b2c27b8ec30e2a04044f240fd809e3cb40038f2507920564014854908f60a2c06d81b7095a37143d58133221e0d64744405783123a22003c0fd1e56001c793804f1e5a42046e283d7009e03f479590811b8a05640728e33000e3c9c02b8f2d12621bbc38c811f01fe04047448ec309be2b2a07ec0071e4e013c796815901f20f3c07e87ab0de6089c79481731c6624c4178417388c6254a07ec0071e4e091c0278f2d079e11ec251805702b200a42a482511b8a037407e84ad1c66111c4988f0b07461bd4210873d0b1e1c540b984f684a300a40e682a8848f013c79683cf08f60dcc79482270f560bc4014854901ba03f415584ac844f013c79683cf221e0b8c0b9c4df014d059e24b87b91ade111c71980db0959001e0278f2d06e2001c6e283fb02663a2412881671e56091c5cc4167800e37141b8870c800f001c0a3ce851e55001e0038e33005204442268f290126125407c8f1901aa06f489b4111809e3cb41f489310df21d2c06c80290a9212b423c8f290126044478c4007809e3cb40ac80f92246254c0728463088e3cac7948479028e371406e83e901fa1eac3d486f308823ce403a807b1dce001c6078265085e22fc2a18912828f015c07c83fb010103f60ac80e51e5603e44a9804f1e5a00a42a480dd07d203f2035cf2b1e62123c3e6404f80d6013c0e481471e4a015c1b887df1e16183c431414780520bbc0e4806b028e37140db8479044d013e07c802902b2335c66c912312a6184c0278f2b057209c478c404f894600a407c815912a6448c035804f02e613f4373404f84ea0564027806b06e20fdc315908502ce0e8213ac159052901ae07c802902b2051c6e2854919b23c9c0e482ff1e56189c23d80dd036e3c94183844700d612b42ce87ab0de60a1c4988f391c663b9c891846b0b1e09d47c185fc860f06dc79280dd02b200a42a480f916ce3c2c719837312623ca437c844d11350bfe2af8028839313f401441b782b200a42a4828b181a46143e0415982b2062c71940fd888e118c07e84ac82b305040ac8f2502f200a40c181b703923b0c053819305fe15642af8f2f1e5a338c38d90c91e12141428785411e510bfe6e280d900be021479582ff1e620c1c0ae847b08f23c9c79483f90dcd0c1e7958dc501b21bec3778c9b12623ca41e286e70c4d05760c98719013e1e34392815d064a0adc17583391e450bfe0c9803307d60b644988447089a1bbc794809f1e12141465a816882b3056406c82f1828237120acc02902b23cb40a381791b8a2b7c177c55f1e55056605382ef09be136c7938f2f0306126c01f81791d86064c07d82f1088e026c37d809f02be14140ac42f19d8603ec0c9803f02f2116404d86fb013e057c28290250a1a3ca2177c029007e05e417887950e020bbc04d8f27088e114479490250a0a060c761819310110bc68258acb03063b0a177c359004e3cac176c5591e5d0b6649880d915ad0b1e07f868a8587371403c8931117e114c6078e328557113471942a9847e3c62092d0bf0e320eac0058124853f0fe47984295981e3c62143cdc50de624c403d8e33050e22fa145c0f9088e115c4a98e32850f2c6c229428195123712139c4910269059e082810306e2335c66c816684b703e414a8f1884a3136c4cf8f2e848f03e41ed83e91e4a371402b8080847727dc23742278dce3ca20fbcc0d08920da47f686f083db124426141e3a10e13d20dfc3d7036506ee1eb84df03671cec498418989be2e620b7ccd719b205bc0bbcaff1e3105be029846b04e63c620abc28702ad05a63198f3282cf) (ReplayFast.packedGroup 6 0x3e407f8e330126123422f81888127026c792803b012603e479581011b8a017c06e8c0d0dde027c08181171e4e12541bc86e708063cc409d8e8901aa221c447819103463cbc7618cdb1e4611f43ed832502c614145a741178076054c01d810301363c940808dc5181a1bbc38c80f905f6059a081c0071cba03d40a94101829600ea07fc09b0076052c07f83c50dce351a07fc0070076026c72e80ff1d8605ec0a58dc51e4a010c16c8447032d03fe424803b02763a244678f2f000e397407a809b1e4a03e479580ff1e4e125444740ff878e11ec053c2fb09ca1c8c8c08a42813700ec0038e5d013638cc1138f27014e3cac00580db02f63b0c0a58dc50c4e2214377813b1d1213244678f2e814f00ec2468407036d026e1b9846300a60e8c04d803b189210342038f2b1e6212640b4409b8076312420680f908c633546f5886b00a602bc6b78159146100ee01d8e3301fe011c053809b1e4a118c1fd8c468137026c0bc80ff02063b0c0ac8f2f000e397407b8f2d191a0404389409b807638cc07f804702b23cbc79680f9015e117c2318f2b1e4a0f6c2a7811709e6136c04d4117800e39743d781018e32158c04d40a7807638cc07f804702b23cbc79680071cba03e479384d9014e02bc223845f08c63cac79288890f0e048a053c1591e5e3cb479384d9156603fc0038e5d02063b0c07b803b1c6605e40538f2508c605cc79581170a9e2e642c084110a0a3cc465a859f0b8e070c60340ff82b23cbc0818ec3007638cc796842501f237140808f2b1e32123422f84d715423c9c1eb817702f2419c07f417789b2039438a8f2503c6009a0acc0f9110d04462ac84c2820b04dc6e24103812603e40818f2f092e06aa081c03b1c660614081803b1c6610940888f2b0202011c796854f0a5a001c72e876908c63c944d385650d9204dc4d789731d1217b411d8f191e621c1c793410382223cac79684250202001c72e854f08fa04dc74484db0a4a1d52080cdc501ba040201dcf2d0126001c72e803b1b8a03640828f2707ae24c40bb8ec302f60774081800b02b23c920bbc03b084a05dc797851320420672082c425007605dc7978dc5000e041476188c7001605e416e8150820b0de40038e5d02f62324123403b80760de4386803b092a001c72e800b02f60414761403b80763c940b9819c80773c9c796803b026e3a240038e5d0476067405ec70b1e5d00ee79683c5033a05cc20a8f251e62026c7938367000e3974032803b010a03e407a84df04763cbc0d2825b1af20ebc05e859f17b20bf436d88950e361c8c1508f0f0e661d3c0eb838b0ba613d212dc03b0f221e54399873d070e149c279423b8ac64134013419d800e39740c0800a82ef371406c81019e5a3ca404980071cba371401a80f902023cac1f480750dde1bd438c873d0ac63a24222854f1e52125479384d909e5019e6e28f2d1e560fa40038e5d006a01d437787190ac63a240d087b7217e153c23e81771e4e108426c85cf00ce0ec429c836f033a28620bbc0fd053d04067968dc501f2123408084c3000e397401a80f919ae3364223845f08b611747198f2507c60b640bc817b1d8605dc65e410189463cb40038e5d1b8a00d42a48101088e12d422d8f2507c601d437886f5039a1ccc39e8b73071a13e42f08ce682033cb40038e5d1b8a00d408080730dde42fc38c87b70ac63a2411d8f25004e40bc793423b8a923cb46e285410a0a14b404980071cba00d407c840908c23cc41fa8f271566136443385391e66067451f8f228203371407c823b0812118445f845307ea2a847938e3302220404761423b8a923cb40038e5d006a3c941f180750dde1bd485f873d004e13e47938379115a17b4798404d8e7601d2005c0071cba013400580f5013704dc744409981f22cda026c04d1b8a001c72e800b01ea3a2479587bd07d2013e09d8f2c80173cac0278f2d0132045c0058dc50f7a0136129825a8017002c07c883b1e56026400583730136111c026839d08223cc43198f331e3221440dc823e81373cac793847b009e3cb404c811701b6001c72e803b01f2026c382874b095a153c0b3c8871e5d045e1e788c91e4d026679580db000e397401d8f29089a026c37f8717022d013e0058f2b01b6001c72e803b0296371404c8f29089a326c16c86ff078a189c1f586f30e2e0dc45b48f3100e60454797804f11520efc82785031dce3c642f881fd222e471447f8a1f073502660a58dc500163cac06d80071cba00ec04a82271e4e189c5f382d90dde1c6425380991e5e0bec0a94099800e036c04a82271e4e2f9c37c874b08f60dcc049855702ce12fc11d400b9e56001c72e803b1e4a2b7c4a48dc50dfe1c5c00583db1e5a026408b400b9e563c94003800b1cb904360a58f2c8133001c72e80f50131002e4a486ff0e2e036c646800b0219091e04980071cba00ec49882d9088e4094285823b8a0a040c761422787ee1b9a0dbc45b0fa9040e0038e5d02f603dc377809f0206057a0cbc0071cba3b0c0bd8dc501b203e47928adf03ba3cac796848d0313157c2614103832e06547978f23092e040a0b9c373009a102c66641598a0a1502088c48d020b03e444741038c8a3c62080c0071cba15240bd80ff0abe3cb207fc0071cba03dc24384d90b0214142a08f25014f009c62c8c8c809f03e4027883b009e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0c0cf8171038622aa004c0431e56000407c8008808700ec794800b1e4a09446e28c0d00ae1bbc37885490f0a03fc2ae85311e5d00560058f2504a23714000803b1e52123c24d8f2b1e5e0f7c606805717321bbc2978bb8801709446e2800106e23a148278f2b08ee126c797800b1e5a0fa42a780930382305c78c400b80020dc4005904f1a02040c09d800109363cbc7428f2b08ee3a2402180151e31010e0cd82511b8a0374799805f00763ca404580071cba3c3c6a284a105121bcc8aa89d3088214dc2528430802b000424d8f2f1d12066c1288dc501ba3ccc069805f00763ca404580071cba005437786f30e32027c4518b3b1e460adc1a88b6f067222f476140158002126c7978e89033609446e280dd000e397401a805f13a62b54791828f094a445c071825302aa38ca005c0151e56000400585431e660dc41288dc500763ca48278b9909360fa47978f2d020604ec744819b19263c6414791c506a23c8a00ace850001002e00081471e6209446e283eb17310006000813700023c9c6e2800b07ae013a005c0071cba00d4021801502f2002c01d8f291e4e0db4032808b19ae33640d982e312ce38cc8c090a7030a1be4761807901ee1b5408a8f1903ea3d1c77380510f65010e0218001026e189a021cf2b0002010c06e8104808700ec794800b1e4e0b8c8c086f90002001c72e89d30209005600580011e4e00ec79480071cba005479581371b8a189c01a80dd00990056005800100763ca4793836d000e397407c81371b8a04ec01a8f2d037e0f5c71982e312ce03943ca87331e4a1cf4091844700d613d2005c00103423c9c0218f2d09b23cbc04c81591e4e010c79680010016026409b8dc507ae001c72e803501f206840e884d91e5e135426e803b1e520db424080650116336409280dd01263c9403a84ed0dde1bc485f86fd214e3a04051812f18e200540798ec30da204641dd8571054238cc37187ef01c2435c3ac87650996245c58940a39e4e010c79680010016026409b8dc507ae00ec79480071cba00d406e80750dde42fc740859d0de21bf43c28481012613b426c8f2f024a3c9407c81a103a204b483a80a31c66038422388ef0a0a1462051c00103423c9c01d8f29000e39741dd844d1d863adc47740999e4e010c79684d91e5e002c000803b1e5212042a485591e560f3c082809380763ca40038e5d006a037402b80751e4a1be43a584ad088e11340708e32808704ec000400b800204ec0218dc502f23c9c79684d91e5e002c0e1800103423c9c04985b91c663cac02981251e49002e7938f2d09b23cbc0218dc503863c9c79683d70002068400580010216001c72e803502f2068401d8f291e4e0db4032808b012638cc04681850b723b0c79580f701ba049403a8f250dde0dd436881d3005d002e0bc82730a7a002c1f681851c65024e00081a10b72002a021c13700033c9c74480430002137c08640019e4e00ec794836d09023a24000809907662dc4793803b1e520db42408e89000202641d980930e3611046a1842e812700ec7948f271d12000404c82e3078a0db42408043000e397407a8065011603e485e82fb15963c5c15b8f2f1d863c8c10e8ee70082024c21787a10dae075c5b78f0e812703e404785a90076024a04cc0071cba03d401d8f2906da120407c87910f2a1104825842f217a0bec5658f17056e3cbc7618f23011e16a4049cb6f1a89010e7448f2700763ca40038e5d1b8a00d4021809302960b8a049c043000e39746e2803500023a2407a803b1e523c9c1b6848100ca022c1e2862707ae0f647968f3110e23ccc3858f2f03360bec36d871b0e46074c2209181085e0ecc6a2862302b6036478c80931c65010e0218dc500023a2479384e509be3cbc7968099078a1c2c31340998aae06940038e5d006a00ec7948f2706da120404c8f2b01ba01d437790bf0f0a3a044778111085d0266793803b1e52408404c850508ce23bc71980a30f41010e0038e5d1b8a3a2407a803b1e523c9c2408f251a8e029c0218f2f09be06947968557024a05662dc8f2a824b069401d8f290902303406e86ef169a1e1442e855d0223186428290f51e6502662ab80f903d900060038e5d1d1203d401d8f291e4e120407c844700023cac04c8f2508a238cc0928d47014e3cbc24881108087010c521814b8f2a460482586f914b62f62092c0071cba03d401d8f290902011c3b4835d029605e47618f2d03260f2426f8c8d024a1c4a04cce8900023cac2238f2701f20564719815d1b8a102c1f38f2f033605746e2814b1e5a137c0038e5d00763ca45ec872323020b8c1ea80991e61057601d8f2902ba06ec79641599d1200047958cd719b2056478c415d880e2c920acc0530f663d1a000c447000e397407a803b1e523c9c1b68065011603e422684491c663c9402980e119aa0d740bc8ec30326056406e8dc51e32052c130826d1e5a3c3c77384df0002075c36d41598326001c72e80f51e4e00ec79481590e3643ac864878b02be143c79781a50c62127c79982891e32098478741598326128c0038e5d01ea00ec7948f27090201940458bd905f6137c7978f2d034a052c6e28627006a01d40b7815d0ddd054e23488f1189500262478008822f03dc761410183ae227a07fc4410916157204dc01b01f218cc4718f3281270984125403b8076) (ReplayFast.packedGroup 6 0x314c122418d831a062654f8a570d06356c4f9829303f23bbc0c881890be22ddc48f83491eda0c6c3da8c8683231a0c6ad89f303f21aac15285730cd2173c0c8859322261acc3508b77172e266c2918069175d064634183770036173c4f9829303f23bbc5b588411db506360c689f30d06356c06b8beb100220143a2878303220c6c1a28b74832300443418c8704262c5452a418d97d62aba0c4c2931ed506162d88c77043a21f20bcc6a10d6634fa0bbc63b036905d6473802882e70b840e082d482e313fc014416f86223e0a0b3cf4d04aa3bba0b1c15b1a5d057e5e380a082231a0463640b78c3626ca045c5d50f8502262ed8be0810f13945cc4085924e02142eb80871abe1f62043c08502be0d0c277808b0112183431f907f022102160af8085010e21b2042c085011202da0afc12711c9021e0af89270116022430587dd0ee2021c0938166810f022c044860b0ef220543ee8771125a021c17a905b00523d3c44e415f824605bc0b8815f02c620c4295891082c70c3c496812302c6022c044860b0c361de43eb88150fc6416c0b9852b105a1b2467c882f0e5220720b9c92d121a3d3c453417182de049c4708127024614ac412416f925a048c0b1830f0c2603820b4c6ab0cca0c14127810f09a5059e4628cc7110502de05b825882c705d4491415f8a52149c413415d8cf21d6a0add1830505056601787cf204d055e2d389a082ab0164025841a82a70e54595414f83be33c20a5c3f9133d051e0318e9e82870ca402e413d8f5a42141ee413b8b9618da093c1cd005104961118b9c82330464091c1c300510466342811917d616d208cc61517d62fc44ce863b1ac62fd208bd0431bd9045633f81ee8223004434440db81b6326a086c063176904162bd88d0820719a459a40b18d7602c207fc66910ad03f668f84ba81f31aa4111844280071ab400140e3862230a4505910c81c33e0c01440d780222ada05ecf4f005102ee11c805a817302dc0ff825d2036060415a40b7847a1e041a540a783fa08dc3ba8740814731346b283cd1aa9027e5ca8b4114a2093454d409ba106340201ec5f100790266199802881270a94452407391be0c7c1c1406b8aea1662033cac915e205ec6c6405f8b3e22ba02dc51b21d9015e51589c1136a07fc4ee404f85a607a2026c61b0c26016a01dc60f0d5219a408380b90b2e071c277403587f24212002c2930412017c033803b009e00d43cf8eef05d20adc19883c51dfa235463c804d0b0e3bcc6538789179a1f2c1fc84110ce211fc3a38ef51b72271c1d880dd04661e5c8c0828d21421be4002404d8f3e01342b690130b0619c43e587470eae271c11981d904ad013677782e9056e3bf402b863f0ce2160c3e587c50e8e1f8c73e863d009a01aa02bceef05d20adc77e86890dd223f44008057009a1d14035c237138d019e02f8035009e00ec8998a2e80c31524014405f807600d4027918d126d015e34487fb0f8a3bbc77e858720260ba42b682b7009a36e40a78405027a3bec77a84df1d0501362ce847f01ba2d346068ef50dde16dc866821f1dc900d601d804f04120a4c02b85f90c02167402682e9056e2f740a18139029239647418db9006a19c434488050f060d2c5c0403581ea00d41e290bd20961bd403a80b70176332443a83ff1de90136149804c80af0a4c0278f6b05d20adc1048efd06be00ec1a5877f0f02050c09c814922da1bac7318e951bc61a2402080f50ce2049c82586f500ae01cc06e863c80af013c1498f6b02723a54174803b04123bf41af80570b3a0adc0a48de306961dfc8b686890ce2050c73180f5024e1c8485090bb1e3e0b147ba819921d601843c086eb14e207e41bf863d11220374451405784123bf41a5877f22da1a243378a77095e2b12027c8bb007501361048bdd1ddd00ee5b0829304120cbc19888d517e600ec51a89bf149e010e3ba8ee280770a4c77782e9056e0f142ce803b13e22a644fe80430e821f8c86682370c7a1bbc06e8c0d13a642aa021c9fd0ea61d044fa82328077035c558402b832a213a00ac85b1ad5002e00d808d01223384469887a8013187430d8a24800f176c5094001800200ac7974001802a3c94000800907ea3cac01d8f29000e11347198053088e0d7476182511b8a0374005850f00cd00ae00a8f25000200241fa8f2b07f23cc40d280fc800f09446e28009078a001c72e80350002005479283f51e56037403a86f90e9600ec794847907f23cc40058f2d095a153c79781a50135005600483c5000e39741288dc5006a000401d8f2919ae33641b481f71e56123c1ff8f3107ca3b9c00a86f1126201e41618e33117e06347a38aa10422322a00ac0071cba09446e2803b1e520da40008009006a0f140fb8f2b07fe3cc41f28ee701f21ccc8538387088e1144719903f02f2061408b8c8c801700241e280071cba09446e28035000200ec794808b01f20ff420183f71e563cc479280dd181a015c224801b06d2386c377857f0f0a3b9c2ae86330a0a179478c8f33112e14fc24e885f1e5e3c8c29981568013010c795800b001202f2005c0431e5600540058f2504a2371407c83e322563cb2004c0431e56000400a904f003209446e280f919ae336400489311c663c640a98f46801300ec79484830012000400a904f0056002c79283690dde1e1421689630a0a)) (q (ReplayFast.packedGroup 6 0xc6a487fd1325030e5f58b5a816f149434180d70ff645d483c916902fa0bcc17b831b047222d4017843d0cda3df4096916f16f902d60f98669011a030c466884b105602048b481f9030221bc01484291a922ea2052c09b01ae1fec83c915d0d0615cc052809705620a6c33480b50406233421e90ee816b02942b980970136035c3fd907922ba19a487780d70ff641e48ae86830fae0ac4321829b119a10f445a8b5b04720ab2052c09b01ae1fec83c915d05620a6c05a90ef119a183c2b98599073219a434180a4816b026c06b87fb20f2457405882b10c8629cc30788010dd61f5c008858f16b6471c30d84a3198a181a058c0b5016215cc0af800b0c76026c05b86ab054a31f4170908316d6134c062905902d640ea062c09b0ae6057c005863b016202dc1708311207502de06b87fb20f207cc170915d166502d605a809a8163026c05880b58052035c3fd90790ae6057c0f982b10536457405a834d119902d6341857302be080c04b863b0cd210f40e188f4816304641a185f300220a4c01484fd1f1900b6152834d02da00b421e409b80221b3204bc2051ae20282047c98f049a25e2042c085028d020e042840e801f02140074067810a1b52032c0850dbd005604286d6801700542b985f300ca37f40338cb10b261acc35086af0016004400d863b0106088404b83b9205e170486f808f01360b2c19a8c7d01aa07140e781351266133c32f81568137243c8e68a1a812f17cc2b980cb1031023e1378f5f1e9a3d8c7b68e3708a2180c5e740838be60a42033c5730be601942c986bb1bfa1a0c2c2806705a21312033c5730be6019400a86831bfa0a9416d8221040e07244a240658be61a0c0ba838f0016006c1cb87ed0d0619a42b985f300ca041421e801102ed01961dc800b00361a0c334857307ee00544458243071e0e5c3f68c7d00ca210416b907d035a0354015c1cb00510056005801b0be615cc3348683177a3194405838f0d5e216c00a83f707f6019436c822122c90056005801b177a0e3c334857310161fb42f98179002218ec3418105087a06d2005c5f30c7615cc334868300ce020c0828df1002a05e45de8c65101640341c784e700161b643f680b1016a30e453640158be6020c00a802b092604aa015c5730be6020c6f888731f6a041400a842100561072041c62d002b019c2f985730d062064062801507ea37f45948f6a802b17cc7e083b70ae6171431d902f01060fdc1fd8014810717cc7dd863b0ae637f42c98fab09ce1acc22489350d422f3a00ac5730be6171469b86690e22108c1cb896f002a1b64032c10b121500ae2f988731be6101c2c88fc100563eec24c87d28057037423d85f300ca0f142ce8e8106da1e443ca910f08821bf48258083054a0a9c43b82cb011e3d647cf802b1db1020e2f98d370ae619a43418c7d01061b6410b808d0a0a393c21687a5012e036a041c2b701e6042c0878ea10e3e3b62033c0670c2e462a033c57302be17cc31d83c50afa1a0c7e685c5103221cc1dc83b700ce37cc7e0847f02323f1c1fb8dfd1f56139c21f8039126a207c7dd406787fa04647e340238d0600446ad8293004617cc7b540238ae61a0c0118af71c62026c2e24023831a1a0c6ad82a50d5615cc3348abd18fa008c0508ba70c1e166c0c78067101e052c74286e70206032467b836108e1019e1498f611bae0f5c1e98b2c804706343418d5b05260a9483e858f00463d847af8aa7078e0f24369813f1f0d008e2c78d5b05260a94355866913da23cc064821d1299004e3418d5b054a427c2db86010526063409886010d06356c05b85af054a173c050860f0b36019c04780910046030c009830b054633f418d82d1010613a40a840838d1a20143c1808301c5019e30080b70142166c1cc85af174e1aac1528683213e19940c685b70442173c017810f12122a045f2806681c70d144214067866e0c6c05083990c1e1a0c6ad829304420a94273811901c6443434687fb0ff21f5c8048029089605145a98ac900ce10940b3917b12f904c6679817e816f18040c486831ab60a4c0c286831ab616dc7b082130b9e02dc18d819102622a641a28cb70efe0f4c3a18234832316cc7b6861b145102de3008d05054a31f42d986831a0615cc4848f6d0b6e088415286011a06139c4588585011e403c35d831102fe24e405b8eef206a03fc29583990e11061614985cf030a293c4df82a50b9e1a0c1498d05000a19a416b831b068a1dfc3a1819103e6163c11b806f129a0dec5534191949e1a0c15282d706360d143c086eb052634140028669137e31f4549818f0b362f4452f418f8d060b3c15141859ed616cc7b6861b14f505fe6828b6b10e621045534131852604c40fc82210b6e3bbc6158873154d04c6149817f026216742ec85ff1ed504c600082a517ee1a0c83e813105ad05fe000800505260a9415b82eb13e207e42f78eef1ed6163c2ff859d0d060b5c0bf828513ea076439c911f048a186c7b69151030905fe7778f4d22ee456412483011c6e2584767817f132d04c618d82b705d60d143be87810ea241e437581db032207e410d8739219a447c377819304b23d3404a830105f23b3c0bf89790262063a0c9c28504aa091471b861b1a5a18dc31c883f1bad06461a2877d20f2076c3bd90090ea20adc12b82b1050a27d43208739223e) (q (ReplayFast.packedGroup 6 0x9404bc71d1af5024e0468087082604e464f8c97142e156c2ac8028810f002c84f80870cd2123c3b1904e8123016401586690d721adc104876316be0e8c233815a811b00ac68140878146021c3f88c40810f0f2c1ec8c3c807b19a43338802805700ac01481cd0531009633486671715008630d8c1e8017049c014800b011a008401e8025132201245974025807a00840468025153a00a40058f4f010e27cc024809121ce261a010c021007b0094046867f153a00a436489f3012213fc20b803d0b9e2e7c72f8c0316e900860108029011a3d3c043ca9d004a27cc0488b2f21ce2b3a010c08700420232043c08d00523d3c0434091801602340f981fd1a7e2e7a043c025011a2a7401486c90016199c0438b9f1832024419090e113e5024605c8a36810f00a401d808c804b00945d04069a0f202ca024c6ab02dd0096034808714a61874048859d00160234333802501260c5c35e86290c9234e402482e501d5024e005808d0cce00a40498acf11322c5c3548d4915c1024e7a7808c804b00940464091810e002c0468667156a024c52280251831022630e8090810f19d404680690c3a022404b809b15e6452415289f3063631842ed87e50e86021c58a409b8016023404b8ab5011218740348ae1054a27cc63085db03f21f8c3f0813b0ea2402487c825d1ab208e40c0831b06060c444c84097811201a404989f30c3a023463085db03f22bcc3f187e50fc241e43a1900915860ac458a8d59165e0a6c109831b216d024e30e89f301231e3c630408980d2023405e8a7c810f084c060406993e619d410a861d18c2176c3f287e10ece1e7480484b70b5639ac32180870581002e00580bd0119002e0058aaf001629f4093800b0d8e2a3a005c091173e049c03486bb0d661abc67c800a80d31aec3578091173e1acc67c8a5313e61aec3578091173e0224291860f0d6633e40fc806881131aec35986af01222e7c67c808d0c1e2e5430d86c715e627cc04f82a501122e4c17286a080d3049c0468a53116e00845cd8ba303d6439c5a1806915e502465d1861b01221f8c39489f281231f1473489f2811b2e945f58ba280e71f644098d2b12d1016e2d28fae8047073c0de814516a6221c61d401182fa354a001c00300422e1c00580111706008c0498b8080472a440108c95170d002e011800b1702291c00189e9052607ec10482e51ddd008e0058b81148e2e1c89a8a90801700445c180030016004c5c3400b800600445c185f113d20a4c17280111706000c7b5800b0bde2dca008c61d0006004405e8b868023000c06b88010dd6004431b4021817a000e0118b7300b62e0c0108b870cce000c5c0856700521b24039861d070a2de45768a47129627a2001c05b17062b94001821513d1000e0018b7900b62e0c0118b730bba1f943ce8ae50cf618742ec88f716f5000e02d8b830006291c57289e9158e2a42001c60f00422e1c0018073061e0382039c05b17062b94599814313d1008602d80211705016e02d84ef170d016e01486c900b62e0433389e9170a2b9433c802316e6178c2b4861b070a2de40398a47120640b2039c61315da2a0c3fa405b805200ee2f8867f082d00963648028804713bc5c380230bee2b945bd867d13d20094014833311ce2e0c32b865300ba308418d8a8300762054360853716fa20a481d403b8bb61f9a012c61b1709008e5c080230c2a2e1a011c02301322e0a011cb8115ca2a440b289e8804300845c240138d06035c3fd90790cd215cc04d80730d560a94332802304a6004c05081f3056a044c0788b05062205ac4b08ad880271a0c039802304a6025c05882930c1e046435586690ae60a9433280130b322e9c1cc803b116a0094268843d19ca2f6c07e808d0aaa3052012c2a501ae20143c1802509a6043c8298a9506220c6c071403b80e6008c129868300763e24125403b8122004c039802304a602c401d80a50051004e05880730046094c53980130c1e1aac33485730d060a94332908316d633cc2c784d3007602b421e805108e610dc28a82630d561a0c02d90ed058a0b3a011c09300462fac43c4023812602c404d802314e6183c341807302321aac3348573054a199406b87fb0fae004401481c3104202940f9858f1d56190c53580ad087a014423a847309721234212851501761832056c6ab0d06005c11081e1059e02b423a8473091a145402d40a58d5619a42b98683054a1994268860f0b320e6407f8221059e0d84431910b0dba44bc5a9402381261a0c039809701ae20143c18a471196241449f40138d0a004c011409785c2356a049c6830ae6025c039834d0cd20a9405a843d0c22046400880a5020e030c05b834d061e1aac152866502d235f43128093021e45dc42084728187041c15286ab0cd219940088103021e360405bc31b1346203437685370c362f8a05ac20314b102963418573012e01cc1a68669054a0284101843d02e602843418573012e01cc1a68669054a080c21e861111ea1aac1878685175901ce091809b01ae1fec83c8073014207cc8ae8bab169101ce058809b01ae20143c18685014a02d4275894303f2249406188df00e60d1205ac09b01ae1fec05280b10c1e15cc0f9859920f20e6405a8ba7016d030e001820a816f183c2b981f30b3223a41cc866901ae20143c18029018602dc4b981f912f6) (ReplayFast.packedGroup 6 0x3ce33a867717ad00f6331803c81e3006c34a40ef8cf20a7419090e7045a32aa036c00100da361426d857881d725dc2948a1c81c72f5c29a8b2281c31afc7b440dd89be2f5a06dcde51f3602940508f97210a3e5206bc97103fa2652055cdef1f5202ac7d8400582460012068c78f14c5007e10a82bc803b15a400e863512aa1f8c227801e803b115400e40cb9c963b5c0bd8e66818702346dc40c1811a37a205fc7830eae45aa035d08300d502ee05d89df0bca2c9a05dc5db0ba2277205bc3c5095901d61e2807480170fc400540b387de002a058c3f3001502b61e7800a81570f3400540a787a6002a052c3d70015028e1ef800a81430f8c005409f87aa002a04dc5df0015024e2f4800a811f0f24005408d87d2002a01ec51d0079013e21c803c805b144401e401b82d600f2009c6a90079001e0278228800b027c04d80290036030c05b80070c76002c2f78573002602ec354808d005a35c405886c70692029c18d80050165023600d80c3016e001c31d800b0bde004c04680a50c6e1f8c3a89079012602aa046c0290036030c05b80070c76002c2f780130c1e02b431b80a1011e1e3c04680a2816b1f8c394401b813612a40fe80aa800f001c30780b50bfe002c00d8629139602fc7fc4007818200a45a38425013602d4003872710fd03162f1800a812f04f4005402594020092009c013012d030e0098bf2811f004c04740078026001a060c01317ed02fe00983a88177004c58540b7802640f205ac01315b902ce0098ac08163004c5c340ad802625fa055c0131561029e0098b12814b004c53640a38026265a050c0131305027e0098a128137004c5fc406b8c1e0e4403540218c3a008204acd2d0dc2058a009c029039a004a049c1f9056a060412e4013812613bc00985d70d86462a049cbeb0c2a2fc2002c6830009021e6748ba880f701ec106402d8c26021a002c0050059013e002804e81230014157408d800a25b2043c0051a91020e002827680f70014822406586a6019203bc4fb161100c62f28031128100f6091803c80e71794053404383fa010a038c4a5001500f60388b0b00523d3c55d803d064221a414e802909fe1b2473f83451d9a1dfc3c0852d0ece1bac2b2905d094618f41168a0880e32fac5f1403d824e210a01cc00515d900c60fe8774804b10842118807076a0e8a011c61b19fe1e4c039401b8bb217ac5fb4005811a0524002401787b6002a002c005003600ac3348667004616740128017186633b466990d9213a4334377807b078a1fa40514017804a1adc01586b90cd2001401e820911f2074c00b827f0ec62ecc011859d0036199c68a8c3319da334c68190d9010e348430083c50062342c3f986050dca34440558c5f023e460463a86f913a500c62ce802b007200c4686847b169900c61e282850cd20824129859d0056199c2d88d2508fe01d43778749219a04343b589f5064e0adc683834f05d1009600d802b0cd2009410481e122ee094c5af80591a2a30cc62e8d0b08ae0f7c34b4025800a006c01586690cce34546198cbf19a600c40128d2104a61fa437b85e116c100c60158cbf000a334c619801b21b23454333803d00461674334860100620f1412985bd04321bdc37790cd1aea348c509403d805630cc65f822b19a500c6011859d0cd2199c30083c50b9e001400d802b186632fc66990d9043216f419786730dde1ba48668d74804b001401582e70126199c334802b197e0cbc2f0803c804700ac33486670045001601586690cce0014011c5f9144e3482002c0910b3a006c01586b90d6e348468a8c330b6e16cc06e8d0d1a4a0f4c012802318ba001413d81e71a0603441648d07191e0a3c0cc808300e202b468540058056006c2ce8091186634842db8d0d0b66349468a802318ba009465f8fc50cd2199c002832f1202111c01890db1a1618146888c5f09ce1e44676911f020100c60158c33006e006c68a8d0d07a6002c06e859d0062103468583670fee1e448c087330df20e240fd80768063006c0158d15186634341e9800b0b3a106c3028d1118be0db43c8809f08823ffc21740238056348468a8025197e0f4c00586690d72199c35b809505060014197890117b611d420680230051009601586690cce00943df814f0412342c0188c5d04a6054a048c02b1866006c68a83eb0016173c3198d250b8210840a6808c804b01643df401b805630cc04d801b004a00ac65f8d0b046215fc01ec6691419006e05280a1013600f41fa801b005616ec0488d1c815b1814688403d807a026a052c09b0cd2199c40183fd0136173c334864b0c8e199c8a885c3144d028e3008d208137026c01580a308263482051d09f0125026e012802b197e026c0158d0d014200ac2e48a170ab2136468e409f806e0f142ce802b00f21bbc85f90cd075a027c2448cd30b66349203cc3c500f102860158d18813f075405f409b812619a433383ff0c01025e30d8bf8812300ac68684d9142d009604880250cd2199c2eb8b60810f00ac1178c32804b021c015802507fe3482012c025012700ac6904025810e0f143348667082617e404981210b3a19a41048ce9011a00ac35c86b7004a077c47c81e7056e16ec2a98129012d009609080ef0056192c323864f0d72199c35b864d0b9a124c42f82df05d207340dc88530a8a09fc2a984e30a2e)))) (q (q (ReplayFast.packedGroup 6 0x379a094c0810ac9049e0738081013e014c5f2821d183504860818028823f020401440db81d6036a08cc0111355045e0408afd077a159206bc127125d021e09380d68093049c04340058092001201dc03b0009045608a80048227105c0024111830e0012087cc050009043609391c48217049c89b410598020012081cb09000904060938ba881fb049c80c40fb824e253a07bc12715a103ce641800481df28ec00240eb824e2742074c1271069038e093883281b3049c1af40cb824e313a063c127018d03160938a8281773e0c00240b9978a0012058c12715e9027e353800481330b94002409589fe0012049c69f0009022634d800481031b24002407d8cfe001203dc12715c5000e093800280f3049c19d4077824e074203ac1271385019e0938b8e80bb17c4002405b8bea001202cc5f70009015634e800480a71a8c0024051824e2fa2026c1270526082477c40458132001201fc127047d00de01481c3000a00fc0148007002226a41728005024e00b40088003006e00ec190805d135500fe0028029002a00fc01b8681000a00c42e788e7018900c6018802d0c7a1f8c4fe89b91422186c026801d13f100fe0938003064243840e1802c806f070c0134033802226a2016c01112e5009e00889888033049c5bd40158052070c007c0111301001e002812700a600542fa800700323f0a003c0271e0a001c007800500a600542fb85f5005a00847e1402d800a049c02980150bea00666278f64800f014c03b800500a614047de80150bee17d42e7800718e23a740168033038600dc26d84df1f7e3ebc5198405003234c40a84037824e03cc5bd8bd706422bba019c005024e014c00a85f50bee14047de800718e23a7401680331f5e137c5bd854b142900ce002812700a614040038c71002a17d42fb8fbd1d3a00b42e7840502a2000c0c18321098203aa016c9dd13b2277c26d84df12b90056002802700a63f043d1802d0a022bac4a38fbd0d4a40cc00a865314dd005600a80ba805b049c0138f0504623d9411f8dec804f00140298aeb000a014c0138fc10bee1d8c5d980071a6600cc0d38c7115f21a0428080371f7e28cc2458155005a01ea01bc005024e014c2808fbd004e3f042fb8763006e13647d78161238a3d9201bcbd71eca00140938053004e3f042fb8763189e333c8e28fc30002058402d4033800a014c0138fc10bee3a743b185011f7a00dc7df8a331f5e137c01940379d3a136c019c62917ae18747e14027800a014c2e78947000a049c02985cf0f46001c6388bb100023d946279137238a3f0c19f85450b420aec0718fbe800f3d94002812700a62bac28080070222009c5d880010d4a195c7e08293189e097c89b8fc306120cf42d088331f31009e00280530a02001c81986b30d4a194c0888c571f823ef45758f050b2a02ec00a822d01f900560938a0d0ba227bc2a58a1c800f049c0498005002a014c57580071eae33740008027006618a47e14033800a014c5758008804f049c0194007804e001a019c117047e3d92013c005002a3c1402985f715d618a47e18021001f07f41ad4007800a08e4129801500a62bac280800f0002001c35186b30d6a049c5db4007800a049c0298aeb1a66195432b8681000e0c244e88f98801f00140298501002a3c140eb85cf1f7a3b5c03180270dde1cc40198ded0822101402a8fa71f5e01141b3820106aa003c36284c6806700dc03c4015800a014c2fb8ce90ec62ecc104805102b200bc0e981e11eae005401940278e9243343e3824102ba06ba00ac127000a014c2fb8ce917661d8c028802f03be000403181e11eae074c104815904a614047de8ed7082210147d38faf06ce015401f801500ce1d343c887c7004e3e6471e8fbe807f00fc725826d1ec9015607d80f71d3a04cc7334033824e094c0298ed71bda3d9489b826d067a392c7cc80d900661f1c8d2807480a3001402985011f7a3b5c03e805900a201546f68fa71c96032c73380d903b901de01480770009014e0028171000a049c040867f18021a8c35986b500a634b40448861024e024e1498f64811302541044053800a02043888fbd1bda02947d785b7000202847d385431f8630042ce88a90fbe3c1408b80531aea392c86686ef127902067de8093010202246f64081810203a47b2408181262ce404040939f5e3ef404f80a51bda023c7e08fa7167e3d92044c0a1210a3e9a034c005024e0c3c3e791030351004601480bd002229fc09380050022000c1908089016213fc0348127000a000c19086c90666024c76684b1196d02c600889c4811300444e28005024e000c1908011155600ec034c05d1559004607f8089002202e40808127000a000c766852d053a0c8433b86c909fe159403484a3195e162465580ef0efe1dec10a822b0ece1e6c15f8bef17120ccc27280b08203001401d812700061b0c8c940b9800a049c0018a0d007629d45074011824e000c04480b9002243a44dc40b9824e40740014011824e001400180890d9224540348039056600444f14089800a049c05e89d7000602e4586803b01122c3a05cc005024e02f44eb80030d9202e45fe8a3915a600e44cc40bd817a001207fc005005203fc7a78005024e000c5838321140e017401d8bd681ff049c014800317aa03fc5838321154a438450340ff9e9e001207ec2290001) (ReplayFast.packedGroup 6 0x1600780bd005200cc02e80110036183c009832b00d6045c00f800501c601e400c401f801e00cc02e8026803300cc0088f711ede029400c8dd88027003c019805d00360464083803100262efa00bc11f0229003e0078016800302f400080f8803b00bc873401b8c3a0054001800b00360a74190801e8037006c00e809b001a02f4586401d81a2000a00dc61d002a002c04587c50169005e2fd8032801b0164019400b801200cc2e78016801302f400180330012275c2e7829d0cf20c841a38ecd18a232ac3be877f0ef6018c0ea90790ece1e6c80482b317123d2c020819b01ea187c6ba80250e724334006872d0dde0afc27084e50dc615ac1b582010016094c02d805900350026004800321ce271200bc075001e0dfc30e89cc8013002401985cf000600b44eb89b9138a397c4f18311054a02fc3f58a63001e283a004c033002e173c00489c5006a278c18780390046283400e8a10804727544ff8a0313f60a9401140359cbe000a004c029005a00cc02e8059020e03bc314800921aa02f407c40338052070c089807d004f02f401340238cee008a013c003004e29d408c403181de00a2015c02900762c3a009c5230025007630d801c804b0754032401b958a28840338bff14ed002e0598c9100150006859800080330524000401781120002008c0550001003e000800f0032009402d814900ba0e6c00880172052376c0468f78802f0004008802500aa016c02e800f073600ac7bd40118002009402a805b0292004400b80a30139005e0008011004a015400c90291f0d0046012805b0032005c01b400f804a0174091801b005a00cc00781fd0021006e0148001004a016c00c814900ba022402a8565007214b400d82090656013406180f28033009402d8019097a070c012805d0b9e128c007803100650066000802500b6022403e8019091e00d401c809900f2049404840358002009465d805b0946052402e80550b9e00f410480351df602846dc403d8002009402e820900b632ec00c848f0946173c01a880f1de500d667380d880330004012805b0e1601542e78139006a32ec00c8a4b16a216fc41b40198946339c00c403580020094044805b00aa04e404c870b007201e406280cf01fd0096000814d00490046008800f0006397c4c6402580fa0092017c001010e02640fe898b0d8e26c200dc0010132006a012c11f012500060008007812a00a2000c025000e00a425a8929004a001c014809f000201641048415020600bc0968229152500be000832a804b00041958025011e3d9a012c001000e0cac09683c11ec1001e096800106563d9c0038025006a00a404f801717ca00041958f5e804b0484014809f00b20094040852d0ac90096000820906563bbc00dc0571d9a0362000c121014e02ac01f800118e200bc01280d3021a04bc0848d7d00362a4c45f805917650096015803d005e00fc05580a7025a006c01281610c5e3d7404b80e2807b00bc0008c71061e0c1432b810f005100be0008c7101fa031c16680790cd60c22000c03f015604b40538001063603f406380790c5e0c3c028820f005e068c1b28151007a035c0c1818b0236047413f827902b218443b1403d8102027c01c81c300b2255c13c81f312ea25644b2402f9ece00940b08097120e2f5a000c001025a18a200dc0eb1eb9000601f812d0002006c0b0802902a2070c3e84025917e2a4c02c87628037000401f80ab019a0324069810d091e0ed400d807702a2060c08d811d005e05643bb8111023a00fc0558025015604b465483f91c42255c06d401b8936123c0944001814e000409680470096013c02f80d30192012c053812d015601240008047007e124424b8053091601dc078801b0079014e18782430102014c32b86250176029c000826704d62a4c45980091d1a31ec6fa405f814e04b40558049061e4664014808100a6195c182819f1141013e0708f6c8097029c09680ab0092042c08680ed06ca189432b80ac8093000402380fb01c603ac02f806d00b214b457d80e8808f3a6448c8f9701ba3e6a01fc03f0156029c02481010182105420880290102014c32886570ca6011c05c8613017602a423a81370282069423682690d0e125c0f88e4d0a8e013c0174047805202042a480ab018210540038411080a01241298047116609e4687856501ce2254034804b026e0392025c0070156029c000888710aa197c05b804b0f4d01a607e81b080970214191832d00f5011e06f8047038602ba024c0c1023e02ac20a804b00fe104401480530ca2016410681e103ca1d8c02480831a1e1594058806901a903967cd80e51f2d01a632a8049092e01a406dc65f01b503967218f95044a3a6206dc07901ee3d72058c61308e901fe03f80ab825a02ac014809f0bf6184409340ab825a00d400380b1025a00d400383c1015600a41218081018217ec49d80e50b1e16340538a9305060c3c03c80da806b128c01a40a7825604840f38131014e01f40828053029e2aa2098c10b021a2f22095c121045201f402986b30d6a1cd2055c12b015504b603e80ad823e014a047c0ad011e02940038f5f2102375a060c09f0051029e0908228812f00047b685a51ec100d604b812d014e00d40608fb0825b04b400b808d1bcd04b67d480a31bdd029e05680a71bdd04ae0958de901423e8a095c08f014a)) (q (ReplayFast.packedGroup 2 0x1cc60e80bd164e3b3429680b903862f2c295801c800f001c005801500e6000400280171bc2032c0108e1e800b0034000c00300360014007803300ba0004014800901de0a5a004c01106420022008c0bd001e006c0154009801e00cc02e801b000a005405e85cf00120d1465b877d00e241e4581914f14b9) (q (ReplayFast.packedGroup 1 0x1c00d800b001a019c05e8015164e439c14e867906420d141158a96801b00540218002800f001c00080610006005400d84e9002e00260058001000a) (ReplayFast.packedGroup 0 0x60004022801b00c200140048014800b01bc0008045000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33035 : (runProg 6 (evenMask 217) (s33035,get4 s33035 0) p33035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h42 h46 h56 h63 h64 h76 h80 h84 h87 h90 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s33035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,Z7844,(R u1 Z3 1)⟩,⟨Z887,(R Z5143 u84 84),Z887,Z887⟩,⟨Z1851,(R (R Z5792 u107 107) u117 117),Z1851,Z1851⟩,⟨(R (R Z2718 u84 84) u120 120),Z6856,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4260 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,(R (R Z5318 u90 90) u107 107),Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z6160,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z7203,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,Z5457,Z1487,Z1487⟩,⟨(R u76 Z2288 76),Z6492,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3376,(R Z7523 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z4942 u42 42) u90 90) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1704 65),(R (R Z5611 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6700,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3617,(R Z7715 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4060 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R Z5178 u84 84),Z958,Z958⟩,⟨Z1869,Z5855,Z1869,Z1869⟩,⟨(R u63 Z2836 63),Z6881,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z287,Z4319,Z287,Z287⟩,⟨(R u57 Z1244 57),(R (R (R Z5363 u42 42) u90 90) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2024,Z6222,Z2024,Z2024⟩,⟨Z3119,(R Z7255 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z493,(R (R Z4570 u42 42) u106 106),Z493,Z493⟩,⟨(R u63 Z1560 63),Z5483,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6526 u24 24),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3428,(R Z7587 u24 24),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5010,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1762 u106 106),(R (R Z5667 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2620,Z6757,Z2620,Z2620⟩,⟨Z3665,(R Z7740 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4140 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R (R Z5225 u42 42) u106 106),Z1046,Z1046⟩,⟨(R Z1921 u117 117),Z6002,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2941 57),(R Z6991 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4356 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),(R (R Z5399 u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2079 u120 120),(R Z6360 u24 24),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7320,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4608 u107 107) u117 117),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5521,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6584,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3509,Z7608,Z3509,Z3509⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5073 u84 84) u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1816 u107 107),(R (R (R Z5713 u42 42) u106 106) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2658,Z6806,Z2658,Z2658⟩,⟨Z3763,(R Z7761 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4176 u84 84) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R (R Z5268 u42 42) u106 106) u107 107),Z1105,Z1105⟩,⟨Z1956,Z6068,Z1956,Z1956⟩,⟨(R u121 Z2962 121),(R Z7124 u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4427,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u76 Z1426 76),Z5431,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2202,Z6428,Z2202,Z2202⟩,⟨Z3326,Z7393,Z3326,Z3326⟩⟩,⟨⟨Z623,Z4676,Z623,Z623⟩,⟨(R u80 Z1652 80),(R (R Z5555 u107 107) u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2499 80),Z6642,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3570,(R (R Z7690 u24 24) u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),(R Z5102 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1832,(R (R Z5763 u42 42) u106 106),Z1832,Z1832⟩,⟨(R u56 Z2677 56),(R Z6835 u24 24),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3826,Z7808,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5149 u42 42) u84 84) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1856,(R Z5800 u107 107),Z1856,Z1856⟩,⟨(R (R Z2741 u54 54) u61 61),Z6863,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4272 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6180,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7217 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4506,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1498,(R (R Z5465 u42 42) u106 106),Z1498,Z1498⟩,⟨(R u46 Z2297 46),(R Z6500 u24 24),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3384,Z7550,Z3384,Z3384⟩⟩,⟨⟨Z683,(R (R Z4956 u42 42) u106 106),Z683,Z683⟩,⟨Z1735,(R Z5618 u107 107),Z1735,Z1735⟩,⟨Z2590,(R Z6721 u28 28),Z2590,Z2590⟩,⟨Z3633,(R Z7726 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4082 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5188 u84 84) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1879,Z5964,Z1879,Z1879⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6905,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z292,Z4328,Z292,Z292⟩,⟨(R u121 Z1277 121),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u56 Z2047 56),Z6244,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7264,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4576 u42 42) u106 106) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 Z1566 63),(R Z5495 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6536 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3445,(R Z7591 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5015 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R Z5673 u107 107),Z1773,Z1773⟩,⟨Z2635,Z6761,Z2635,Z2635⟩,⟨Z3690,(R Z7744 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4150 u42 42) u84 84) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u87 87),Z5240,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1925,Z6016,Z1925,Z1925⟩,⟨(R u121 Z2950 121),(R Z6995 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4380,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,(R Z5406 u90 90),Z1375,Z1375⟩,⟨Z2083,Z6376,Z2083,Z2083⟩,⟨(R u126 Z3302 126),Z7326,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4630,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R Z5532 u42 42) u106 106),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,⟨Z3517,Z7627,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5081 u84 84) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1820,Z5733,Z1820,Z1820⟩,⟨Z2663,Z6811,Z2663,Z2663⟩,⟨Z3780,(R Z7765 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4206,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,(R (R Z5272 u42 42) u106 106),Z1110,Z1110⟩,⟨Z1966,Z6084,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7148,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4440,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5435,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2242,Z6444,Z2242,Z2242⟩,⟨Z3333,Z7500,Z3333,Z3333⟩⟩,⟨⟨Z632,(R Z4696 u117 117),Z632,Z632⟩,⟨(R u1 Z1666 1),(R Z5562 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6652,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,(R (R Z7694 u24 24) u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,(R (R Z5769 u42 42) u106 106),Z1836,Z1836⟩,⟨Z2682,(R Z6841 u28 28),Z2682,Z2682⟩,⟨Z3830,Z7822,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5153 u42 42) u84 84) u106 106) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1860,(R (R Z5812 u107 107) u117 117),Z1860,Z1860⟩,⟨(R u126 Z2816 126),Z6867,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5342 u42 42) u90 90) u106 106),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u71 Z2012 71),(R Z6192 u24 24),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3103,(R Z7244 u24 24),Z3103,Z3103⟩⟩,⟨⟨Z436,(R Z4539 u117 117),Z436,Z436⟩,⟨(R u126 Z1536 126),(R (R (R Z5469 u42 42) u106 106) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2334,(R Z6510 u24 24),Z2334,Z2334⟩,⟨Z3390,Z7569,Z3390,Z3390⟩⟩,⟨⟨Z705,Z4979,Z705,Z705⟩,⟨Z1744,(R (R Z5653 u42 42) u106 106),Z1744,Z1744⟩,⟨Z2605,Z6740,Z2605,Z2605⟩,⟨Z3644,(R Z7731 u24 24),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,(R Z4107 u117 117),Z35,Z35⟩,⟨Z986,(R Z5201 u90 90),Z986,Z986⟩,⟨Z1895,Z5984,Z1895,Z1895⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6959,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z296,Z4340,Z296,Z296⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5380 u42 42) u90 90) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2058,Z6260,Z2058,Z2058⟩,⟨(R u126 Z3199 126),Z7283,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4590 u107 107),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1580,Z5510,Z1580,Z1580⟩,⟨(R u63 Z2404 63),(R Z6550 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3488,(R Z7595 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z751 71),(R Z5043 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨Z2645,Z6772,Z2645,Z2645⟩,⟨Z3726,(R Z7750 u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4160 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5247,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1931,Z6028,Z1931,Z1931⟩,⟨(R u121 Z2954 121),(R Z7000 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4392,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,Z5420,Z1384,Z1384⟩,⟨(R u121 Z2128 121),Z6404,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z7346 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z596 76),Z4650,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u80 Z1640 80),(R (R (R Z5542 u42 42) u106 106) u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u46 Z2465 46),Z6616,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3528,(R Z7636 u24 24),Z3528,Z3528⟩⟩,⟨⟨(R u80 Z808 80),(R Z5088 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1824,(R (R (R Z5753 u42 42) u106 106) u107 107),Z1824,Z1824⟩,⟨(R u56 Z2667 56),Z6822,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3787,Z7779,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z160,Z4224,Z160,Z160⟩,⟨Z1116,(R Z5279 u107 107),Z1116,Z1116⟩,⟨(R Z1974 u110 110),Z6120,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3021 57),Z7156,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4452,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5439 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2259,(R Z6456 u28 28),Z2259,Z2259⟩,⟨Z3352,(R Z7513 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z647,(R Z4908 u84 84),Z647,Z647⟩,⟨(R u65 Z1689 65),(R Z5582 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z6672,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,(R Z7701 u24 24),Z3596,Z3596⟩⟩,⟨⟨Z859,(R Z5125 u84 84),Z859,Z859⟩,⟨Z1842,(R (R (R Z5775 u42 42) u106 106) u117 117),Z1842,Z1842⟩,⟨Z2694,(R Z6845 u28 28),Z2694,Z2694⟩,⟨Z3837,Z7827,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R Z5163 u84 84) u107 107),Z940,Z940⟩,⟨Z1865,(R Z5828 u117 117),Z1865,Z1865⟩,⟨(R u56 Z2826 56),Z6876,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z268,(R Z4306 u90 90),Z268,Z268⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5350 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u71 Z2019 71),Z6208,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3114,(R Z7248 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R Z4558 u42 42) u106 106),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R Z1547 u90 90),(R Z5475 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2344 u110 110),(R Z6518 u24 24),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3422,(R (R Z7578 u24 24) u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4992 u42 42) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R (R (R Z5663 u42 42) u106 106) u107 107),Z1757,Z1757⟩,⟨Z2611,Z6748,Z2611,Z2611⟩,⟨Z3651,(R Z7736 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4128 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5212 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1902,(R Z5992 u28 28),Z1902,Z1902⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z6983 u24 24),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4348,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1355,(R Z5390 u90 90),Z1355,Z1355⟩,⟨Z2071,Z6276,Z2071,Z2071⟩,⟨(R u126 Z3206 126),Z7288,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4600 u107 107),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1600 u87 87),Z5514,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2423,(R Z6568 u28 28),Z2423,Z2423⟩,⟨Z3500,Z7601,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R (R Z5063 u42 42) u84 84) u106 106),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1797,(R (R Z5709 u42 42) u106 106),Z1797,Z1797⟩,⟨Z2651,(R Z6795 u24 24),Z2651,Z2651⟩,⟨Z3752,(R Z7754 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4168 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5258 u42 42) u106 106),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u46 Z1942 46),Z6052,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2958 121),(R Z7084 u24 24),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4404,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,Z5424,Z1390,Z1390⟩,⟨Z2194,(R Z6412 u28 28),Z2194,Z2194⟩,⟨Z3322,(R Z7360 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z615,(R Z4658 u117 117),Z615,Z615⟩,⟨(R u80 Z1646 80),(R (R Z5546 u42 42) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2489 80),Z6632,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3563,(R Z7650 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5093 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,(R (R (R (R Z5757 u42 42) u106 106) u107 107) u117 117),Z1828,Z1828⟩,⟨(R u56 Z2672 56),(R Z6830 u24 24),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3805,Z7793,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4240 u117 117),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1123,Z5301,Z1123,Z1123⟩,⟨(R u7 Z1981 7),Z6136,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7175,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4474 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1475,Z5447,Z1475,Z1475⟩,⟨(R (R Z2268 u12 12) u42 42),Z6472,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3359,(R Z7517 u24 24),Z3359,Z3359⟩⟩,⟨⟨Z652,(R Z4919 u84 84),Z652,Z652⟩,⟨(R u65 Z1698 65),(R (R Z5598 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6688,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7707 u24 24),Z3613,Z3613⟩⟩,⟨⟨Z875,(R (R (R Z5138 u42 42) u84 84) u106 106),Z875,Z875⟩,⟨Z1847,(R (R (R Z5784 u42 42) u106 106) u117 117),Z1847,Z1847⟩,⟨(R (R Z2714 u84 84) u120 120),Z6850,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3858,Z7832,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,Z7849,(R u1 Z5 1)⟩,⟨Z897,(R (R Z5144 u84 84) u117 117),Z897,Z897⟩,⟨Z1852,(R Z5794 u107 107),Z1852,Z1852⟩,⟨Z2735,Z6858,Z2735,Z2735⟩⟩,⟨⟨Z194,(R Z4263 u90 90),Z194,Z194⟩,⟨Z1128,(R Z5319 u90 90),Z1128,Z1128⟩,⟨(R u7 Z1992 7),Z6164,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z7204 u24 24),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4496,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1495,Z5459,Z1495,Z1495⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6494 u24 24) u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3378,(R Z7524 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z679 80),(R Z4950 u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1712,(R (R Z5612 u42 42) u106 106),Z1712,Z1712⟩,⟨(R (R Z2582 u54 54) u58 58),Z6708,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3619,(R Z7716 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5181 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1870,(R Z5864 u117 117),Z1870,Z1870⟩,⟨Z2838,Z6882,Z2838,Z2838⟩⟩,⟨⟨Z289,Z4320,Z289,Z289⟩,⟨(R u57 Z1248 57),(R Z5371 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z6224,Z2030,Z2030⟩,⟨Z3120,Z7258,Z3120,Z3120⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4571 u42 42) u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 Z1563 63),Z5489,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6528 u24 24),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3430,(R Z7588 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5012 u42 42) u106 106) u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1763 u106 106),(R (R (R Z5668 u42 42) u106 106) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2623,Z6758,Z2623,Z2623⟩,⟨Z3668,(R Z7741 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4142 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1047,(R Z5231 u117 117),Z1047,Z1047⟩,⟨(R Z1922 u117 117),Z6004,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6992 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4364,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1369,(R Z5401 u90 90),Z1369,Z1369⟩,⟨(R Z2080 u120 120),(R Z6364 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4614 u107 107),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1606,(R (R Z5522 u42 42) u106 106),Z1606,Z1606⟩,⟨(R Z2451 u127 127),Z6588,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3510,Z7612,Z3510,Z3510⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5075 u84 84) u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1817 u107 107),(R (R Z5715 u42 42) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2660,(R Z6807 u24 24),Z2660,Z2660⟩,⟨Z3775,(R Z7762 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,(R (R Z5269 u42 42) u106 106),Z1107,Z1107⟩,⟨Z1957,Z6072,Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z7126 u24 24),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4430 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,Z5432,Z1427,Z1427⟩,⟨Z2204,Z6432,Z2204,Z2204⟩,⟨Z3327,Z7489,Z3327,Z3327⟩⟩,⟨⟨Z625,(R Z4680 u117 117),Z625,Z625⟩,⟨Z1654,Z5559,Z1654,Z1654⟩,⟨(R u80 Z2500 80),Z6644,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3572,(R (R Z7691 u24 24) u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5105 u42 42) u84 84) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R (R (R Z5764 u42 42) u106 106) u117 117),Z1833,Z1833⟩,⟨(R u56 Z2678 56),(R Z6837 u24 24),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3827,Z7810,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5150 u42 42) u84 84) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1857,(R (R Z5803 u107 107) u117 117),Z1857,Z1857⟩,⟨(R (R Z2743 u54 54) u61 61),Z6864,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5330 u42 42) u90 90) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6184,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7218,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4524,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1499,(R (R Z5466 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u46 Z2299 46),(R Z6502 u24 24),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3385,Z7557,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z689 80),Z4960,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1736 u42 42),Z5625,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2596,Z6724,Z2596,Z2596⟩,⟨Z3635,(R Z7727 u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4084 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z5193 u90 90),Z973,Z973⟩,⟨Z1888,Z5968,Z1888,Z1888⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6915,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z293,(R (R Z4330 u42 42) u106 106),Z293,Z293⟩,⟨(R u121 Z1279 121),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2048,Z6248,Z2048,Z2048⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7268,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z519,(R (R Z4582 u42 42) u106 106),Z519,Z519⟩,⟨(R u63 Z1568 63),(R Z5499 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6538 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3446,(R Z7592 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5016 u42 42) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,Z5680,Z1787,Z1787⟩,⟨Z2638,Z6765,Z2638,Z2638⟩,⟨Z3691,(R Z7746 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4152 u42 42) u84 84) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5241,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u46 Z1926 46),Z6020,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2951 121),(R Z6996 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4382 u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1378,(R (R Z5413 u90 90) u117 117),Z1378,Z1378⟩,⟨(R u57 Z2095 57),Z6380,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3303 126),Z7329,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4632,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),Z5534,(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2455 46),Z6602,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3519,Z7628,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5082 u84 84) u90 90),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1821,Z5738,Z1821,Z1821⟩,⟨Z2664,Z6812,Z2664,Z2664⟩,⟨Z3783,(R Z7767 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4214 u42 42) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R (R (R Z5273 u42 42) u106 106) u117 117),Z1112,Z1112⟩,⟨Z1969,Z6092,Z1969,Z1969⟩,⟨Z3018,Z7153,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),Z4442,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1447,Z5436,Z1447,Z1447⟩,⟨Z2247,Z6448,Z2247,Z2247⟩,⟨Z3335,(R Z7501 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z635,Z4702,Z635,Z635⟩,⟨(R u1 Z1669 1),(R Z5568 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2515 57),Z6656,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,(R (R Z7695 u24 24) u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),(R Z5120 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,(R (R (R Z5770 u42 42) u106 106) u117 117),Z1837,Z1837⟩,⟨(R u56 Z2683 56),(R Z6842 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3832,Z7823,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R (R Z5155 u42 42) u84 84) u106 106),Z917,Z917⟩,⟨Z1861,Z5817,Z1861,Z1861⟩,⟨(R u126 Z2818 126),Z6868,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4292 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5345 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u71 Z2013 71),(R Z6196 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3104,(R Z7245 u24 24),Z3104,Z3104⟩⟩,⟨⟨Z440,Z4548,Z440,Z440⟩,⟨(R u126 Z1541 126),(R (R Z5471 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,(R Z6512 u24 24),Z2336,Z2336⟩,⟨Z3412,Z7572,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4981 u42 42) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,Z5658,Z1750,Z1750⟩,⟨Z2607,Z6741,Z2607,Z2607⟩,⟨Z3645,(R Z7732 u24 24),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R Z5204 u90 90) u117 117),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1897,(R Z5986 u24 24),Z1897,Z1897⟩,⟨(R u56 Z2884 56),(R Z6961 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z297,Z4342,Z297,Z297⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5382 u90 90) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2061,Z6264,Z2061,Z2061⟩,⟨(R u126 Z3201 126),Z7284,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4592 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1582,(R (R Z5511 u42 42) u106 106),Z1582,Z1582⟩,⟨Z2405,(R Z6552 u28 28),Z2405,Z2405⟩,⟨Z3489,(R Z7596 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5052 u117 117),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1791,(R Z5698 u117 117),Z1791,Z1791⟩,⟨Z2646,Z6778,Z2646,Z2646⟩,⟨Z3729,(R Z7751 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4162 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R (R Z5248 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u46 Z1933 46),Z6036,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2955 121),Z7008,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4396,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1385,(R (R Z5421 u42 42) u106 106),Z1385,Z1385⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6406 u24 24),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3318,(R Z7352 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨(R u80 Z1642 80),(R (R Z5543 u42 42) u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6620,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3530,(R Z7639 u24 24),Z3530,Z3530⟩⟩,⟨⟨Z811,(R Z5089 u84 84),Z811,Z811⟩,⟨Z1825,(R (R (R Z5754 u42 42) u106 106) u107 107),Z1825,Z1825⟩,⟨Z2668,Z6826,Z2668,Z2668⟩,⟨Z3789,Z7786,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4228,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1118,Z5285,Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z6124,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3022 57),Z7163,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R Z4456 u117 117),Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5444 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6460,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3353,(R Z7514 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z649,(R (R (R Z4911 u42 42) u84 84) u106 106),Z649,Z649⟩,⟨(R u65 Z1692 65),(R (R Z5588 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6676,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,(R Z7702 u24 24),Z3609,Z3609⟩⟩,⟨⟨Z864,(R (R (R Z5128 u42 42) u84 84) u106 106),Z864,Z864⟩,⟨Z1843,(R (R Z5777 u42 42) u106 106),Z1843,Z1843⟩,⟨Z2695,(R Z6846 u28 28),Z2695,Z2695⟩,⟨Z3839,Z7828,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3931,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R Z5168 u84 84) u117 117),Z941,Z941⟩,⟨Z1866,(R Z5833 u117 117),Z1866,Z1866⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6878,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z269,(R Z4308 u90 90),Z269,Z269⟩,⟨Z1235,(R Z5352 u90 90),Z1235,Z1235⟩,⟨(R u71 Z2021 71),Z6212,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3115,(R Z7250 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4562 u42 42) u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1553,(R (R Z5477 u107 107) u117 117),Z1553,Z1553⟩,⟨(R Z2345 u110 110),(R Z6520 u24 24),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3424,(R Z7581 u24 24),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),Z5000,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u106 106),(R (R Z5664 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2612,(R Z6753 u24 24),Z2612,Z2612⟩,⟨Z3654,(R Z7737 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4132 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z5215,Z1032,Z1032⟩,⟨Z1908,Z5996,Z1908,Z1908⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z6985 u24 24),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4350,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1358,(R Z5392 u90 90),Z1358,Z1358⟩,⟨Z2074,Z6284,Z2074,Z2074⟩,⟨(R u126 Z3208 126),Z7289,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4602 u107 107),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5515,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2429,Z6572,Z2429,Z2429⟩,⟨Z3501,Z7602,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5066 u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1813 u107 107),(R (R Z5710 u42 42) u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2652,(R Z6796 u28 28),Z2652,Z2652⟩,⟨Z3756,(R Z7757 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z87,(R Z4170 u84 84),Z87,Z87⟩,⟨(R (R Z1101 u30 30) u54 54),Z5261,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1951,Z6056,Z1951,Z1951⟩,⟨(R u121 Z2959 121),(R Z7096 u24 24),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4408 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,Z5425,Z1391,Z1391⟩,⟨Z2196,Z6416,Z2196,Z2196⟩,⟨Z3323,Z7367,Z3323,Z3323⟩⟩,⟨⟨Z618,(R Z4660 u117 117),Z618,Z618⟩,⟨(R u80 Z1649 80),(R (R (R Z5547 u42 42) u106 106) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2490 80),Z6636,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3564,Z7659,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z825 1),(R Z5095 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,(R (R (R Z5759 u42 42) u106 106) u107 107),Z1829,Z1829⟩,⟨(R u56 Z2673 56),(R Z6831 u24 24),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3806,Z7795,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4248,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1124,(R Z5308 u117 117),Z1124,Z1124⟩,⟨(R u7 Z1984 7),Z6138,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z7179,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4478 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1476,(R (R Z5454 u42 42) u106 106),Z1476,Z1476⟩,⟨Z2285,Z6476,Z2285,Z2285⟩,⟨Z3372,(R Z7518 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z657,(R (R Z4927 u42 42) u106 106),Z657,Z657⟩,⟨(R u65 Z1700 65),(R (R (R Z5608 u42 42) u106 106) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6690,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z7708 u24 24),Z3614,Z3614⟩⟩,⟨⟨Z877,(R (R Z5139 u84 84) u107 107),Z877,Z877⟩,⟨Z1848,(R Z5789 u107 107),Z1848,Z1848⟩,⟨(R (R Z2715 u84 84) u120 120),Z6853,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3859,Z7835,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R Z5146 u84 84),Z909,Z909⟩,⟨Z1854,(R Z5796 u107 107),Z1854,Z1854⟩,⟨Z2738,Z6859,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4264 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5320 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6168,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z7213,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R Z4498 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1496,(R Z5460 u117 117),Z1496,Z1496⟩,⟨Z2295,(R (R Z6496 u24 24) u28 28),Z2295,Z2295⟩,⟨Z3380,(R Z7526 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z680 80),Z4953,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1724,(R (R (R Z5613 u42 42) u106 106) u117 117),Z1724,Z1724⟩,⟨(R (R Z2585 u54 54) u58 58),Z6712,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3620,(R Z7717 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4071,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5183 u84 84) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨(R u63 Z2839 63),(R Z6890 u24 24),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z290,Z4322,Z290,Z290⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2042 56),Z6232,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3121,Z7261,Z3121,Z3121⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4574 u42 42) u106 106) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1564,(R Z5490 u117 117),Z1564,Z1564⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6530 u24 24),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3441,(R Z7589 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5013 u42 42) u106 106),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1764 u106 106),(R (R Z5670 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2632,Z6759,Z2632,Z2632⟩,⟨Z3670,(R Z7742 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4144 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,Z5235,Z1049,Z1049⟩,⟨(R Z1923 u117 117),Z6008,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6993 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4371,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1372,(R Z5403 u90 90),Z1372,Z1372⟩,⟨(R Z2081 u120 120),Z6368,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7323,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4616 u107 107),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5524,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6592,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3512,Z7622,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1818,(R Z5717 u107 107),Z1818,Z1818⟩,⟨Z2661,(R Z6808 u28 28),Z2661,Z2661⟩,⟨Z3776,(R Z7763 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5270 u42 42) u106 106),Z1108,Z1108⟩,⟨Z1962,Z6076,Z1962,Z1962⟩,⟨(R u121 Z2964 121),(R Z7130 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4431 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u76 Z1430 76),(R (R Z5433 u42 42) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2207,Z6436,Z2207,Z2207⟩,⟨Z3328,(R Z7490 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z628,Z4686,Z628,Z628⟩,⟨Z1659,Z5560,Z1659,Z1659⟩,⟨(R Z2501 u110 110),Z6646,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3574,(R (R Z7692 u24 24) u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),(R Z5107 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,(R (R Z5766 u42 42) u106 106),Z1834,Z1834⟩,⟨(R u56 Z2679 56),(R Z6839 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3828,Z7813,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5151 u42 42) u84 84) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1858,(R Z5805 u107 107),Z1858,Z1858⟩,⟨(R (R Z2744 u54 54) u61 61),Z6865,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4278 u90 90) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6188,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7238 u24 24) u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4527,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R (R Z5467 u42 42) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2304 46),(R Z6506 u24 24),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3386,Z7561,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4969 u42 42) u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1738 u42 42),(R Z5634 u117 117),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2598,(R Z6737 u24 24),Z2598,Z2598⟩,⟨Z3641,(R Z7728 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4095,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,(R Z5195 u90 90),Z974,Z974⟩,⟨Z1893,Z5976,Z1893,Z1893⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6919,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z294,(R (R Z4332 u42 42) u106 106),Z294,Z294⟩,⟨(R u121 Z1280 121),(R (R (R Z5377 u42 42) u90 90) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,(R Z6252 u24 24),Z2052,Z2052⟩,⟨(R u126 Z3195 126),Z7277,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4583 u42 42) u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u63 Z1572 63),(R Z5504 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2401,(R Z6542 u28 28),Z2401,Z2401⟩,⟨Z3447,(R Z7593 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5017 u42 42) u106 106) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R Z5683 u117 117),Z1788,Z1788⟩,⟨Z2642,Z6767,Z2642,Z2642⟩,⟨Z3696,(R Z7747 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4154 u84 84) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5243 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1928,Z6022,Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R Z6997 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4384 u42 42) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1379,Z5418,Z1379,Z1379⟩,⟨(R u57 Z2097 57),Z6392,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3306 126),Z7330,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4636 u117 117),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1637,Z5537,Z1637,Z1637⟩,⟨(R u46 Z2456 46),Z6604,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3521,(R (R Z7633 u24 24) u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5083 u84 84) u90 90),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1822,(R Z5743 u117 117),Z1822,Z1822⟩,⟨Z2665,Z6817,Z2665,Z2665⟩,⟨Z3784,(R Z7768 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4215 u42 42) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R Z5275 u42 42) u106 106),Z1114,Z1114⟩,⟨(R Z1971 u110 110),Z6100,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7154,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4448,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1461,Z5437,Z1461,Z1461⟩,⟨Z2248,(R Z6450 u24 24),Z2248,Z2248⟩,⟨Z3341,Z7503,Z3341,Z3341⟩⟩,⟨⟨Z644,Z4704,Z644,Z644⟩,⟨(R u1 Z1672 1),Z5570,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2516 57),Z6664,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3593,(R (R Z7696 u24 24) u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R Z5121 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,(R (R Z5772 u42 42) u106 106),Z1838,Z1838⟩,⟨(R u56 Z2684 56),(R Z6843 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3833,Z7824,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R Z5158 u84 84) u107 107),Z926,Z926⟩,⟨Z1863,Z5821,Z1863,Z1863⟩,⟨(R (R Z2821 u117 117) u120 120),Z6871,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z247,(R Z4294 u90 90),Z247,Z247⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5346 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u71 Z2016 71),Z6200,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3105,(R Z7246 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4554 u42 42) u106 106) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1542 126),(R Z5473 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2339,(R Z6514 u24 24),Z2339,Z2339⟩,⟨Z3413,Z7575,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4985,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,(R Z5659 u117 117),Z1751,Z1751⟩,⟨Z2608,Z6743,Z2608,Z2608⟩,⟨Z3647,(R Z7733 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5206 u90 90),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z1898,(R Z5988 u24 24),Z1898,Z1898⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6973,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z298,Z4344,Z298,Z298⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5383 u90 90) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2067,Z6268,Z2067,Z2067⟩,⟨(R u126 Z3203 126),Z7285,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4594 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1585,(R Z5512 u107 107),Z1585,Z1585⟩,⟨(R u63 Z2407 63),(R Z6560 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3495,Z7598,Z3495,Z3495⟩⟩,⟨⟨(R u80 Z787 80),(R Z5058 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1792,(R Z5703 u117 117),Z1792,Z1792⟩,⟨Z2647,Z6793,Z2647,Z2647⟩,⟨Z3732,(R Z7752 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4164 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5254 u117 117),Z1082,Z1082⟩,⟨(R u46 Z1935 46),Z6040,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2956 121),Z7050,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4398,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1388,(R Z5422 u107 107),Z1388,Z1388⟩,⟨Z2191,(R Z6408 u24 24),Z2191,Z2191⟩,⟨Z3319,(R Z7355 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z606,Z4654,Z606,Z606⟩,⟨Z1643,(R (R Z5544 u42 42) u106 106),Z1643,Z1643⟩,⟨Z2485,Z6622,Z2485,Z2485⟩,⟨Z3531,(R Z7641 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R Z5091 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,(R (R (R Z5755 u42 42) u106 106) u107 107),Z1826,Z1826⟩,⟨Z2670,Z6828,Z2670,Z2670⟩,⟨Z3801,Z7791,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4232,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1119,(R Z5294 u117 117),Z1119,Z1119⟩,⟨(R Z1976 u110 110),(R Z6126 u24 24),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7165,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5445 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6464,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3355,(R Z7515 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z650,(R Z4915 u84 84),Z650,Z650⟩,⟨(R u65 Z1694 65),(R Z5594 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6680,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z7703 u24 24),Z3610,Z3610⟩⟩,⟨⟨Z866,(R Z5132 u84 84),Z866,Z866⟩,⟨Z1845,(R (R (R Z5779 u42 42) u106 106) u117 117),Z1845,Z1845⟩,⟨Z2700,(R Z6847 u28 28),Z2700,Z2700⟩,⟨Z3841,Z7829,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4051 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R Z5173 u84 84),Z942,Z942⟩,⟨Z1867,Z5838,Z1867,Z1867⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6879,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z270,Z4315,Z270,Z270⟩,⟨(R u57 Z1239 57),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),Z6216,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3117,(R Z7252 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4564 u42 42) u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1554,(R Z5479 u107 107),Z1554,Z1554⟩,⟨(R Z2346 u110 110),(R Z6522 u24 24),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3425,(R Z7584 u24 24),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5002 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u106 106),(R (R Z5665 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,(R Z6754 u28 28),Z2613,Z2613⟩,⟨Z3661,(R Z7738 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4134 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,Z5216,Z1038,Z1038⟩,⟨Z1919,Z5998,Z1919,Z1919⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6988 u24 24),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4352,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),(R (R Z5393 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2077 u120 120),Z6292,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7292,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4603 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5516,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6576,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3503,Z7603,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5069 u84 84) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1814,(R (R Z5711 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2656,Z6797,Z2656,Z2656⟩,⟨Z3757,(R Z7759 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z88,(R Z4172 u84 84),Z88,Z88⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5263,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1953,(R Z6058 u24 24),Z1953,Z1953⟩,⟨(R u121 Z2960 121),(R Z7097 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4416,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1392,Z5426,Z1392,Z1392⟩,⟨Z2197,Z6420,Z2197,Z2197⟩,⟨Z3324,Z7369,Z3324,Z3324⟩⟩,⟨⟨Z620,Z4666,Z620,Z620⟩,⟨Z1650,(R (R Z5549 u42 42) u106 106),Z1650,Z1650⟩,⟨Z2497,Z6638,Z2497,Z2497⟩,⟨Z3566,(R (R Z7688 u24 24) u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z827 1),(R Z5096 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1830,(R (R Z5761 u42 42) u106 106),Z1830,Z1830⟩,⟨Z2675,(R Z6832 u24 24),Z2675,Z2675⟩,⟨Z3809,Z7798,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4254 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1125,(R Z5315 u90 90),Z1125,Z1125⟩,⟨(R u7 Z1986 7),Z6144,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z7185,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4486,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1484,(R Z5455 u107 107),Z1484,Z1484⟩,⟨(R u76 Z2286 76),Z6484,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3373,(R Z7520 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u46 Z659 46),(R Z4933 u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1701 65),(R (R Z5609 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6692,Z2560,Z2560⟩,⟨Z3615,(R Z7713 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z879,(R Z5141 u84 84),Z879,Z879⟩,⟨Z1849,(R Z5790 u107 107),Z1849,Z1849⟩,⟨(R Z2716 u84 84),Z6854,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3860,Z7838,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5148 u42 42) u84 84) u106 106) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1855,(R Z5797 u107 107),Z1855,Z1855⟩,⟨(R (R Z2740 u54 54) u61 61),Z6861,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5321 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6172,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7216 u24 24),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4500 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1497,(R (R (R Z5464 u42 42) u106 106) u107 107),Z1497,Z1497⟩,⟨(R u46 Z2296 46),(R Z6498 u24 24),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3382,(R Z7529 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z681 80),Z4954,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1734 u42 42),(R (R Z5615 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6714,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3632,(R Z7723 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4079,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z5185 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,Z5958,Z1876,Z1876⟩,⟨(R u63 Z2842 63),(R Z6891 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z291,Z4327,Z291,Z291⟩,⟨(R u121 Z1276 121),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2044 56),Z6240,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3123,Z7262,Z3123,Z3123⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4575 u42 42) u106 106) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1565,Z5494,Z1565,Z1565⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6532 u24 24),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3443,(R Z7590 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5014 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5672 u107 107),Z1765,Z1765⟩,⟨Z2634,Z6760,Z2634,Z2634⟩,⟨Z3689,(R Z7743 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4148 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,(R (R Z5237 u42 42) u106 106),Z1054,Z1054⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R Z6994 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4372,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,(R (R Z5404 u90 90) u117 117),Z1373,Z1373⟩,⟨(R Z2082 u120 120),Z6372,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7325,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4628,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5527,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6596,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3515,Z7623,Z3515,Z3515⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1819,Z5730,Z1819,Z1819⟩,⟨Z2662,Z6809,Z2662,Z2662⟩,⟨Z3778,(R Z7764 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4204,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,(R (R Z5271 u42 42) u106 106),Z1109,Z1109⟩,⟨Z1963,Z6080,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4434 u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u76 Z1439 76),(R Z5434 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2209,Z6440,Z2209,Z2209⟩,⟨Z3331,(R Z7491 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z631,Z4688,Z631,Z631⟩,⟨(R u1 Z1663 1),Z5561,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6648,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,(R (R Z7693 u24 24) u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R Z5108 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1835,(R (R Z5768 u42 42) u106 106),Z1835,Z1835⟩,⟨Z2681,(R Z6840 u28 28),Z2681,Z2681⟩,⟨Z3829,Z7821,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5152 u42 42) u84 84) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1859,(R (R Z5807 u107 107) u117 117),Z1859,Z1859⟩,⟨(R u126 Z2815 126),Z6866,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5340 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z6190 u24 24),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3102,(R Z7241 u24 24),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z431 65),Z4536,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R (R Z5468 u42 42) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2310,(R Z6508 u24 24),Z2310,Z2310⟩,⟨Z3388,(R Z7568 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z703 u110 110),Z4977,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1741,Z5638,Z1741,Z1741⟩,⟨Z2602,(R Z6738 u28 28),Z2602,Z2602⟩,⟨Z3642,(R Z7729 u24 24),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4099,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R (R (R Z5198 u42 42) u90 90) u106 106),Z980,Z980⟩,⟨Z1894,Z5980,Z1894,Z1894⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6948 u24 24),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z295,(R Z4334 u107 107),Z295,Z295⟩,⟨(R Z1282 u90 90),(R (R (R (R Z5378 u42 42) u90 90) u106 106) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2057,(R Z6256 u28 28),Z2057,Z2057⟩,⟨(R u126 Z3197 126),Z7281,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4584 u42 42) u106 106),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1574,Z5509,Z1574,Z1574⟩,⟨Z2402,(R Z6548 u28 28),Z2402,Z2402⟩,⟨Z3449,(R Z7594 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5019 u42 42) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,Z5685,Z1789,Z1789⟩,⟨Z2643,(R Z6769 u28 28),Z2643,Z2643⟩,⟨Z3725,(R Z7749 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4156 u84 84) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),Z5245,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u46 Z1929 46),Z6024,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2953 121),(R Z6999 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4390,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1381,Z5419,Z1381,Z1381⟩,⟨(R u121 Z2126 121),Z6400,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7343 u24 24) u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z592 76),Z4644,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u80 Z1638 80),(R Z5538 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2459,Z6614,Z2459,Z2459⟩,⟨Z3524,(R Z7634 u24 24),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5086 u84 84) u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1823,(R Z5748 u117 117),Z1823,Z1823⟩,⟨Z2666,Z6820,Z2666,Z2666⟩,⟨Z3786,Z7778,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4216 u42 42) u106 106),Z141,Z141⟩,⟨Z1115,(R Z5278 u107 107),Z1115,Z1115⟩,⟨(R Z1972 u110 110),Z6104,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3020 57),Z7155,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4450,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1464,Z5438,Z1464,Z1464⟩,⟨Z2250,(R Z6452 u24 24),Z2250,Z2250⟩,⟨Z3351,(R (R Z7512 u24 24) u28 28),Z3351,Z3351⟩⟩,⟨⟨Z646,(R Z4716 u117 117),Z646,Z646⟩,⟨(R u1 Z1675 1),(R Z5577 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z6668,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z7698 u24 24),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z856 65),(R Z5122 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1839,(R (R Z5774 u42 42) u106 106),Z1839,Z1839⟩,⟨(R u56 Z2685 56),(R Z6844 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3835,Z7825,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R (R Z5159 u84 84) u107 107),Z938,Z938⟩,⟨Z1864,(R Z5824 u117 117),Z1864,Z1864⟩,⟨Z2825,Z6874,Z2825,Z2825⟩⟩,⟨⟨Z267,(R Z4296 u90 90),Z267,Z267⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5348 u90 90) u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u71 Z2018 71),Z6206,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3106,(R Z7247 u24 24),Z3106,Z3106⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R (R Z4556 u42 42) u106 106) u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u126 Z1546 126),(R Z5474 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2342 u110 110),(R Z6516 u24 24),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3415,Z7576,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),Z4989,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,Z5661,Z1754,Z1754⟩,⟨Z2610,Z6744,Z2610,Z2610⟩,⟨Z3649,(R Z7734 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4126 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z996 u24 24) u28 28),Z5210,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1899,(R Z5990 u28 28),Z1899,Z1899⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R Z6982 u24 24) u28 28),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4346,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1341,Z1341⟩,⟨Z2069,Z6272,Z2069,Z2069⟩,⟨(R u126 Z3204 126),Z7287,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4598 u107 107),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1591,Z5513,Z1591,Z1591⟩,⟨(R u63 Z2413 63),(R Z6564 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z788 80),(R Z5060 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1794,(R (R (R Z5708 u42 42) u106 106) u107 107),Z1794,Z1794⟩,⟨Z2649,Z6794,Z2649,Z2649⟩,⟨Z3750,(R Z7753 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4166 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5256,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1937,Z6048,Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z7066,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,Z4400,Z334,Z334⟩,⟨Z1389,Z5423,Z1389,Z1389⟩,⟨Z2193,(R Z6410 u28 28),Z2193,Z2193⟩,⟨Z3321,(R Z7357 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z609,Z4656,Z609,Z609⟩,⟨(R u80 Z1644 80),(R (R Z5545 u42 42) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2487 80),Z6628,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3534,(R Z7647 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R (R (R Z5756 u42 42) u106 106) u107 107),Z1827,Z1827⟩,⟨(R u56 Z2671 56),(R (R Z6829 u24 24) u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3803,Z7792,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z164,Z4236,Z164,Z164⟩,⟨Z1121,Z5298,Z1121,Z1121⟩,⟨Z1977,(R Z6128 u24 24),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7167,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4464,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5446,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2267 u12 12),Z6468,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3357,(R Z7516 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z651,(R Z4916 u84 84),Z651,Z651⟩,⟨(R u65 Z1695 65),Z5596,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6684,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R Z7705 u24 24),Z3611,Z3611⟩⟩,⟨⟨Z873,(R Z5136 u84 84),Z873,Z873⟩,⟨Z1846,(R (R Z5781 u42 42) u106 106),Z1846,Z1846⟩,⟨Z2706,Z6849,Z2706,Z2706⟩,⟨Z3854,Z7830,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4052 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5174 u84 84) u117 117),Z943,Z943⟩,⟨Z1868,(R Z5853 u117 117),Z1868,Z1868⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6880,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z271,Z4316,Z271,Z271⟩,⟨(R u57 Z1242 57),(R Z5361 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2023 71),Z6218,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3118,(R Z7254 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4566 u42 42) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u63 Z1557 63),Z5481,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2347,(R Z6524 u24 24),Z2347,Z2347⟩,⟨Z3427,(R Z7586 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5004,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1761,(R (R Z5666 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2619,Z6756,Z2619,Z2619⟩,⟨Z3663,(R Z7739 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4136 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,Z5217,Z1044,Z1044⟩,⟨(R Z1920 u117 117),Z6000,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),(R Z6990 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4354 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1364 u28 28),(R Z5397 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2078,(R Z6358 u24 24),Z2078,Z2078⟩,⟨(R u63 Z3231 63),(R Z7309 u24 24),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4604 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5517 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2449 u107 107),Z6580,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,Z7604,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5071 u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1815 u107 107),(R (R Z5712 u42 42) u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2657,Z6799,Z2657,Z2657⟩,⟨Z3762,(R Z7760 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4174 u84 84) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z5266,Z1103,Z1103⟩,⟨Z1954,(R Z6060 u24 24),Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R Z7121 u24 24),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4422,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,(R Z5427 u117 117),Z1393,Z1393⟩,⟨Z2198,Z6424,Z2198,Z2198⟩,⟨Z3325,Z7381,Z3325,Z3325⟩⟩,⟨⟨Z621,Z4674,Z621,Z621⟩,⟨(R u80 Z1651 80),(R Z5551 u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2498 80),Z6640,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3568,(R (R Z7689 u24 24) u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),(R Z5097 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R (R Z5762 u42 42) u106 106),Z1831,Z1831⟩,⟨Z2676,(R Z6834 u24 24),Z2676,Z2676⟩,⟨Z3823,Z7799,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4256 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1126,(R (R (R Z5317 u42 42) u90 90) u106 106),Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z6148,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z7202,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4490,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1485,Z5456,Z1485,Z1485⟩,⟨(R u76 Z2287 76),Z6488,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3375,(R Z7521 u24 24),Z3375,Z3375⟩⟩,⟨⟨(R u46 Z661 46),Z4935,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1703 65),(R (R Z5610 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6696,Z2576,Z2576⟩,⟨Z3616,(R Z7714 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z882,(R Z5142 u84 84),Z882,Z882⟩,⟨Z1850,(R Z5791 u107 107),Z1850,Z1850⟩,⟨(R (R Z2717 u84 84) u120 120),Z6855,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3861,Z7843,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33035 ok33035)
